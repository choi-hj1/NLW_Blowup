module

public import NLW.Radial.JoinedIncidentTaper
public import NLW.Radial.JoinedSphericalCore

/-! # Packet bounds for the joined wave test

Lemma 5.5, steps 1 to 3 of the proof, (5.6) and (5.34). The planar incident multipliers have uniform
bounds with the explicit slab taper. For a square resolution, the sum of the symmetric compressions
of a single operator differs from that operator by a sum of commutator terms.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal SchwartzMap

namespace NLW

local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "EndS" => Module.End ℂ 𝓢(Space, ℂ)
local notation "jw" => shellWaveEmbedding

/-- A square resolution by self-adjoint contractions on the planar space. -/
abbrev JoinedPacketSquareResolution {N : ℕ} (Pk : AngularIndex N → Op) : Prop :=
  (∑ i, Pk i * Pk i) = 1 ∧
  (∀ i, ‖Pk i‖ ≤ 1) ∧
  ∀ i x y, ⟪Pk i x, y⟫_ℂ = ⟪x, Pk i y⟫_ℂ

/-- The compression of the principal multiplier on both sides by one cutoff. -/
@[expose] noncomputable def joinedSymmetricPrincipalPacket {N : ℕ}
    (W : Op) (Pk : AngularIndex N → Op) (i : AngularIndex N) : Op :=
  Pk i * W * Pk i

/-- A self-adjoint principal multiplier gives self-adjoint compressed packets. -/
theorem inner_joinedSymmetricPrincipalPacket {N : ℕ} (W : Op)
    (Pk : AngularIndex N → Op) (hPk : JoinedPacketSquareResolution Pk)
    (hW : ∀ x y, ⟪W x, y⟫_ℂ = ⟪x, W y⟫_ℂ)
    (i : AngularIndex N) (x y : L²) :
    ⟪joinedSymmetricPrincipalPacket W Pk i x, y⟫_ℂ =
      ⟪x, joinedSymmetricPrincipalPacket W Pk i y⟫_ℂ := by
  change ⟪Pk i (W (Pk i x)), y⟫_ℂ = ⟪x, Pk i (W (Pk i y))⟫_ℂ
  rw [hPk.2.2 i (W (Pk i x)) y, hW (Pk i x) (Pk i y),
    hPk.2.2 i x (W (Pk i y))]

/-- Lemma 5.5, (5.34): the exact sum defect of the symmetric packets. -/
theorem sub_sum_joinedSymmetricPrincipalPacket {N : ℕ} (W : Op)
    (Pk : AngularIndex N → Op) (hPk : JoinedPacketSquareResolution Pk) :
    W - (∑ i, joinedSymmetricPrincipalPacket W Pk i) =
      ∑ i, Pk i * (Pk i * W - W * Pk i) := by
  calc
    _ = (∑ i, Pk i * Pk i) * W - (∑ i, joinedSymmetricPrincipalPacket W Pk i) := by
      rw [hPk.1, one_mul]
    _ = _ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [joinedSymmetricPrincipalPacket, mul_sub, mul_assoc]

/-- Lemma 5.5: the sum defect costs at most the sum of the cutoff commutator norms. -/
theorem norm_sub_sum_joinedSymmetricPrincipalPacket_le {N : ℕ} (W : Op)
    (Pk : AngularIndex N → Op) (hPk : JoinedPacketSquareResolution Pk) :
    ‖W - (∑ i, joinedSymmetricPrincipalPacket W Pk i)‖ ≤
      ∑ i, ‖Pk i * W - W * Pk i‖ := by
  rw [sub_sum_joinedSymmetricPrincipalPacket W Pk hPk]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [one_mul] using norm_mul_le_of_le (hPk.2.1 i)
    (le_refl ‖Pk i * W - W * Pk i‖)

/-- Lemma B.2, (B.5): a finite-order gain containing input order zero bounds the symmetric packet
sum defect when the cutoff commutators have the given Schwartz realizations. -/
theorem norm_sub_sum_joinedSymmetricPrincipalPacket_le_of_waveGainOn {N : ℕ}
    (W : Op) (Pk : AngularIndex N → Op) (hPk : JoinedPacketSquareResolution Pk)
    {l u : ℤ} (hl : l ≤ 0) (hu : 0 ≤ u)
    (G : AngularIndex N → EndS) (B : AngularIndex N → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hg : ∀ i, WaveGainOn l u 0 (B i) (G i))
    (hcore : ∀ i v, (Pk i * W - W * Pk i) (jw v) = jw (G i v)) :
    ‖W - (∑ i, joinedSymmetricPrincipalPacket W Pk i)‖ ≤ ∑ i, B i := by
  refine (norm_sub_sum_joinedSymmetricPrincipalPacket_le W Pk hPk).trans
    (Finset.sum_le_sum fun i _ => ?_)
  let T : Op := Pk i * W - W * Pk i
  obtain ⟨A, hA, hAc⟩ := exists_wave_l2_extension (G i) (hB i) (fun v => by
    simpa only [add_zero] using hg i 0 hl hu v)
  have hd : DenseRange (fun v : 𝓢(Space, ℂ) => (v.toLp 2 volume : L²)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have he : (T : L² → L²) = A :=
    hd.equalizer T.continuous A.continuous (funext fun v => (hcore i v).trans (hAc v).symm)
  have hTA : T = A := ContinuousLinearMap.ext (fun v => congrFun he v)
  change ‖T‖ ≤ B i
  rw [hTA]
  exact hA

/-- Lemma 5.5, steps 1 to 3 of the proof, (5.6) and (5.34): the direction-indexed planar incident
multipliers with the slab envelope of the coefficient in Lemma 6.2 have the projected-form and
commutator bounds uniformly for all sufficiently small positive `ε`. -/
theorem exists_joinedIncidentSlab_planarPacketBounds {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (σ : ℝ) :
    let s := angularRadial N Λ
    let k := angularWaveVector N Λ
    ∃ (J : AngularIndex N → Space → ℝ)
      (hJ : ∀ i, ContDiff ℝ ∞ (J i)) (hJb : ∀ i ξ, J i ξ ∈ Icc (0 : ℝ) 1)
      (hJt : ∀ i, (Complex.ofReal ∘ J i).HasTemperateGrowth)
      (hL : ∀ i, ContDiff ℝ ∞ (waveCancellationQuotient (s i) (k i).1 (k i).2 (J i)))
      (CL : AngularIndex N → ℝ) (hCL : ∀ i, 0 ≤ CL i)
      (hLo : ∀ (i : AngularIndex N) (n : ℕ), n ≤ 3 → ∀ ξ : Space,
        ‖iteratedFDeriv ℝ n (waveCancellationQuotient (s i) (k i).1 (k i).2 (J i)) ξ‖ ≤
          CL i * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (-2 - (n : ℝ))),
    let L (i : AngularIndex N) : Op :=
      boundedFourierMultiplierL2 (waveCancellationQuotient (s i) (k i).1 (k i).2 (J i))
        (hL i).continuous.measurable
        (norm_symbol_le_of_order (neg_nonpos.mpr (zero_le_two : (0 : ℝ) ≤ 2)) (hCL i) (hLo i))
    let M (i : AngularIndex N) : Op := boundedFourierMultiplierL2 (fun ξ => 1 + (J i ξ : ℂ))
      (measurable_of_temperate_symbol ((Function.HasTemperateGrowth.const (1 : ℂ)).add (hJt i)))
      (norm_wave_add_cutoff_le (hJb i))
    let P : AngularIndex N → Op := fun i =>
      l2FourierCutoffCLM (J i) (hJ i).continuous.measurable (abs_wave_cutoff_le (hJb i))
    ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∃ ε₀ > (0 : ℝ), ∃ R Q : ℝ, 0 ≤ R ∧ 0 ≤ Q ∧
      ∀ {ε K ρ : ℝ}, ε ∈ Ioo (0 : ℝ) ε₀ → 1 ≤ K →
        ρ ∈ Icc (0 : ℝ) (ε ^ (7 / 8 : ℝ)) →
        ∀ (center : Space) (u₀ : ℝ × ℝ) (θ : OuterTorus),
        let a := joinedConeAmplitude N Λ lam (joinedIncidentChartMap ε ρ center u₀)
          (joinedIncidentSlabTaper ε K (ε ^ (7 / 8 : ℝ)) center) θ
        ∃ (ha : ∀ (i : AngularIndex N) (l : Harm), ContDiff ℝ ∞ (a i l))
          (b : AngularIndex N → Harm → ℝ) (hb : ∀ i l y, ‖a i l y‖ ≤ b i l)
          (d : AngularIndex N → Harm → ℝ≥0)
          (hd : ∀ i l y, ‖waveShiftRadialFactor l.1 (s i) * a i l y‖ ≤ d i l),
        let W (i : AngularIndex N) : Op := ∑' l : Harm,
          modulatedCoefficientL2 (waveShiftFrequency l.1 (s i) (k i).1 (k i).2)
            (fun y => waveShiftRadialFactor l.1 (s i) * a i l y)
            (measurable_const.mul (ha i l).continuous.measurable) (hd i l)
        (∀ i, ‖W i‖ ≤ joinedConePrincipalConstant / N) ∧
        JoinedConeProjectedBound P W (joinedConeFormCost N Q ε) ∧
        (∀ i, Summable fun l => (d i l : ℝ)) ∧
        ∃ C : AngularIndex N → Harm → Op,
          (∀ i, Summable (C i)) ∧
          (∀ i l (v : 𝓢(Space, ℂ)), C i l (v.toLp 2) =
            waveCancellationHarmonicSchwartz l.1 (angularTemporal N i) (s i) (k i).1 (k i).2 σ
              (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
              (EuclideanSpace.basisFun (Fin 3) ℝ 2) (J i) (a i l)
              (ha i l).continuous.measurable (hb i l) (L i) (M i) v) ∧
          ‖(∑ i, ∑' l : Harm, C i l) -
            ((-2 * σ : ℝ) : ℂ) • (∑ i, (W i - P i * W i * P i))‖ ≤
            R * ε ^ (7 / 8 : ℝ) := by
  intro s k
  obtain ⟨δ₁, hδ₁, _, _, J, hJ, hJb, hJt, _, hL, CL, hCL, hLo, _, _, _, hplanar⟩ :=
    exists_joinedConeRemainder_planar hN hΛ σ
  obtain ⟨δ₂, hδ₂, _, _, hslab⟩ :=
    exists_joinedIncidentSlab_coneAmplitude_jets hN hΛ 0 0
  obtain ⟨A, hA, htaper⟩ := exists_joinedIncidentSlabTaper_jets 12
  refine ⟨J, hJ, hJb, hJt, hL, CL, hCL, hLo, ?_⟩
  intro L M P lam hlam hcomp hrange
  obtain ⟨R, Q, hQ, hR, hplan⟩ := hplanar lam hlam hcomp hrange A hA
  obtain ⟨_, _, hslab'⟩ := hslab lam hlam hcomp hrange
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let ε₀ := min 1 (δ ^ (8 : ℝ))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos hδ _)
  refine ⟨ε₀, hε₀, R, Q, hR, hQ, ?_⟩
  intro ε K ρ hε hK hρ center u₀ θ a
  have hε₁ : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.le.trans (min_le_left _ _)⟩
  have hεd : ε ^ (1 / 8 : ℝ) < δ := by
    calc
      _ < (δ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_lt_rpow hε.1.le (hε.2.trans_le (min_le_right _ _)) (by norm_num)
      _ = δ := by
        rw [← Real.rpow_mul hδ.le, show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let η := ε ^ (7 / 8 : ℝ)
  let χ := joinedIncidentSlabTaper ε K η center
  let B := joinedIncidentChartMap ε ρ center u₀
  have hpoint := (hslab' hε₁ (hεd.trans_le (min_le_right δ₁ δ₂)) hK hρ center u₀ θ).2.2.2
  obtain ⟨ha, b, hb, d, hd, hproj, hsd, C, hCs, hcore, hF⟩ :=
    hplan ε ⟨hε.1.le, hε₁.2⟩ B χ θ
      (contDiff_joinedIncidentSlabTaper ε K η center)
      (hasCompactSupport_joinedIncidentSlabTaper hε.1 hK₀ (Real.rpow_pos_of_pos hε.1 _) center)
      (abs_joinedIncidentSlabTaper_le_one ε K η center)
      (fun y hy => (tsupport_joinedIncidentSlabTaper_mem_interior hε.1 hK₀
        (hεd.trans_le (min_le_left δ₁ δ₂)) center u₀ y hy).1)
      (norm_joinedIncidentChartMap_contLinear_le_rpow hε₁ hρ center u₀)
      (fun n hn y => htaper hε₁ hK le_rfl center n hn y)
  refine ⟨ha, b, hb, d, hd, ?_, hproj, hsd, C, hCs, hcore, hF⟩
  intro i
  exact norm_tsum_modulatedCoefficientL2_le_of_pointwise _ _ _ (d i) (hd i) (hsd i) (hpoint i)

end NLW
