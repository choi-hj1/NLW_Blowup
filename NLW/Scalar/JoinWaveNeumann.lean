module

public import NLW.Scalar.JoinWaveLinear

/-! # Neumann correction for the localized joined wave inverse -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 (μ[a])

private theorem neumann_hermitianSubmodule {μ : Measure ST} {ν : Measure ℝ}
    (hμ : μ = ν.prod (volume : Measure Space)) :
    ∃ S : Submodule ℝ (Lp ℂ 2 μ), IsClosed (S : Set (Lp ℂ 2 μ)) ∧
      ∀ u : Lp ℂ 2 μ, u ∈ S ↔ joint_hermitian_ae μ u := by
  subst μ
  exact ⟨jointHermitianSubspace ν, isClosed_jointHermitianSubspace ν, mem_jointHermitianSubspace_iff⟩

private theorem neumann_hermitian_congr {μ : Measure ST} {ν : Measure ℝ}
    (hμ : μ = ν.prod (volume : Measure Space)) {f g : ST → ℂ}
    (hf : joint_hermitian_ae μ f) (hfg : f =ᵐ[μ] g) : joint_hermitian_ae μ g := by
  subst μ
  exact hf.congr hfg

private theorem neumann_decode_injective {μ : Measure ST} {H f : ℝ → ℝ} {W : ST → ℝ}
    (hpos : ∀ᵐ q ∂μ, 0 < H q.1 ∧ H q.1 < 1 ∧ 0 < W q)
    {u v : Lp ℂ 2 μ} (h : sourceDecode H f W u =ᵐ[μ] sourceDecode H f W v) : u = v := by
  apply Lp.ext
  refine (sourceEncode_decode_ae hpos (f := f) (U := ⇑u)).symm.trans
    (EventuallyEq.trans ?_ (sourceEncode_decode_ae hpos (f := f) (U := ⇑v)))
  filter_upwards [h] with q hq
  simp only [sourceEncode, hq]

/-- The combined error is small on every sufficiently late start. The
threshold can be placed above any given inverse threshold. -/
theorem exists_joinWaveNeumann_late {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (a₀ Ccomm Cpot : ℝ) :
    ∃ a₁ ≥ a₀, 0 ≤ a₁ ∧ Real.log h / δ < a₁ ∧
      ∀ a ≥ a₁, 2 * (Ccomm * Real.log ((sourceScheduleScale h δ a)⁻¹) ^ (-(3 / 4 : ℝ))) +
        Cpot * sourceScheduleScale h δ a ^ 2 ≤ 1 / 2 := by
  obtain ⟨a₂, ha₂⟩ := eventually_atTop.mp
    (eventually_sourceNeumann_small_exp_scale hh hδ (2 * Ccomm) Cpot)
  refine ⟨max a₀ (max 0 (max (Real.log h / δ + 1) a₂)), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ?_, ?_⟩
  · exact (lt_add_one _).trans_le
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro a ha
    have h := (ha₂ a ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ha)))).le
    simpa only [sourceScheduleScale, one_div, mul_assoc] using h

/-- Correct the joined source at baseline (100\delta). The commutator
comparison is measured in the full exponential norm, and the localized
physical potential is represented by the real-linear error from the backward
inverse. The unique decoded correction and its bounds use the scheduled
plus weight itself. -/
theorem exists_joinWaveNeumann_of_comparison
    {h δ a : ℝ} {A t K : ℕ → ℝ} (Cplus : ℝ)
    (hh : 0 < h) (hδ : 0 < δ) (ha : 0 ≤ a) (halog : Real.log h / δ < a)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hlim : Tendsto A atTop atTop)
    (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {χ : Space → ℝ} (hχc : HasCompactSupport χ) {V₀ : ℝ → ℝ} {W₀ : ST → ℝ}
    {D₀ D₁ Ccomm Cpot : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hCcomm : 0 ≤ Ccomm) (hCpot : 0 ≤ Cpot)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
    (E₁ : L[a] → ST → ℂ) :
    let γ := 100 * δ
    let H := sourceScheduleScale h δ
    let expo := smoothLevelLimit γ (δ / 32) A t
    let plus := sourcePlusWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstarts) K
      (smoothStageIncrement A t δ) (fun s ↦ γ * s) H Cplus
    let U := backwardWaveWeight h δ γ A t
    let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
    let E₂ := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
    (∀ u, AEStronglyMeasurable (E₁ u) μ[a]) →
    (∀ u v, E₁ (u + v) =ᵐ[μ[a]] E₁ u + E₁ v) →
    (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[μ[a]] r • E₁ u) →
    (∀ u, MemLp (joinedErrorProfile H expo (E₁ u)) 2 μ[a]) →
    (∀ u, lpNorm (joinedErrorProfile H expo (E₁ u)) 2 μ[a] ≤
      (Ccomm * Real.log ((H a)⁻¹) ^ (-(3 / 4 : ℝ))) * sourceX0 μ[a] H plus (sourceDecode H expo plus u)) →
    (∀ u : L[a], joint_hermitian_ae μ[a] (sourceDecode H expo plus u) → joint_hermitian_ae μ[a] (E₁ u)) →
    (∀ u, MemLp (fun q : ST ↦ (U 0 q.1 * d4 (H q.1) (japaneseBracket q.2)) • z u q) 2 μ[a]) →
    (∀ u, Measurable (E₂ u) ∧ MemLp (sourceX0Profile H plus (E₂ u)) 2 μ[a] ∧
      MemLp (sourceHighProfile H expo (E₂ u)) 2 μ[a] ∧
      sourceX μ[a] H expo plus (E₂ u) ≤ Cpot * H a ^ 2 * sourceXNorm μ[a] H expo plus u) →
    (∀ u : L[a], joint_hermitian_ae μ[a] u → joint_hermitian_ae μ[a] (z u)) →
    2 * (Ccomm * Real.log ((H a)⁻¹) ^ (-(3 / 4 : ℝ))) + Cpot * H a ^ 2 ≤ 1 / 2 →
    ∃ R : L[a] →L[ℝ] L[a],
      (∀ F : L[a], sourceDecode H expo plus (R F) =ᵐ[μ[a]]
        sourceDecode H expo plus F - (E₁ (R F) + E₂ (R F))) ∧
      (∀ F u : L[a], sourceDecode H expo plus u =ᵐ[μ[a]]
        sourceDecode H expo plus F - (E₁ u + E₂ u) → u = R F) ∧
      (∀ F, sourceXNorm μ[a] H expo plus (R F) ≤ 2 * sourceXNorm μ[a] H expo plus F) ∧
      ‖R‖ ≤ 4 ∧
      (∀ F : L[a], joint_hermitian_ae μ[a] F →
        joint_hermitian_ae μ[a] (R F) ∧ joint_hermitian_ae μ[a] (sourceDecode H expo plus (R F))) := by
  intro γ H expo plus U z E₂ hE₁ hadd hsmul hmem hbound hreal hreg hpot hzreal hsmall
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hf : Measurable expo := (contDiff_smoothLevelLimit γ (δ / 32) ht hlim).continuous.measurable
  obtain ⟨hplus, hpplus⟩ := measurable_pos_smooth_schedule_thresholdWeight ht hstarts K γ h δ Cplus⁻¹
  have heven : ∀ᵐ q ∂μ[a], plus (q.1, -q.2) = plus q :=
    Eventually.of_forall fun q ↦ sourcePlusWeight_frequency_neg _ _ _ _ _ _ q
  have hHpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hHlt {s : ℝ} (hs : Real.log h / δ < s) : H s < 1 := by
    have hlog := (log_inv_sourceScheduleScale_pos_iff hh hδ).mpr hs
    rw [Real.log_inv, Left.neg_pos_iff] at hlog
    exact (Real.log_neg_iff (hHpos s)).mp hlog
  have htail : ∀ᵐ q ∂μ[a], a < q.1 :=
    (ae_restrict_mem (measurableSet_Ioi.prod (MeasurableSet.univ (α := Space)))).mono fun _ hq ↦ hq.1
  have hpos : ∀ᵐ q ∂μ[a], 0 < H q.1 ∧ H q.1 < 1 ∧ 0 < plus q :=
    htail.mono fun q hq ↦ ⟨hHpos q.1, hHlt (halog.trans hq), hpplus q⟩
  have hle : ∀ᵐ q ∂μ[a], plus q ≤ Real.exp (expo q.1) :=
    htail.mono fun q hq ↦ sourcePlusWeight_smooth_le_exp ht hA hstarts hδ.le q (ha.trans hq.le)
  obtain ⟨J, hJrep, hJbound, _⟩ := exists_sourceJoinedError hH hf hplus hpos hle E₁ hCcomm
    ⟨hHpos a, (hHlt halog).le⟩ hE₁ hadd hsmul hmem hbound
  obtain ⟨T, hTrep, hTbound, _, hTreal⟩ := exists_joinWavePhysicalPotential_errorOperator
    hh hδ ht hlim halog hχc hD₀ hD₁ hCpot hcoeff Q G hplus
    (Eventually.of_forall hpplus) heven hreg hpot hzreal
  let R := sourceNeumann hH hf hplus hpos J.toLinearMap T.toLinearMap hJbound hTbound hsmall
  have hμ : μ[a] = ((volume : Measure ℝ).restrict (Ioi a)).prod volume := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]
  have hdecode (F u : L[a]) : sourceDecode H expo plus (⇑(F - (J u + T u))) =ᵐ[μ[a]]
      sourceDecode H expo plus F - (E₁ u + E₂ u) := by
    refine (sourceDecode_sub_ae F (J u + T u)).trans ?_
    filter_upwards [Lp.coeFn_add (J u) (T u), hJrep u, hTrep u] with q hsum h₁ h₂
    change sourceDecode H expo plus (J u) q = E₁ u q at h₁
    change sourceDecode H expo plus (T u) q = E₂ u q at h₂
    have hsum' : sourceDecode H expo plus (⇑(J u + T u)) q =
        sourceDecode H expo plus (J u) q + sourceDecode H expo plus (T u) q := by
      simp only [sourceDecode, hsum, Pi.add_apply, smul_add]
    simp only [Pi.sub_apply, Pi.add_apply, hsum', h₁, h₂]
  refine ⟨R, ?_, ?_, sourceXNorm_sourceNeumann_le hH hf hplus hpos _ _ hJbound hTbound hsmall,
    norm_sourceNeumann_le hH hf hplus hpos _ _ hJbound hTbound hsmall, ?_⟩
  · intro F
    conv_lhs => rw [show R F = F - (J (R F) + T (R F)) from
      sourceNeumann_apply_eq_sub hH hf hplus hpos _ _ hJbound hTbound hsmall F]
    exact hdecode F (R F)
  · intro F u hu
    have hraw := neumann_decode_injective hpos (hu.trans (hdecode F u).symm)
    exact eq_sourceNeumann_of_eq_sub hH hf hplus hpos _ _ hJbound hTbound hsmall hraw
  · obtain ⟨S, hS, hmemS⟩ := neumann_hermitianSubmodule hμ
    have hJS : MapsTo J S S := by
      intro u hu
      apply (hmemS _).mpr
      have hEr := hreal u (((hmemS _).mp hu).sourceDecode (H := H) (f := expo) heven)
      have hraw : sourceEncode H expo plus (E₁ u) =ᵐ[μ[a]] J u := by
        refine EventuallyEq.trans ?_ (sourceEncode_decode_ae (f := expo) hpos)
        filter_upwards [hJrep u] with q hq
        change sourceDecode H expo plus (J u) q = E₁ u q at hq
        exact congrArg (fun v : ℂ ↦ sourceTotalWeight H expo plus q • v) hq.symm
      exact neumann_hermitian_congr hμ (hEr.sourceEncode heven) hraw
    have hTS : MapsTo T S S := fun {_} hu ↦ (hmemS _).mpr (hTreal _ ((hmemS _).mp hu))
    intro F hF
    have hRS := sourceNeumann_mapsTo hH hf hplus hpos _ _ hJbound hTbound hsmall S hS hJS hTS
    have hRF := (hmemS _).mp (hRS ((hmemS _).mpr hF))
    exact ⟨hRF, hRF.sourceDecode heven⟩

/-- The physical joined inverse and its correction exist on the same late
tails. The threshold absorbs the two error bounds and is independent of the
source. The weak equations hold for the backward field evaluated at the
corrected source. -/
theorem exists_joinWaveSolution_neumann_of_physical_bounds
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K₀ : Set Space}
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    (hK : IsCompact K₀) (hB_out : ∀ s x, x ∉ K₀ → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K₀ → d i j (s, x) = dbase i j s)
    {a₀ M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ s ∈ Ioi a₀, ∀ i, ‖Bbase s i‖ ≤ M)
    (hgc : ∀ s ∈ Ioi a₀, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
    (hβjet : ∀ s ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
    (hgjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
    (hgdjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (helliptic : ∀ s ∈ Ioi a₀, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))
    {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} (hV₀ : Measurable V₀) {W₀ : ST → ℝ} (hW₀ : Measurable W₀)
    {M₀ M₁ Ccomm : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hCcomm : 0 ≤ Ccomm)
    (hV : ∀ s ∈ Ioi a₀, ‖V₀ s‖ ≤ M₀)
    (hW : ∀ s ∈ Ioi a₀, ContDiff ℝ 8 (fun x ↦ W₀ (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W₀ (s, y)) x‖ ≤ M₁)
    (delay₀ : ℕ → ℝ) :
    ∃ aStar : ℝ, ∃ delay : ℕ → ℝ, ∃ Creg Cpot : ℝ,
      a₀ ≤ aStar ∧ 0 < aStar ∧ (∀ i, delay₀ i ≤ delay i) ∧ 0 ≤ Creg ∧ 0 ≤ Cpot ∧
      ∀ (A t K : ℕ → ℝ) (Cplus : ℝ) (ht : ∀ i, 0 < t i),
        (∀ i, 0 ≤ A i) → ∀ hlim : Tendsto A atTop atTop,
        let starts := fun i ↦ A i - Real.sqrt (A i)
        ∀ hstarts : Tendsto starts atTop atTop,
          Monotone starts → (∀ i, delay i ≤ starts i) → 1 ≤ Cplus →
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ starts i) →
          ∃ a₁ ≥ aStar, ∃ hlate : Real.log h / δ < a₁, ∀ (a : ℝ) (ha : a₁ ≤ a),
          let H := sourceScheduleScale h δ
          let expo := smoothLevelLimit (100 * δ) (δ / 32) A t
          let plus := sourcePlusWeight (sourceActiveLevels starts hstarts) K
            (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H Cplus
          let U := backwardWaveWeight h δ (100 * δ) A t
          let decode := fun u : L[a] ↦ sourceDecode H expo plus u
          let Ltest := backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hlim (hlate.trans_le ha)
          let Ztest := backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hlim (hlate.trans_le ha)
          let DtTest := backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hlim (hlate.trans_le ha)
          ∃ (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a])),
            closure (range (fun w : backwardWaveTestSpace ↦ (Ltest w, (Ztest w, DtTest w)))) =
              (fun y ↦ G y).graph ∧
            (∀ u : L[a], Q u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource ρ h δ (decode u))) ∧
            ∀ E₁ : L[a] → ST → ℂ,
              (∀ u, AEStronglyMeasurable (E₁ u) μ[a]) →
              (∀ u v, E₁ (u + v) =ᵐ[μ[a]] E₁ u + E₁ v) →
              (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[μ[a]] r • E₁ u) →
              (∀ u, MemLp (joinedErrorProfile H expo (E₁ u)) 2 μ[a]) →
              (∀ u, lpNorm (joinedErrorProfile H expo (E₁ u)) 2 μ[a] ≤
                (Ccomm * Real.log ((H a)⁻¹) ^ (-(3 / 4 : ℝ))) * sourceX0 μ[a] H plus (decode u)) →
              (∀ u, joint_hermitian_ae μ[a] (decode u) → joint_hermitian_ae μ[a] (E₁ u)) →
              let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
              let v := fun u : L[a] ↦ backwardDecode U 1 (G (Q u)).2
              let E₂ := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
                (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
              let Z := fun u (q : ST) ↦ (U 0 q.1 * d4 (H q.1) (japaneseBracket q.2)) • z u q
              let DZ := fun u (q : ST) ↦ (U 0 q.1 *
                (d4 (H q.1) (japaneseBracket q.2) * (japaneseBracket q.2)⁻¹)) • v u q
              ∃ R : L[a] →L[ℝ] L[a],
                (∀ F, decode (R F) =ᵐ[μ[a]] decode F - (E₁ (R F) + E₂ (R F))) ∧
                (∀ F u, decode u =ᵐ[μ[a]] decode F - (E₁ u + E₂ u) → u = R F) ∧
                ‖R‖ ≤ 4 ∧ ∀ F : L[a],
                  sourceXNorm μ[a] H expo plus (R F) ≤ 2 * sourceXNorm μ[a] H expo plus F ∧
                  (MemLp (Z (R F)) 2 μ[a] ∧ MemLp (DZ (R F)) 2 μ[a] ∧
                    lpNorm (Z (R F)) 2 μ[a] + lpNorm (DZ (R F)) 2 μ[a] ≤
                    (2 * Creg) * sourceXNorm μ[a] H expo plus F) ∧
                  (joint_hermitian_ae μ[a] F →
                    joint_hermitian_ae μ[a] (R F) ∧ joint_hermitian_ae μ[a] (decode (R F)) ∧
                    joint_hermitian_ae μ[a] (z (R F)) ∧ joint_hermitian_ae μ[a] (v (R F))) ∧
                  ∀ ψ : ST → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                    tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space) →
                    (∫ q, ⟪backwardWaveSpatialFourier ψ q, v (R F) q⟫_ℂ ∂μ[a]) =
                      -(∫ q, ⟪backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative ψ) q,
                        z (R F) q⟫_ℂ ∂μ[a]) ∧
                    (∫ q, ⟪backwardWaveSpatialFourier ψ q,
                      joinBackwardSource ρ h δ (decode (R F)) q⟫_ℂ ∂μ[a]) =
                      ∫ q, ⟪backwardWaveSpatialFourier (backwardTestWave B (backwardHalfDivergenceShift B (-b))
                        d ψ) q, z (R F) q⟫_ℂ ∂μ[a] := by
  obtain ⟨hχm, hVm, hWm, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    exists_joinWavePhysicalPotential_bounds hχ hχc hV₀ hW₀ hM₀ hM₁ hV hW
  obtain ⟨aStar, delay, Creg, Cpot, ha₀, haStar, hdelay₀, hCreg, hCpot, hsol⟩ :=
    exists_joinWaveSolution_terminal_delays b hB hd Bbase dbase hBbase hdbase hK hB_out hd_out
      hM hell hsymm hh hh₁ hδ ρ hρ hρeven hρreal a₀ delay₀ hχc hD₀ hD₁
  refine ⟨aStar, delay, Creg, Cpot, ha₀, haStar, hdelay₀, hCreg, hCpot, ?_⟩
  intro A t K Cplus ht hA hlim starts hstarts hmono hstage hCplus hdelay
  obtain ⟨aWave, haWave, _, hWave⟩ :=
    hsol A t K Cplus ht hA hlim hstarts hmono hstage hCplus hdelay hβc hgc hβjet hgjet hgdjet helliptic
  obtain ⟨a₁, ha₁, ha₁₀, hlate, hsmall⟩ := exists_joinWaveNeumann_late hh hδ aWave Ccomm Cpot
  refine ⟨a₁, haWave.trans ha₁, hlate, ?_⟩
  intro a ha H expo plus U decode Ltest Ztest DtTest
  have haw : aWave ≤ a := ha₁.trans ha
  have haLog : Real.log h / δ < a := hlate.trans_le ha
  have hca := hcoeff a (ha₀.trans (haWave.trans haw))
  obtain ⟨Q, G, hgraph, hQ, hjoint⟩ :=
    hWave a haw _ hχm _ _ hVm hWm hca
  refine ⟨Q, G, hgraph, hQ, ?_⟩
  intro E₁ hE₁ hadd hsmul hmem hbound hreal z v E₂ Z DZ
  obtain ⟨R, heq, huniq, hX, hnorm, hRreal⟩ := exists_joinWaveNeumann_of_comparison
    (K := K) Cplus hh hδ (ha₁₀.trans ha) haLog ht hA hlim hstarts hχc hD₀ hD₁ hCcomm hCpot hca Q G E₁
    hE₁ hadd hsmul hmem hbound hreal (fun u ↦ (hjoint u).1.1) (fun u ↦ (hjoint u).2.1)
    (fun u hu ↦ ((hjoint u).2.2.1 hu).1) (hsmall a ha)
  refine ⟨R, heq, huniq, hnorm, fun F ↦ ⟨hX F, ?_, ?_, (hjoint (R F)).2.2.2⟩⟩
  · obtain ⟨hZ, hDZ, hb⟩ := (hjoint (R F)).1
    exact ⟨hZ, hDZ, hb.trans ((mul_le_mul_of_nonneg_left (hX F) hCreg).trans_eq (by
      rw [← mul_assoc, mul_comm Creg 2]))⟩
  · intro hF
    obtain ⟨hRF, hdecode⟩ := hRreal F hF
    exact ⟨hRF, hdecode, (hjoint (R F)).2.2.1 hRF⟩

end NLW
