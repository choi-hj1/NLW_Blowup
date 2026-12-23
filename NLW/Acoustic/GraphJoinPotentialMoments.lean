module

public import NLW.Acoustic.GraphJoinActualPlateau
public import NLW.Scalar.JoinWavePhysicalPotential

import NLW.Acoustic.GraphSourceCutoffs
import NLW.Scalar.BackwardPhysicalMoments
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity

/-! # Fourier moments of the graph join potential

The spatial cutoff localizes both parts of the potential. The leading
oscillator costs two powers of the inverse scale, and the remainder costs
one half power per spatial derivative.
-/

public section

open Filter Function MeasureTheory Set FourierTransform
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "λ₀" => japaneseBracket
local notation "τ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)

private theorem compact_potential_fourier_profile {f : Space → ℝ} {K : Set Space}
    (hK : IsCompact K) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K)
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hj : ∀ j ≤ n + 2, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    ∃ F : S, (F : Space → ℂ) = (fun x ↦ (f x : ℂ)) ∧
      backwardBesselMoment (n : ℤ) (𝓕 F : S) ≤ backwardPhysicalMomentConstant n K * M := by
  have hc : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hs
  let F := (hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)
  refine ⟨F, rfl, ?_⟩
  exact backwardBesselMoment_le_of_real_compact_remainder n hK hM hf
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)))
    (SchwartzMap.fourier_coe F)
    (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hj 0 (Nat.zero_le _) x)
    (hj (n + 2) le_rfl)

private theorem moment_add_le (n : ℕ) (u v : S) :
    backwardBesselMoment (n : ℤ) (u + v) ≤
      backwardBesselMoment (n : ℤ) u + backwardBesselMoment (n : ℤ) v := by
  have hu := integrable_backwardBesselMoment_schwartz (n : ℤ) u
  have hv := integrable_backwardBesselMoment_schwartz (n : ℤ) v
  unfold backwardBesselMoment
  rw [← integral_add hu hv]
  refine integral_mono (integrable_backwardBesselMoment_schwartz (n : ℤ) (u + v))
    (hu.add hv) fun x ↦ ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (japaneseBracket_pos x).le _)

/-- Joint measurability and all absolute Fourier moments for the physical
coefficient in the decoded Neumann identity. The bounds hold at every time
on the tail, with a common exponent for the leading and remainder terms. -/
theorem join_wave_physical_potential_fourier_moments
    {H V₀ : ℝ → ℝ} {χ : Space → ℝ} {W₀ : ST → ℝ} {a : ℝ}
    (hH : Measurable H) (hscale : ∀ s > a, 0 < H s ∧ H s ≤ 1)
    (hV₀ : Measurable V₀) {B : ℝ} (hB : 0 ≤ B) (hVbound : ∀ s > a, ‖V₀ s‖ ≤ B)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hW₀ : Measurable W₀)
    (hjets : GraphAdjointGlobalJets a (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ W₀) :
    let v := fun s ↦ 𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ s)
    Measurable (uncurry v) ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s > a,
      Integrable (fun ξ ↦ λ₀ ξ ^ n * ‖v s ξ‖) ∧
      (∫ ξ, λ₀ ξ ^ n * ‖v s ξ‖) ≤ C * H s ^ (-max 2 ((n + 2 : ℝ) / 2)) := by
  intro v
  have hm : Measurable (fun z : ST ↦
      χ z.2 * (H z.1 ^ (-2 : ℤ) * V₀ z.1 + W₀ z)) :=
    (hχ.continuous.measurable.comp measurable_snd).mul
      ((((hH.comp measurable_fst).pow_const (-2 : ℤ)).mul
        (hV₀.comp measurable_fst)).add hW₀)
  refine ⟨measurable_graphSourceFourier
    (u := fun s x ↦ χ x * (H s ^ (-2 : ℤ) * V₀ s + W₀ (s, x))) hm, ?_⟩
  obtain ⟨D, hD, hDb⟩ := hjets.bounds
  intro n
  let b := hχc.toSchwartzMap hχ
  let A (j : ℕ) := SchwartzMap.seminorm ℝ 0 j b
  let J := Finset.range (n + 3)
  let L := max 2 ((n + 2 : ℝ) / 2)
  let M₁ := ∑ j ∈ J, B * A j
  let A₂ (j : ℕ) := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * D (j - i)
  let M₂ := ∑ j ∈ J, A₂ j
  let K := tsupport χ
  let P := backwardPhysicalMomentConstant n K
  have hA (j : ℕ) : 0 ≤ A j := apply_nonneg _ _
  have hAb (j : ℕ) (x : Space) : ‖iteratedFDeriv ℝ j χ x‖ ≤ A j :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ b j x
  have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun j _ ↦ mul_nonneg hB (hA j)
  have hterm (j i : ℕ) : 0 ≤ (j.choose i : ℝ) * A i * D (j - i) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hD _)
  have hM₂ : 0 ≤ M₂ := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hterm j i
  have hP : 0 ≤ P := by
    dsimp only [P, backwardPhysicalMomentConstant]
    have := fourierL1Constant_nonneg
    positivity
  refine ⟨P * M₁ + P * M₂, add_nonneg (mul_nonneg hP hM₁) (mul_nonneg hP hM₂), ?_⟩
  intro s hs
  obtain ⟨hpos, hle⟩ := hscale s hs
  let d := H s ^ (-2 : ℤ) * V₀ s
  let w : Space → ℝ := fun x ↦ W₀ (s, x)
  let R := H s ^ (-L)
  have hR : 0 ≤ R := Real.rpow_nonneg hpos.le _
  have hpow {r : ℝ} (hr : r ≤ L) : H s ^ (-r) ≤ R :=
    Real.rpow_le_rpow_of_exponent_ge hpos hle (neg_le_neg hr)
  have hlead : H s ^ (-2 : ℤ) ≤ R := by
    rw [← Real.rpow_intCast]
    simpa only [Int.cast_neg, Int.cast_ofNat] using hpow (le_max_left _ _)
  have hremainder {k : ℕ} (hk : k ≤ n + 2) : (H s ^ (-(1 / 2) : ℝ)) ^ k ≤ R := by
    rw [← Real.rpow_mul_natCast hpos.le,
      show -(1 / 2 : ℝ) * ↑k = -(↑k / 2) by ring]
    apply hpow
    refine (div_le_div_of_nonneg_right ?_ (by norm_num)).trans (le_max_right _ _)
    exact_mod_cast hk
  have hd : ‖d‖ ≤ B * R := by
    rw [show d = H s ^ (-2 : ℤ) * V₀ s from rfl, norm_mul,
      Real.norm_of_nonneg (zpow_nonneg hpos.le _)]
    exact (mul_le_mul hlead (hVbound s hs) (norm_nonneg _) hR).trans_eq (mul_comm R B)
  have hws : ContDiff ℝ ∞ w := hjets.smooth s hs
  have hJ {j : ℕ} (hj : j ≤ n + 2) : j ∈ J :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have h₁ (j : ℕ) (hj : j ≤ n + 2) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ χ y * d) x‖ ≤ M₁ * R := by
    have he : (fun y ↦ χ y * d) = fun y ↦ d • χ y := funext fun y ↦ mul_comm _ _
    rw [he, iteratedFDeriv_const_smul_apply' (hχ.of_le (by simp)).contDiffAt, norm_smul]
    calc
      _ ≤ (B * R) * A j := mul_le_mul hd (hAb j x) (norm_nonneg _) (mul_nonneg hB hR)
      _ = (B * A j) * R := by ring
      _ ≤ M₁ * R := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg hB (hA i)) (hJ hj)) hR
  have h₂ (j : ℕ) (hj : j ≤ n + 2) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y ↦ χ y * w y) x‖ ≤ M₂ * R := by
    refine (norm_iteratedFDeriv_mul_le hχ hws x (by simp)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * A i * D (j - i)) * R := by
        apply Finset.sum_le_sum
        intro i _
        have hw := (hDb (j - i) le_top s hs x).trans
          (mul_le_mul_of_nonneg_left (hremainder ((Nat.sub_le j i).trans hj)) (hD _))
        rw [mul_assoc ((j.choose i : ℝ) * A i)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hAb i x) (Nat.cast_nonneg _)) hw
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA i))
      _ ≤ M₂ * R := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := A₂)
            (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ hterm k i) (hJ hj)) hR
  obtain ⟨f₁, hf₁, hb₁⟩ := compact_potential_fourier_profile hχc (hχ.mul contDiff_const)
    tsupport_mul_subset_left n (mul_nonneg hM₁ hR) h₁
  obtain ⟨f₂, hf₂, hb₂⟩ := compact_potential_fourier_profile hχc (hχ.mul hws)
    tsupport_mul_subset_left n (mul_nonneg hM₂ hR) h₂
  let u₁ : S := 𝓕 f₁
  let u₂ : S := 𝓕 f₂
  have he : v s = (↑(u₁ + u₂) : Space → ℂ) := by
    dsimp only [u₁, u₂]
    rw [← FourierAdd.fourier_add, SchwartzMap.fourier_coe]
    have hephys : joinWavePhysicalCoefficient H χ V₀ W₀ s = (⇑f₁ + ⇑f₂) := by
      rw [hf₁, hf₂]
      funext x
      change (↑(χ x * (d + w x)) : ℂ) = (↑(χ x * d) : ℂ) + (↑(χ x * w x) : ℂ)
      rw [mul_add, Complex.ofReal_add]
    exact congrArg 𝓕 hephys
  rw [he]
  refine ⟨?_, ?_⟩
  · simpa only [Int.natAbs_natCast] using
      integrable_backwardBesselMoment_schwartz (n : ℤ) (u₁ + u₂)
  · change _ ≤ (P * M₁ + P * M₂) * R
    have hb := (moment_add_le n u₁ u₂).trans (add_le_add hb₁ hb₂)
    rw [show P * (M₁ * R) + P * (M₂ * R) = (P * M₁ + P * M₂) * R by ring] at hb
    unfold backwardBesselMoment at hb
    rwa [Int.natAbs_natCast] at hb


namespace RegularGraphTrial

variable {h δ t₀ : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "lead[" graph "]" => (fun s ↦ (@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H s)))

/-- The actual outer-cutoff potential in the decoded Neumann correction is
jointly measurable and has all absolute Fourier moments on the fixed-point
tail. The exponent is the maximum of the oscillator cost and the cost of the
remainder's spatial jet of order `n + 2`. -/
theorem join_potential_fourier_moments
    (graph : RegularGraphTrial h δ t₀) (p : ℕ)
    (hh : 0 < h) (hδ : 0 < δ) (hHle : ∀ s > t₀, H s ≤ 1)
    (hP : ContDiff ℝ ∞ (@RegularGraphTrial.P h δ t₀ graph))
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ 3 graph.ψ)
    (hV₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 graph.V)
    (he₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100
      (fun z ↦ (graph.V z - lead[graph] z.1) / H z.1 ^ 2))
    (hV : GraphSpatialJets t₀ graph.r (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ graph.V)
    (he : GraphSpatialJets t₀ graph.r (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤
      (fun z ↦ (graph.V z - lead[graph] z.1) / H z.1 ^ 2))
    {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let χ : Space → ℝ := fun x ↦ (graph.joinGeometry.ψ x).re
    let V₀ := fun s ↦ (p : ℝ) * lead[graph] s ^ (p - 1)
    let W₀ := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H lead[graph]
    let v := fun s ↦ 𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ s)
    Measurable (uncurry v) ∧
      ∀ n : ℕ, let L := max 2 ((n + 2 : ℝ) / 2)
        ∃ C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ᵐ s ∂τ[a],
          Integrable (fun ξ ↦ λ₀ ξ ^ n * ‖v s ξ‖) ∧
          (∫ ξ, λ₀ ξ ^ n * ‖v s ξ‖) ≤ C * H s ^ (-L) := by
  intro hr hrR χ V₀ W₀ v
  have hscale : ∀ s > t₀, 0 < H s ∧ H s ≤ 1 :=
    fun s hs ↦ ⟨mul_pos hh (Real.exp_pos _), hHle s hs⟩
  have hHp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hHs : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hlead : ContDiff ℝ ∞ lead[graph] :=
    hP.comp (contDiff_const.div (contDiff_const.mul hHs)
      (fun s ↦ (mul_pos hδ (hHp s)).ne'))
  have hV₀s : Measurable V₀ :=
    measurable_const.mul (hlead.continuous.measurable.pow_const (p - 1))
  obtain ⟨M, hM⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hP.continuous).exists_norm_le
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self 0))
  have hleadb (s : ℝ) : ‖lead[graph] s‖ ≤ M := hM _ (mem_range_self _)
  have hV₀b (s : ℝ) : ‖V₀ s‖ ≤ (p : ℝ) * M ^ (p - 1) := by
    dsimp only [V₀]
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg p)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hleadb s) _) (Nat.cast_nonneg _)
  have hw (z : ST) (hz : z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r) :
      graph.wMin ≤ phaseGraphSlope 1 graph.ψ z := (graph.slope_bounds z hz).1
  have hd (z : ST) (hz : z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r) :
      graph.ε ^ 2 ≤ physicalGraphRadicand graph.ψ z :=
    sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)
  obtain ⟨_, hW, _⟩ := graph_adjoint_extended_potential_bounds hr hrR p hscale hψ₀ hψ
    graph.min_slope_pos (pow_pos graph.gap_pos 2) hw hd hM₀
    (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hleadb s) hV₀ he₀ hV he
  have hWlate : GraphAdjointGlobalJets (t₀ + 2 * η)
      (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ W₀ :=
    GraphAdjointGlobalJets.time_extend (m := 0) hη hW
  have hWjets : GraphAdjointGlobalJets a (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ W₀ := by
    obtain ⟨D, hD, hb⟩ := hWlate.bounds
    exact ⟨fun s hs ↦ hWlate.smooth s (ha.trans_lt hs),
      ⟨D, hD, fun n hn s hs x ↦ hb n hn s (ha.trans_lt hs) x⟩⟩
  have hWs : ContDiff ℝ ∞ W₀ :=
    contDiff_graph_global_potential hη hr hrR p graph.phase_smooth graph.trial_smooth
      hHs.contDiffOn hlead.contDiffOn (fun s _ ↦ (hHp s).ne')
      (fun z hz ↦ graph.min_slope_pos.trans_le (hw z hz))
      (fun z hz ↦ (pow_pos graph.gap_pos 2).trans_le (hd z hz))
  have hχs : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp graph.joinGeometry.ψ.smooth'
  have hχsub : tsupport χ ⊆ Metric.closedBall 0 graph.joinCoefficientRadius :=
    (tsupport_comp_subset (g := Complex.reCLM) rfl _).trans
      (graph.joinGeometry_outer_spec.2.2.2.1.trans Metric.ball_subset_closedBall)
  have hχc : HasCompactSupport χ := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hχsub
  have hlate : t₀ ≤ a := (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη.le)).trans ha
  obtain ⟨hm, hb⟩ := join_wave_physical_potential_fourier_moments hHs.continuous.measurable
    (fun s hs ↦ hscale s (hlate.trans_lt hs)) hV₀s (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM₀ _))
    (fun s _ ↦ hV₀b s) hχs hχc hWs.continuous.measurable hWjets
  refine ⟨hm, fun n ↦ ?_⟩
  obtain ⟨C, hC, hCb⟩ := hb n
  exact ⟨C, (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _), hC,
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hCb s hs⟩

end RegularGraphTrial

end NLW
