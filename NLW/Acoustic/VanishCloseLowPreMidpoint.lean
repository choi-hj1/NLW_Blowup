module

public import NLW.Acoustic.VanishCloseLowPrePolar
public import NLW.Acoustic.LogFacePlateauRows

import all NLW.Acoustic.VanishCloseLowPrePolar
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.WindowFourierDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The low pairings in radian midpoint form

Appendix B.4, (B.19), and step 1 of the proof of Lemma 8.11. The extracted measures test the Fourier
transforms of the low fields in cycle frequencies, while the evolution of the low fields and its
integration by parts use angular frequencies and the common shift measure. The two pairings agree
exactly, up to the Jacobian of the dilation by `2π`.

* `compactWeylTest_cycle_smul`: in angular frequencies the metric is divided by `(2π)²`.
* `integral_lowPre_cycle_eq_midpoint`: the identity of the two pairings. This is the main result.

The corollary `tendsto_vanishCloseLowSesquilinear_of_midpoint` only transports an assumed decay by
this identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "ν₀" => highSignedShiftMeasure

/-- An evaluated test at the covector `c⁻¹ η` is the evaluated test at `η` for the metric
`c⁻² B`. The unit direction does not change. -/
theorem compactWeylTest_cycle_smul {P : Type*} (B : P × Space → Space →L[ℝ] Space)
    (χ ρ : Space → ℂ) (Q : P × Space × Space × (ℝ × ℝ) → ℂ) (p : P) (H N : ℝ) {c : ℝ} (hc : 0 < c)
    (η y : Space) :
    compactWeylTestWithDirection B χ ρ Q p H N (c⁻¹ • η) y =
      compactWeylTestWithDirection (fun w ↦ (c⁻¹ ^ 2) • B w) χ (fun η ↦ ρ (c⁻¹ • η)) Q p H N
        η y := by
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  have hd : ‖c⁻¹ • η‖⁻¹ • (c⁻¹ • η) = ‖η‖⁻¹ • η := by
    rw [norm_smul, Real.norm_of_nonneg hc'.le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hc'.ne', one_mul]
  have hq : ⟪c⁻¹ • η, B (p, y) (c⁻¹ • η)⟫_ℝ = ⟪η, ((c⁻¹ ^ 2) • B (p, y)) η⟫_ℝ := by
    change _ = ⟪η, (c⁻¹ ^ 2) • B (p, y) η⟫_ℝ
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    ring
  simp only [compactWeylTestWithDirection, compactWeylTest, hd, hq]

/-- The pairing in cycle frequencies equals the midpoint pairing in angular frequencies. The
symbol `S t ξ y` is multiplied by a factor `w` of time, here a power of the fast phase. -/
theorem integral_lowPre_cycle_eq_midpoint {S : ℝ → Space → Space → ℂ} {w : ℝ → ℂ}
    {u v U V : FT → ℂ} {α β : ℂ} (hum : Measurable u) (hUm : Measurable U)
    (hU : U =ᵐ[MFT] fun x ↦ α * u (x.1, (2 * Real.pi) • x.2))
    (hV : V =ᵐ[MFT] fun x ↦ β * v (x.1, (2 * Real.pi) • x.2))
    (hj : Integrable (fun x : FT ↦ w x.1 * (timeWeylShiftIntegral volume
      (fun p : ℝ × Space × Space ↦ 𝓕 (S p.1 p.2.2) p.2.1) U x * conj (V x))) MFT)
    (hi : Integrable (highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y η ↦ w t * S t ((2 * Real.pi)⁻¹ • η) y)) u v) (Measure.prod ν₀ MFT)) :
    ∫ x : FT, w x.1 * (timeWeylShiftIntegral volume
        (fun p : ℝ × Space × Space ↦ 𝓕 (S p.1 p.2.2) p.2.1) U x * conj (V x)) ∂MFT =
      α * conj β * ((2 * Real.pi) ^ 3 : ℝ)⁻¹ * ∫ p, highPhysicalMidpointKernel id
        (fun t ↦ highSignedShiftAmplitude 0 (fun y η ↦ w t * S t ((2 * Real.pi)⁻¹ • η) y)) u v p
        ∂(Measure.prod ν₀ MFT) := by
  have hc : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨_, _, he⟩ := graphJoinMidpointPairing_eq_angular_time_integral
    (a := fun t y η ↦ w t * S t ((2 * Real.pi)⁻¹ • η) y) (u := u) (v := v) hi
  have he' : (∫ p, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y η ↦ w t * S t ((2 * Real.pi)⁻¹ • η) y)) u v p ∂(Measure.prod ν₀ MFT)) = _ := he
  rw [he', Complex.real_smul]
  have hcancel (Z : ℂ) : α * conj β * ((2 * Real.pi) ^ 3 : ℝ)⁻¹ * (((2 * Real.pi) ^ 3 : ℝ) * Z) =
      α * conj β * Z := by
    have h : (((2 * Real.pi) ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hc 3).ne'
    rw [Complex.ofReal_inv]
    field_simp
  rw [hcancel, integral_prod _ hj, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hU, Measure.ae_ae_of_ae_prod hV] with t hUt hVt
  rw [← integral_const_mul]
  have hg : Measurable fun x : Space ↦ α * u (t, (2 * Real.pi) • x) :=
    (hum.comp (measurable_const.prodMk (measurable_id.const_smul (2 * Real.pi)))).const_mul α
  have hUs : Measurable fun x : Space ↦ U (t, x) := hUm.comp (measurable_const.prodMk measurable_id)
  refine integral_congr_ae ?_
  filter_upwards [slice_weyl_congr (q := fun z ξ ↦ 𝓕 (S t ξ) z) hUs hg hUt, hVt] with x hx hv
  have hx' : timeWeylShiftIntegral volume (fun p : ℝ × Space × Space ↦ 𝓕 (S p.1 p.2.2) p.2.1) U
      (t, x) = ∫ z : Space, 𝓕 (S t (x - (1 / 2 : ℝ) • z)) z *
        (α * u (t, (2 * Real.pi) • (x - z))) := hx
  have hF (l : Space) : windowSpatialFourier (fun y η ↦ w t * S t ((2 * Real.pi)⁻¹ • η) y) l
      ((2 * Real.pi) • (x - (1 / 2 : ℝ) • l)) = w t * 𝓕 (S t (x - (1 / 2 : ℝ) • l)) l := by
    unfold windowSpatialFourier
    beta_reduce
    rw [inv_smul_smul₀ hc.ne', Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hx', hv]
  simp only [hF, map_mul]
  have h₁ : (∫ z : Space, 𝓕 (S t (x - (1 / 2 : ℝ) • z)) z * (α * u (t, (2 * Real.pi) • (x - z)))) =
      α * ∫ z : Space, 𝓕 (S t (x - (1 / 2 : ℝ) • z)) z * u (t, (2 * Real.pi) • (x - z)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ mul_left_comm _ _ _)
  have h₂ : (∫ z : Space, w t * 𝓕 (S t (x - (1 / 2 : ℝ) • z)) z *
      u (t, (2 * Real.pi) • (x - z))) =
      w t * ∫ z : Space, 𝓕 (S t (x - (1 / 2 : ℝ) • z)) z * u (t, (2 * Real.pi) • (x - z)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ mul_assoc _ _ _)
  rw [h₁, h₂]
  ring

/-- The radian amplitudes of a measurable family of symbols are jointly measurable. -/
theorem measurable_lowPre_amplitude {S : ℝ → Space → Space → ℂ}
    (hS : Measurable fun p : ℝ × Space × Space ↦ S p.1 p.2.1 p.2.2) :
    Measurable fun p : ℝ × Space × Space ↦
      highSignedShiftAmplitude 0 (fun y η ↦ S p.1 η y) p.2.1 p.2.2 := by
  have hf : Measurable (fun w : (ℝ × Space) × Space ↦ S w.1.1 w.1.2 w.2) :=
    hS.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have he : Measurable (fun w : ℝ × Space × Space ↦
      ((w.1, w.2.2), (2 * Real.pi : ℝ)⁻¹ • w.2.1)) :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk (measurable_snd.fst.fun_const_smul _)
  let F (w : ℝ × Space × Space) : ℂ := 𝓕 (S w.1 w.2.2) ((2 * Real.pi : ℝ)⁻¹ • w.2.1)
  have hF : Measurable F := by
    have h := (measurable_spatialFourierSlices (T := ℝ × Space) hf).comp he
    exact h
  let j (z : Space) : ℝ := japaneseBracket z ^ 12
  have hj : Measurable j :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const 12
  let i : Space → ℂ := {z : Space | z = 0}ᶜ.indicator fun _ ↦ 1
  have hi : Measurable i := measurable_const.indicator (measurableSet_singleton 0).compl
  have hz : Measurable fun w : ℝ × Space × Space ↦ w.2.1 := measurable_snd.fst
  have hall : Measurable fun w : ℝ × Space × Space ↦ (j w.2.1 : ℂ) * (i w.2.1 * F w) :=
    (Complex.measurable_ofReal.comp (hj.comp hz)).mul ((hi.comp hz).mul hF)
  refine (congrArg Measurable (funext fun p ↦ ?_)).mp hall
  change (j p.2.1 : ℂ) * (i p.2.1 * F p) =
    j p.2.1 • signedAtomShiftAmplitude 0 (fun y η ↦ S p.1 η y) p.2.1 p.2.2
  rw [Complex.real_smul]
  congr 1
  by_cases h₀ : p.2.1 = 0
  · have hn : p.2.1 ∉ {z : Space | z = 0}ᶜ := notMem_compl_iff.mpr h₀
    have hi₀ : i p.2.1 = 0 := indicator_of_notMem hn _
    rw [hi₀, zero_mul, signedAtomShiftAmplitude, ite_eq_left h₀]
    rfl
  · have hi₁ : i p.2.1 = 1 := indicator_of_mem (show p.2.1 ∈ {z : Space | z = 0}ᶜ from h₀) _
    rw [hi₁, one_mul, signedAtomShiftAmplitude, ite_eq_right h₀]
    rfl

section Consumer

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}

/-- The symbol of the extraction at the angular frequency `η`, times the fast phase. -/
@[expose] def vanishCloseLowRadianSymbol (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (q : WeylTestAmbient → ℝ) (n : ℤ) (k : ℕ) (t : ℝ)
    (η y : Space) : ℂ :=
  ((θ k t ^ n : Circle) : ℂ) * compactWeylTestWithDirection B
    (fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ))
    (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2)
    (fun x ↦ (q x : ℂ)) (phase k t) (H k t) (max 1 (Real.log (1 / H k t)))
    ((2 * Real.pi)⁻¹ • η) y

/-- Corollary of `integral_lowPre_cycle_eq_midpoint`: it only transports the assumed decay of the
radian midpoint pairings by that identity to the orthogonality pairings. The two fields are the
cycle-frequency transforms `U(ξ) = α u(2π ξ)`. -/
theorem tendsto_vanishCloseLowSesquilinear_of_midpoint {c : ℝ} (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hB : ContDiff ℝ ∞ B)
    (hθ : ∀ k, Measurable (θ k)) (hp : ∀ k, Measurable (phase k))
    (hpA : ∀ k a, phase k a ∈ weylPhaseTorus) (hHm : ∀ k, Measurable (H k))
    (hH : ∀ k a, 0 ≤ H k a) {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) (n : ℤ)
    {u v U V : ℕ → FT → ℂ} {α β : ℂ} (hum : ∀ k, Measurable (u k))
    (hUm : ∀ k, Measurable (U k)) (hVm : ∀ k, Measurable (V k))
    (hU₂ : ∀ k, MemLp (U k) 2 MFT) (hV₂ : ∀ k, MemLp (V k) 2 MFT)
    (hU : ∀ k, U k =ᵐ[MFT] fun x ↦ α * u k (x.1, (2 * Real.pi) • x.2))
    (hV : ∀ k, V k =ᵐ[MFT] fun x ↦ β * v k (x.1, (2 * Real.pi) • x.2))
    (hi : ∀ k, Integrable (highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y η ↦ vanishCloseLowRadianSymbol ho B phase H θ q n k t η y)) (u k) (v k))
        (Measure.prod ν₀ MFT))
    (h : Tendsto (fun k ↦ ∫ p, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0
      (fun y η ↦ vanishCloseLowRadianSymbol ho B phase H θ q n k t η y)) (u k) (v k) p
        ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0)) :
    Tendsto (vanishCloseLowSesquilinear ho B phase H θ q n U V) atTop (𝓝 0) := by
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hlim := h.const_mul (α * conj β * ((2 * Real.pi) ^ 3 : ℝ)⁻¹)
  rw [mul_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  have hVU := (lowPre_action (τ := (volume : Measure ℝ)) (r := outer + 1)
    (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) hc hEll hB hχs
    (hχK.trans Metric.ball_subset_closedBall) hq (continuous_const.sub hρs.continuous).measurable
    (fun x ↦ abs_le.mpr ⟨by linarith only [(hρb x).2], by linarith only [(hρb x).1]⟩)
    (hp k) (hpA k) (hHm k) (hH k)
    (N := fun a ↦ max 1 (Real.log (1 / H k a)))
    (measurable_const.max (Real.measurable_log.comp (measurable_const.div (hHm k))))
    (fun _ ↦ zero_lt_one.trans_le (le_max_left _ _)) (hUm k) (hVm k) (hU₂ k) (hV₂ k)).1
  have hw : Continuous fun y : Circle ↦ ((y ^ n : Circle) : ℂ) :=
    continuous_subtypeVal.comp (continuous_zpow n)
  have hj := (hVU.integrable_mul (memLp_joint_conj (hV₂ k))).bdd_mul (c := 1)
    (f := fun x : FT ↦ ((θ k x.1 ^ n : Circle) : ℂ))
    (hw.measurable.comp ((hθ k).comp measurable_fst)).aestronglyMeasurable
    (.of_forall fun x ↦ (Circle.norm_coe _).le)
  exact (integral_lowPre_cycle_eq_midpoint (hum k) (hUm k) (hU k) (hV k) hj (hi k)).symm

end Consumer

end NLW
