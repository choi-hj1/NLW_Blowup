module

public import NLW.Acoustic.SeedInnerTame
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.OuterChartRefReact
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smallness on the logarithmic interval, and readings of sums and products

Proposition 4.3. On a logarithmic interval `ε` times a power of `1 + hi - r` is small. The functions
on the section which are read from families are closed under sums, products and powers, and their
weighted bounds over the sphere depend on the family only. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

namespace SeedTaperAtlas

variable {ι K : Type*}

section Layer

variable {S : SeedTaperAtlas ι K} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

/-- On the logarithmic interval every power of the weight is absorbed by `ε`. -/
theorem exists_seedInner_eps_wt_le (S : SeedTaperAtlas ι K) (M hi ε₀ : ℝ) (hM : 0 < M) (hhi : 0 < hi)
    (hε₀ : ε₀ < 1) (C : ℝ) (b : ℕ) : ∃ ε₁ > (0 : ℝ), ∀ i : {i // S.eps i ≤ ε₀}, S.eps i.1 ≤ ε₁ →
      ∀ r : ℝ, (S.layer M hi ε₀ hM hhi hε₀).left i < r → r < hi → S.eps i.1 * (C * (1 + hi - r) ^ b) ≤ 1 := by
  let c := |C| * (2 + hi + M) ^ b
  have hc : 0 ≤ c := by positivity
  have h₁ := (Real.isLittleO_pow_log_id_atTop (n := b)).def (show 0 < 1 / (c + 1) by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h₁.and (eventually_ge_atTop (Real.exp 1)))
  refine ⟨1 / max X 1, by positivity, fun i hi' r hr hr' ↦ ?_⟩
  have hε := S.eps_pos i.1
  let x := (S.eps i.1)⁻¹
  have hx : max X 1 ≤ x := by
    rw [le_inv_comm₀ (by positivity) hε, ← one_div]
    exact hi'
  obtain ⟨h₂, h₃⟩ := hX x ((le_max_left _ _).trans hx)
  have hx₀ : 0 < x := inv_pos.mpr hε
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx₀]
    exact h₃
  have hw₀ : 0 ≤ 1 + hi - r := by linarith only [hr']
  have hw : 1 + hi - r ≤ (2 + hi + M) * Real.log x := by
    have h₄ : -M * Real.log x - 1 < r := hr
    have h₅ : 0 ≤ (2 + hi) * (Real.log x - 1) := mul_nonneg (by linarith only [hhi]) (by linarith only [hlog])
    linarith only [h₄, h₅]
  have h₆ : |Real.log x ^ b| ≤ 1 / (c + 1) * x := by
    have h₇ := h₂
    rwa [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hx₀] at h₇
  have h₈ : C * (1 + hi - r) ^ b ≤ x := by
    calc C * (1 + hi - r) ^ b ≤ |C| * ((2 + hi + M) * Real.log x) ^ b :=
          mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hw₀ hw b) (pow_nonneg hw₀ b) (abs_nonneg C)
      _ = c * Real.log x ^ b := by rw [mul_pow, mul_assoc]
      _ ≤ c * (1 / (c + 1) * x) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₆) hc
      _ = c / (c + 1) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith only)) hx₀.le
      _ = x := one_mul x
  calc _ ≤ S.eps i.1 * x := mul_le_mul_of_nonneg_left h₈ hε.le
    _ = 1 := mul_inv_cancel₀ hε.ne'

end Layer

variable {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ} {i : ι} {I : Set ℝ} {f g : Phys → ℝ} {J : ℝ}

namespace SeedInnerReading

/-- A function is also read from a family which agrees over the interval. -/
theorem congr (h : A.SeedInnerReading i I J F f)
    (he : ∀ k, A.base k = i → ∀ q ∈ A.dom k, q.1.1 ∈ I → G k q = F k q) : A.SeedInnerReading i I J G f := by
  refine ⟨fun k hk z hz hz₁ ↦ (h.reads k hk z hz hz₁).trans (he k hk _ (seedInnerChart_mem (fun r hr ↦ ?_) hz) hz.1).symm,
    h.smooth, h.periodic, h.isOpen, h.subset, h.radius⟩
  rw [A.lo_eq, hk]
  exact ⟨by linarith only [(h.subset hr).1], by linarith only [(h.subset hr).2]⟩

/-- Two functions which are read from the same family have the same words over the sphere. -/
theorem word_eq (h : A.SeedInnerReading i I J F f) (h' : A.SeedInnerReading i I J F g) (hF : A.Good F) {r : ℝ}
    (hr : r ∈ I) (θ : Angles) (v : UnitSphere) (w : List MixedLetter) :
    dampingAmbientWord J f w (r, (θ, (v : Space))) = dampingAmbientWord J g w (r, (θ, (v : Space))) := by
  have hv₁ := mem_sphere_zero_iff_norm.mp v.2
  obtain ⟨k, hk, hz⟩ := exists_mem_seedInnerDom (A := A) i hr θ (norm_ne_zero_iff.mp (hv₁.trans_ne one_ne_zero))
  exact (h.reads.word h.smooth h.periodic hF h.isOpen h.subset h.radius w k hk _ hz hv₁).trans
    (h'.reads.word h'.smooth h'.periodic hF h.isOpen h.subset h.radius w k hk _ hz hv₁).symm

/-- The weighted bounds of one function which is read from a family are those of every other. -/
theorem tame_of_eq (h : A.SeedInnerReading i I J F f) (h' : A.SeedInnerReading i I J F g) (hF : A.Good F)
    {lam tau η C : ℝ} {n : ℕ} {r : ℝ} (hr : r ∈ I) {θ : Angles} {v : UnitSphere}
    (hg : OuterChartRefTame J lam tau η n C g (r, (θ, (v : Space)))) :
    OuterChartRefTame J lam tau η n C f (r, (θ, (v : Space))) := by
  have hw := h.word_eq h' hF hr θ v
  refine ⟨Eventually.of_forall fun z ↦ h.smooth.contDiffAt, ?_, fun w hw₀ hwn ↦ ?_⟩
  · exact (congrArg abs (hw [])).trans_le hg.value
  · rw [hw w]
    exact hg.word w hw₀ hwn

theorem add (h : A.SeedInnerReading i I J F f) (h' : A.SeedInnerReading i I J G g) :
    A.SeedInnerReading i I J (fun k q ↦ F k q + G k q) fun z ↦ f z + g z :=
  ⟨fun k hk z hz hz₁ ↦ congrArg₂ (· + ·) (h.reads k hk z hz hz₁) (h'.reads k hk z hz hz₁), h.smooth.add h'.smooth,
    fun j z ↦ congrArg₂ (· + ·) (h.periodic j z) (h'.periodic j z), h.isOpen, h.subset, h.radius⟩

theorem mul (h : A.SeedInnerReading i I J F f) (h' : A.SeedInnerReading i I J G g) :
    A.SeedInnerReading i I J (fun k q ↦ F k q * G k q) fun z ↦ f z * g z :=
  ⟨fun k hk z hz hz₁ ↦ congrArg₂ (· * ·) (h.reads k hk z hz hz₁) (h'.reads k hk z hz hz₁), h.smooth.mul h'.smooth,
    fun j z ↦ congrArg₂ (· * ·) (h.periodic j z) (h'.periodic j z), h.isOpen, h.subset, h.radius⟩

theorem pow (h : A.SeedInnerReading i I J F f) (n : ℕ) :
    A.SeedInnerReading i I J (fun k q ↦ F k q ^ n) fun z ↦ f z ^ n :=
  ⟨fun k hk z hz hz₁ ↦ congrArg (· ^ n) (h.reads k hk z hz hz₁), h.smooth.pow n,
    fun j z ↦ congrArg (· ^ n) (h.periodic j z), h.isOpen, h.subset, h.radius⟩

theorem const_mul (h : A.SeedInnerReading i I J F f) (c : ℝ) :
    A.SeedInnerReading i I J (fun k q ↦ c * F k q) fun z ↦ c * f z :=
  ⟨fun k hk z hz hz₁ ↦ congrArg (c * ·) (h.reads k hk z hz hz₁), contDiff_const.mul h.smooth,
    fun j z ↦ congrArg (c * ·) (h.periodic j z), h.isOpen, h.subset, h.radius⟩

theorem sum {β : Type*} [Fintype β] {F : β → K → Lift → ℝ} {f : β → Phys → ℝ} (hI : IsOpen I)
    (hIs : I ⊆ Ioo (A.left i + 1) (A.hi - 1)) (hJ : A.eps i * J = A.radius i)
    (h : ∀ x, A.SeedInnerReading i I J (F x) (f x)) :
    A.SeedInnerReading i I J (fun k q ↦ ∑ x, F x k q) fun z ↦ ∑ x, f x z :=
  ⟨fun k hk z hz hz₁ ↦ Finset.sum_congr rfl fun x _ ↦ (h x).reads k hk z hz hz₁,
    ContDiff.sum fun x _ ↦ (h x).smooth, fun j z ↦ Finset.sum_congr rfl fun x _ ↦ (h x).periodic j z, hI, hIs, hJ⟩

end SeedInnerReading

end SeedTaperAtlas

end NLW
