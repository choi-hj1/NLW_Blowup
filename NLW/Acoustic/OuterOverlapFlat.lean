module

public import NLW.Acoustic.SeedTaperPotential
public import NLW.Acoustic.SeedTaperMeanRot
public import NLW.Acoustic.SeedTaperGood
import NLW.Acoustic.OuterExactQuietInverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families which depend on the angles only at high order

A family of the class of a window is flat of order `a` if its time derivative `∂_Ω`, the derivative
on the two angles in the direction `(1, √2) / P`, is `ε ^ a` times a family of the class. Flat
families are closed under sums, products, derivatives and the integral operator of the layer
construction. A family of the class whose time derivative is flat of order `a` is itself flat of
order `a`, since the time derivative is injective on periodic functions of mean zero.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- A continuous function with the periods `2 π` in both variables which is constant along the lines of direction
`(1, √2)` is constant. -/
theorem outerOverlap_eq_of_line {f : Angles → ℝ} (hf : Continuous f)
    (h₁ : ∀ s t, f (s + 2 * Real.pi, t) = f (s, t)) (h₂ : ∀ s t, f (s, t + 2 * Real.pi) = f (s, t))
    (hl : ∀ s t r : ℝ, f (s + r, t + r * Real.sqrt 2) = f (s, t)) (α β : Angles) : f α = f β := by
  have hπ := Real.two_pi_pos
  -- The second variable.
  have hsnd (s t t' : ℝ) : f (s, t) = f (s, t') := by
    let S := AddSubgroup.closure {2 * Real.pi * Real.sqrt 2, 2 * Real.pi}
    have hd : Dense (S : Set ℝ) := by
      refine dense_addSubgroupClosure_pair_iff.mpr ?_
      rw [mul_div_cancel_left₀ _ hπ.ne']
      exact irrational_sqrt_two
    have hS : ∀ c ∈ S, ∀ t, f (s, t + c) = f (s, t) := by
      intro c hc
      induction hc using AddSubgroup.closure_induction with
      | mem c hc =>
        intro t
        rcases hc with rfl | hc
        · have h := hl s t (2 * Real.pi)
          rw [h₁] at h
          exact h
        · rw [mem_singleton_iff.mp hc]
          exact h₂ s t
      | zero => intro t; rw [add_zero]
      | add c c' _ _ hc hc' => intro t; rw [← add_assoc, hc', hc]
      | neg c _ hc => intro t; rw [← hc (t + -c), neg_add_cancel_right]
    have h₃ : (fun c ↦ f (s, t + c)) = fun _ ↦ f (s, t) :=
      Continuous.ext_on hd (by fun_prop) continuous_const fun c hc ↦ hS c hc t
    have h₄ := congrFun h₃ (t' - t)
    rw [add_sub_cancel] at h₄
    exact h₄.symm
  obtain ⟨s, t⟩ := α
  obtain ⟨s', t'⟩ := β
  have h₃ := hl s t (s' - s)
  rw [add_sub_cancel] at h₃
  rw [← h₃]
  exact hsnd _ _ _

variable {K : Type*} {W : SeedTaperWindow K} {f g : K → Lift → ℝ} {P : ℕ}

/-- The time inverse of the time derivative is the part without angular mean. -/
theorem outerOverlap_timeInv_dir (h : SeedTaperReg W f) (hP : 0 < P) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperTimeInv P (seedTaperDir (seedTaperTimeDir P) f) k q = f k q - seedTaperMean f k q := by
  let D := seedTaperTimeDir P
  let g : K → Lift → ℝ := fun k q ↦ (f k q - seedTaperMean f k q) - seedTaperTimeInv P (seedTaperDir D f) k q
  have hi := (h.dir D).timeInv hP
  have hm := h.mean
  have hfm : SeedTaperReg W fun k q ↦ f k q - seedTaperMean f k q :=
    ⟨fun k ↦ (h.smooth k).sub (hm.smooth k), fun k z hz t s ↦ congrArg₂ (· - ·) (h.per₁ k z hz t s) (hm.per₁ k z hz t s),
      fun k z hz s t ↦ congrArg₂ (· - ·) (h.per₂ k z hz s t) (hm.per₂ k z hz s t)⟩
  have hg : SeedTaperReg W g :=
    ⟨fun k ↦ (hfm.smooth k).sub (hi.1.smooth k), fun k z hz t s ↦ congrArg₂ (· - ·) (hfm.per₁ k z hz t s) (hi.1.per₁ k z hz t s),
      fun k z hz s t ↦ congrArg₂ (· - ·) (hfm.per₂ k z hz s t) (hi.1.per₂ k z hz s t)⟩
  have hmem (α : Angles) : ((q.1, α) : Lift) ∈ W.dom k := ⟨hq.1, mem_univ _⟩
  have hzero (α : Angles) : seedTaperDir D g k (q.1, α) = 0 := by
    have h₁ : seedTaperDir D (seedTaperMean f) k (q.1, α) = 0 :=
      SeedTaperSlow.dir_fast (W := W) (F := seedTaperMean f) (fun _ _ _ _ _ ↦ rfl) hm _ (hmem α)
    have h₂ : seedTaperMean (seedTaperDir D f) k (q.1, α) = 0 := seedTaperMean_dir_fast h _ (hmem α)
    rw [seedTaperDir_sub hfm hi.1 D (hmem α), seedTaperDir_sub h hm D (hmem α), (hi.2 k _ (hmem α)).1, h₁, h₂]
    ring
  have hc : Continuous fun α : Angles ↦ g k (q.1, α) :=
    (hg.smooth k).continuousOn.comp_continuous (by fun_prop) hmem
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  -- The function is constant along the lines of the time derivative.
  have hline (s t r : ℝ) : g k (q.1, (s + r, t + r * Real.sqrt 2)) = g k (q.1, (s, t)) := by
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ g k (q.1, (s + x, t + x * Real.sqrt 2))) 0 x := by
      have h₁ := (hg.differentiableAt (hmem (s + x, t + x * Real.sqrt 2))).hasFDerivAt
      have h₂ : HasDerivAt (fun x : ℝ ↦ ((q.1, (s + x, t + x * Real.sqrt 2)) : Lift)) ((P : ℝ) • D) x := by
        have h₃ : (P : ℝ) • D = ((0, (1, 1 * Real.sqrt 2)) : Lift) := by
          refine Prod.ext (smul_zero _) (Prod.ext ?_ ?_)
          · change (P : ℝ) * (1 / P) = 1
            field_simp
          · change (P : ℝ) * (Real.sqrt 2 / P) = 1 * Real.sqrt 2
            field_simp
        rw [h₃]
        exact (hasDerivAt_const x q.1).prodMk
          (((hasDerivAt_id' x).const_add s).prodMk (((hasDerivAt_id' x).mul_const (Real.sqrt 2)).const_add t))
      have h₄ := h₁.comp_hasDerivAt x h₂
      have h₅ : fderiv ℝ (g k) (q.1, (s + x, t + x * Real.sqrt 2)) ((P : ℝ) • D) = 0 := by
        rw [map_smul]
        change (P : ℝ) * seedTaperDir D g k (q.1, _) = 0
        rw [hzero, mul_zero]
      rw [h₅] at h₄
      exact h₄
    have h₆ := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt) (fun x ↦ (hd x).deriv) r 0
    simpa only [add_zero, zero_mul] using h₆
  have hconst (α : Angles) : g k (q.1, α) = g k q :=
    outerOverlap_eq_of_line hc (fun s t ↦ hg.per₁ k q.1 hq.1 t s) (fun s t ↦ hg.per₂ k q.1 hq.1 s t) hline α q.2
  have hmean : angularMean (fun α ↦ g k (q.1, α)) = 0 := by
    have hcf : Continuous fun α : Angles ↦ f k (q.1, α) := (h.smooth k).continuousOn.comp_continuous (by fun_prop) hmem
    have hci : Continuous fun α : Angles ↦ seedTaperTimeInv P (seedTaperDir D f) k (q.1, α) :=
      (hi.1.smooth k).continuousOn.comp_continuous (by fun_prop) hmem
    have h₁ : (fun α ↦ g k (q.1, α)) = fun α ↦ (f k (q.1, α) + (-1) * seedTaperTimeInv P (seedTaperDir D f) k (q.1, α)) +
        -seedTaperMean f k q := by
      funext α
      change f k (q.1, α) - seedTaperMean f k q - _ = _
      ring
    have h₃ := angularMean_add (f := fun α ↦ f k (q.1, α) + (-1) * seedTaperTimeInv P (seedTaperDir D f) k (q.1, α))
      (g := fun _ ↦ -seedTaperMean f k q) (hcf.add (continuous_const.mul hci)) continuous_const
    have h₄ := angularMean_add (f := fun α ↦ f k (q.1, α))
      (g := fun α ↦ (-1) * seedTaperTimeInv P (seedTaperDir D f) k (q.1, α)) hcf (continuous_const.mul hci)
    rw [h₁, h₃, h₄, angularMean_const_mul, angularMean_const]
    have h₂ : angularMean (fun α ↦ seedTaperTimeInv P (seedTaperDir D f) k (q.1, α)) = 0 := (hi.2 k q hq).2
    rw [h₂]
    change seedTaperMean f k q + -1 * 0 + -seedTaperMean f k q = 0
    ring
  rw [funext hconst, angularMean_const] at hmean
  change (f k q - seedTaperMean f k q) - _ = 0 at hmean
  exact (sub_eq_zero.mp hmean).symm

/-- Two derivatives with constant directions commute. -/
theorem outerOverlap_dir_comm (hf : SeedTaperReg W f) (d e : Lift) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperDir d (seedTaperDir e f) k q = seedTaperDir e (seedTaperDir d f) k q := by
  have hc := hf.contDiffAt hq
  have hD : DifferentiableAt ℝ (fderiv ℝ (f k)) q := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₁ (d e : Lift) : seedTaperDir d (seedTaperDir e f) k q = fderiv ℝ (fderiv ℝ (f k)) q d e :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp q hD.hasFDerivAt).fderiv d
  rw [h₁, h₁]
  exact (hc.isSymmSndFDerivAt (by simp)).eq d e

/-- A family of the class of the window whose time derivative is `e ^ a` times a family of the class. -/
structure OuterOverlapFlat (W : SeedTaperWindow K) (e : K → ℝ) (P a : ℕ) (f : K → Lift → ℝ) : Prop where
  cls : SeedTaperClass W f
  time : SeedTaperClass W fun k q ↦ (e k ^ a)⁻¹ * seedTaperDir (seedTaperTimeDir P) f k q

namespace OuterOverlapFlat

variable {e : K → ℝ} {a : ℕ}

theorem congr (h : OuterOverlapFlat W e P a f) (he : ∀ k, EqOn (g k) (f k) (W.dom k)) : OuterOverlapFlat W e P a g :=
  ⟨h.cls.congr he, h.time.congr fun k _ hq ↦ congrArg ((e k ^ a)⁻¹ * ·) (seedTaperDir_congr he _ k hq)⟩

/-- A family of the class which does not depend on the angles is flat of every order. -/
theorem of_slow (h : SeedTaperClass W f) (hs : SeedTaperSlow W f) : OuterOverlapFlat W e P a f :=
  ⟨h, (seedTaperClass_const (c := fun _ ↦ (0 : ℝ)) (C := 0) fun _ ↦ abs_zero.le).congr fun _ _ hq ↦
    mul_eq_zero_of_right _ (hs.dir_fast h.reg _ hq)⟩

theorem const {c : K → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C) : OuterOverlapFlat W e P a fun k _ ↦ c k :=
  of_slow (seedTaperClass_const hc) fun _ _ _ _ _ ↦ rfl

theorem add (hf : OuterOverlapFlat W e P a f) (hg : OuterOverlapFlat W e P a g) :
    OuterOverlapFlat W e P a fun k q ↦ f k q + g k q :=
  ⟨hf.cls.add hg.cls, (hf.time.add hg.time).congr fun k q hq ↦ by
    beta_reduce
    rw [seedTaperDir_add hf.cls.reg hg.cls.reg _ hq, mul_add]⟩

theorem mul (hf : OuterOverlapFlat W e P a f) (hg : OuterOverlapFlat W e P a g) :
    OuterOverlapFlat W e P a fun k q ↦ f k q * g k q :=
  ⟨hf.cls.mul hg.cls, ((hf.time.mul hg.cls).add (hf.cls.mul hg.time)).congr fun k q hq ↦ by
    beta_reduce
    rw [seedTaperDir_mul hf.cls.reg hg.cls.reg _ hq]
    ring⟩

theorem const_mul (hf : OuterOverlapFlat W e P a f) {c : K → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C) :
    OuterOverlapFlat W e P a fun k q ↦ c k * f k q := (const hc).mul hf

theorem neg (hf : OuterOverlapFlat W e P a f) : OuterOverlapFlat W e P a fun k q ↦ -f k q :=
  (hf.const_mul (c := fun _ ↦ -1) (C := 1) fun _ ↦ by norm_num).congr fun _ _ _ ↦ (neg_one_mul _).symm

theorem sub (hf : OuterOverlapFlat W e P a f) (hg : OuterOverlapFlat W e P a g) :
    OuterOverlapFlat W e P a fun k q ↦ f k q - g k q := (hf.add hg.neg).congr fun _ _ _ ↦ sub_eq_add_neg _ _

theorem sum {B : Type*} (s : Finset B) {F : B → K → Lift → ℝ} (hF : ∀ b ∈ s, OuterOverlapFlat W e P a (F b)) :
    OuterOverlapFlat W e P a fun k q ↦ ∑ b ∈ s, F b k q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const (c := fun _ ↦ 0) (C := 0) fun _ ↦ abs_zero.le).congr fun _ _ _ ↦ Finset.sum_empty
  | insert b s hb ih =>
    exact ((hF b (Finset.mem_insert_self b s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr
      fun _ _ _ ↦ Finset.sum_insert hb

theorem dir (hf : OuterOverlapFlat W e P a f) (d : Lift) : OuterOverlapFlat W e P a (seedTaperDir d f) :=
  ⟨hf.cls.dir d, (hf.time.dir d).congr fun k q hq ↦ by
    rw [seedTaperDir_const_mul (hf.cls.dir _).reg _ d hq, outerOverlap_dir_comm hf.cls.reg _ _ hq]⟩

/-- The time derivative of a family which is flat of order `a` is flat of order `a`. -/
theorem time_dir (hf : OuterOverlapFlat W e P a f) :
    OuterOverlapFlat W e P a (seedTaperDir (seedTaperTimeDir P) f) := hf.dir _

theorem inv (hf : OuterOverlapFlat W e P a f) (hi : SeedTaperClass W fun k q ↦ (f k q)⁻¹)
    (h₀ : ∀ k, ∀ q ∈ W.dom k, f k q ≠ 0) : OuterOverlapFlat W e P a fun k q ↦ (f k q)⁻¹ :=
  ⟨hi, (hf.time.mul (hi.mul hi)).neg.congr fun k q hq ↦ by
    beta_reduce
    rw [seedTaperDir_inv hf.cls.reg _ hq (h₀ k q hq)]
    ring⟩

/-- The integral operator of the layer construction preserves flat families. -/
theorem tail {Γ : K → Lift → ℝ} (hf : OuterOverlapFlat W e P a f) (h : SeedTaperGap W Γ) :
    OuterOverlapFlat W e P a (seedTaperTail W Γ f) := by
  refine ⟨hf.cls.tail h, (hf.time.tail h).congr fun k q hq ↦ ?_⟩
  have hlog {q : Lift} (hq : q ∈ W.dom k) (w : Angles) : seedTaperDir (0, w) (seedTaperLog Γ) k q = 0 :=
    h.slow_log.dir_fast h.log_class.reg w hq
  have h₁ := hf.cls.reg.dir_tail h (seedTaperTimeDir P) hq
  rw [h₁]
  have h₂ : seedTaperDir (seedTaperTimeDir P) (seedTaperLog Γ) k q = 0 := hlog hq _
  rw [h₂]
  change _ * ((0 : ℝ) * f k q - 0 * _ + _) = _
  rw [zero_mul, zero_mul, sub_zero, zero_add]
  unfold seedTaperTail
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  have hm : (((s, q.1.2), q.2) : Lift) ∈ W.dom k :=
    ⟨⟨ordConnected_Ioo.uIcc_subset (W.start_mem k) hq.1.1 hs, hq.1.2⟩, mem_univ _⟩
  have h₃ : seedTaperDir (seedTaperTangent (seedTaperTimeDir P)) (seedTaperLog Γ) k ((s, q.1.2), q.2) = 0 := hlog hm _
  beta_reduce
  rw [h₃, zero_mul, zero_add, mul_left_comm]
  rfl

theorem of_class (hf : SeedTaperClass W f) : OuterOverlapFlat W e P 0 f :=
  ⟨hf, (hf.dir _).congr fun k q _ ↦ by rw [pow_zero, inv_one, one_mul]⟩

section Eps

variable (he : ∀ k, e k ∈ Ioc (0 : ℝ) 1)
include he

/-- Multiplication by `e ^ n` raises the order by `n`. -/
theorem pow_mul (hf : OuterOverlapFlat W e P a f) (n : ℕ) :
    OuterOverlapFlat W e P (a + n) fun k q ↦ e k ^ n * f k q := by
  have h₁ (k : K) : |e k ^ n| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (he k).1.le _)]
    exact pow_le_one₀ (he k).1.le (he k).2
  refine ⟨hf.cls.const_mul h₁, hf.time.congr fun k q hq ↦ ?_⟩
  have h₂ := pow_ne_zero n (he k).1.ne'
  beta_reduce
  rw [seedTaperDir_const_mul hf.cls.reg _ _ hq, pow_add, mul_inv, mul_assoc, inv_mul_cancel_left₀ h₂]

theorem eps_mul (hf : OuterOverlapFlat W e P a f) : OuterOverlapFlat W e P (a + 1) fun k q ↦ e k * f k q :=
  (hf.pow_mul he 1).congr fun k q _ ↦ by
    beta_reduce
    rw [pow_one]

theorem mono (hf : OuterOverlapFlat W e P a f) {b : ℕ} (hb : b ≤ a) : OuterOverlapFlat W e P b f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨hf.cls, (hf.time.const_mul (c := fun k ↦ e k ^ n) (C := 1) fun k ↦ ?_).congr fun k q _ ↦ ?_⟩
  · rw [abs_of_nonneg (pow_nonneg (he k).1.le _)]
    exact pow_le_one₀ (he k).1.le (he k).2
  · have h₂ := pow_ne_zero n (he k).1.ne'
    beta_reduce
    rw [pow_add, mul_inv, mul_assoc, mul_left_comm (e k ^ n), mul_inv_cancel_left₀ h₂]

end Eps

/-- The part without angular mean of a flat family. -/
theorem sub_mean (hP : 0 < P) (hf : OuterOverlapFlat W e P a f) :
    SeedTaperClass W fun k q ↦ (e k ^ a)⁻¹ * (f k q - seedTaperMean f k q) := by
  refine (hf.time.timeInv hP).congr fun k q hq ↦ ?_
  have hc : Continuous fun α : Angles ↦ seedTaperDir (seedTaperTimeDir P) f k (q.1, α) :=
    ((hf.cls.dir _).reg.smooth k).continuousOn.comp_continuous (by fun_prop) fun α ↦ ⟨hq.1, mem_univ _⟩
  have h₁ := outerExactQuiet_timeInv (P := P) (f := seedTaperDir (seedTaperTimeDir P) f)
    (g := fun k q ↦ (e k ^ a)⁻¹ * seedTaperDir (seedTaperTimeDir P) f k q) (k := k) (k' := k) (q := q) hc
      (e k ^ a)⁻¹ 0 fun θ ↦ by rw [sub_zero]
  rw [h₁, outerOverlap_timeInv_dir hf.cls.reg hP hq]

/-- A family of the class whose time derivative is flat of order `a` is flat of order `a`. -/
theorem of_time (hP : 0 < P) (hf : SeedTaperClass W f)
    (h : OuterOverlapFlat W e P a (seedTaperDir (seedTaperTimeDir P) f)) : OuterOverlapFlat W e P a f :=
  ⟨hf, (h.sub_mean hP).congr fun k q hq ↦ by
    have h₁ : seedTaperMean (seedTaperDir (seedTaperTimeDir P) f) k q = 0 := seedTaperMean_dir_fast hf.reg _ hq
    beta_reduce
    rw [h₁, sub_zero]⟩

end OuterOverlapFlat

end NLW
