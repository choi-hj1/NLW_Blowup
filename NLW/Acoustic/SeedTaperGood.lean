module

public import NLW.Acoustic.SeedTaperRotate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Global families in the class and congruences in powers of `ε`

Section 4.2. The coefficients of the layer are the families which belong to the class and come from
functions on the sphere. They form an algebra which is closed under all operations of the layer
recursion. Two families are congruent modulo `ε^m` if their difference is `ε^m` times a family of
this algebra. These congruences are used in `SeedTaperSignGraph` and in the `SeedInner` files.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

section Slow

variable {K : Type*} {W : SeedTaperWindow K} {F G Γ : K → Lift → ℝ}

theorem SeedTaperSlow.comp₂ (hF : SeedTaperSlow W F) (hG : SeedTaperSlow W G) (φ : ℝ → ℝ → ℝ) :
    SeedTaperSlow W (fun k q ↦ φ (F k q) (G k q)) := fun k z hz α β ↦
  congrArg₂ φ (hF k z hz α β) (hG k z hz α β)

theorem seedTaperMean_slow (F : K → Lift → ℝ) : SeedTaperSlow W (seedTaperMean F) :=
  fun _ _ _ _ _ ↦ rfl

theorem SeedTaperGap.slow (h : SeedTaperGap W Γ) : SeedTaperSlow W Γ := fun k _ hz _ _ ↦
  h.indep k _ ⟨hz, mem_univ _⟩ _ ⟨hz, mem_univ _⟩ rfl

theorem SeedTaperGap.slow_root (h : SeedTaperGap W Γ) : SeedTaperSlow W (seedTaperRoot Γ) :=
  fun k z hz α β ↦ congrArg (layerRoot · z.1) (h.slow k z hz α β)

theorem SeedTaperGap.slow_log (h : SeedTaperGap W Γ) : SeedTaperSlow W (seedTaperLog Γ) :=
  h.slow_root.comp₂ h.slow_root fun a _ ↦ Real.log a

theorem SeedTaperGap.slow_rate (h : SeedTaperGap W Γ) : SeedTaperSlow W (seedTaperRate Γ) :=
  h.slow.comp₂ h.slow_root fun a b ↦ (a + b)⁻¹

theorem SeedTaperSlow.prim (hF : SeedTaperSlow W F) : SeedTaperSlow W (seedTaperPrim F) := by
  intro k z hz α β
  have h0 : (0 : ℝ) ∈ Ioo (W.lo k) W.hi := ⟨by linarith only [W.lo_lt k], W.hi_pos⟩
  exact intervalIntegral.integral_congr fun s hs ↦
    hF k (s, z.2) ⟨ordConnected_Ioo.uIcc_subset h0 hz.1 hs, hz.2⟩ α β

theorem SeedTaperSlow.tail (hF : SeedTaperSlow W F) (h : SeedTaperGap W Γ) :
    SeedTaperSlow W (seedTaperTail W Γ F) := by
  intro k z hz α β
  refine congrArg₂ (fun a b : ℝ ↦ a⁻¹ * b) (h.slow_root k z hz α β)
    (intervalIntegral.integral_congr fun s hs ↦ ?_)
  have hm : (s, z.2) ∈ W.slab k :=
    ⟨ordConnected_Ioo.uIcc_subset (W.start_mem k) hz.1 hs, hz.2⟩
  exact congrArg₂ (· * ·) (h.slow_root k _ hm α β) (hF k _ hm α β)

/-- The radial derivative of the coefficient `Γ` vanishes. -/
theorem SeedTaperGap.dir_radial (h : SeedTaperGap W Γ) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperDir ((1, 0), 0) Γ k q = 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (((s, q.1.2), q.2) : Lift)) ((1, 0), 0) q.1.1 :=
    ((hasDerivAt_id' q.1.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have h2 := (h.cls.reg.differentiableAt hq).hasFDerivAt.comp_hasDerivAt q.1.1 h1
  refine (h2.congr_of_eventuallyEq (f₁ := fun _ ↦ Γ k q) ?_).unique (hasDerivAt_const _ _)
  filter_upwards [isOpen_Ioo.mem_nhds hq.1.1] with s hs
  exact h.indep k _ hq _ ⟨⟨hs, hq.1.2⟩, mem_univ _⟩ rfl

theorem SeedTaperGap.dir_radial_root (h : SeedTaperGap W Γ) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperDir ((1, 0), 0) (seedTaperRoot Γ) k q =
      seedTaperRoot Γ k q * seedTaperRate Γ k q := by
  rw [h.dir_root _ hq, h.dir_radial hq]
  change _ * (((1 : ℝ) - _ * 0) * _) = _
  ring

theorem SeedTaperGap.dir_radial_rate (h : SeedTaperGap W Γ) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperDir ((1, 0), 0) (seedTaperRate Γ) k q =
      -(seedTaperRoot Γ k q * seedTaperRate Γ k q *
        (seedTaperRate Γ k q * seedTaperRate Γ k q)) := by
  rw [h.dir_rate _ hq, h.dir_radial hq, h.dir_radial_root hq, zero_add]

/-- The radial derivative of the primitive is the integrand. -/
theorem SeedTaperReg.dir_radial_prim (h : SeedTaperReg W F) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperDir ((1, 0), 0) (seedTaperPrim F) k q = F k q := by
  rw [h.dir_prim _ hq]
  have h3 : seedTaperTangent ((1, 0), 0) = 0 := rfl
  simp only [seedTaperPrim, h3, seedTaperDir, map_zero, intervalIntegral.integral_zero, one_mul,
    add_zero]

end Slow

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F G Γ : K → Lift → ℝ}

/-- The algebra of the layer coefficients. -/
@[expose] def Good (A : SeedTaperAtlas ι K) (F : K → Lift → ℝ) : Prop :=
  SeedTaperClass A.toSeedTaperWindow F ∧ A.Global F

namespace Good

theorem reg (h : A.Good F) : SeedTaperReg A.toSeedTaperWindow F := h.1.reg

theorem congr (h : A.Good F) (he : ∀ k, EqOn (G k) (F k) (A.dom k)) : A.Good G :=
  ⟨h.1.congr he, h.2.congr he⟩

theorem add (hF : A.Good F) (hG : A.Good G) : A.Good (fun k q ↦ F k q + G k q) :=
  ⟨hF.1.add hG.1, hF.2.add hG.2⟩

theorem sub (hF : A.Good F) (hG : A.Good G) : A.Good (fun k q ↦ F k q - G k q) :=
  ⟨hF.1.sub hG.1, hF.2.sub hG.2⟩

theorem mul (hF : A.Good F) (hG : A.Good G) : A.Good (fun k q ↦ F k q * G k q) :=
  ⟨hF.1.mul hG.1, hF.2.mul hG.2⟩

theorem neg (hF : A.Good F) : A.Good (fun k q ↦ -F k q) := ⟨hF.1.neg, hF.2.neg⟩

theorem sum {B : Type*} (s : Finset B) {F : B → K → Lift → ℝ} (hF : ∀ b ∈ s, A.Good (F b)) :
    A.Good (fun k q ↦ ∑ b ∈ s, F b k q) :=
  ⟨SeedTaperClass.sum s fun b hb ↦ (hF b hb).1, Global.sum s fun b hb ↦ (hF b hb).2⟩

variable (A) in
theorem const (c : ℝ) : A.Good (fun _ _ ↦ c) :=
  ⟨seedTaperClass_const (C := |c|) fun _ ↦ le_rfl, A.global_const fun _ ↦ c⟩

variable (A) in
theorem eps : A.Good (fun k _ ↦ A.eps (A.base k)) :=
  ⟨seedTaperClass_const (C := 1) A.abs_eps_le, A.global_const A.eps⟩

variable (A) in
theorem eps_pow (n : ℕ) : A.Good (fun k _ ↦ A.eps (A.base k) ^ n) :=
  ⟨seedTaperClass_const (C := 1) fun k ↦ by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (A.abs_eps_le k), A.global_const fun i ↦ A.eps i ^ n⟩

theorem dirR (hF : A.Good F) : A.Good (seedTaperDir ((1, 0), 0) F) :=
  ⟨hF.1.dir _, hF.2.dir_radial hF.reg⟩

theorem dirF (hF : A.Good F) (w : Angles) : A.Good (seedTaperDir (0, w) F) :=
  ⟨hF.1.dir _, hF.2.dir_fast hF.reg w⟩

theorem dirT (hF : A.Good F) : A.Good (seedTaperDir (seedTaperTimeDir A.time) F) := hF.dirF _

theorem mean (hF : A.Good F) : A.Good (seedTaperMean F) := ⟨hF.1.mean, hF.2.mean hF.reg⟩

theorem timeInv (hF : A.Good F) : A.Good (seedTaperTimeInv A.time F) :=
  ⟨hF.1.timeInv A.time_pos, hF.2.timeInv hF.reg⟩

theorem prim (hF : A.Good F) : A.Good (seedTaperPrim F) := ⟨hF.1.prim, hF.2.prim⟩

theorem rot (hF : A.Good F) (a : Plane) : A.Good (A.rot a F) :=
  ⟨rot_class hF.1 a, hF.2.rot hF.reg a⟩

theorem tail (hF : A.Good F) (h : SeedTaperGap A.toSeedTaperWindow Γ) (hΓ : A.Global Γ) :
    A.Good (seedTaperTail A.toSeedTaperWindow Γ F) := ⟨hF.1.tail h, hF.2.tail hΓ⟩

theorem inv (hF : A.Good F) {c : ℝ} (hc : 0 < c) (hlow : ∀ k, ∀ q ∈ A.dom k, c ≤ F k q) :
    A.Good (fun k q ↦ (F k q)⁻¹) := ⟨hF.1.inv hc hlow, hF.2.comp Inv.inv⟩

/-- For a family without angular dependence the slow part of a rotation comes
from functions on the sphere. -/
theorem slowRot (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) (a : Plane) :
    A.Good (A.slowRot a F) := by
  refine ⟨slowRot_class hF.1 a, ((A.global_const fun i ↦ (A.eps i)⁻¹).mul
    (hF.2.rot hF.reg a)).congr fun k q hq ↦ ?_⟩
  change _ = (A.eps (A.base k))⁻¹ * A.rot a F k q
  rw [rot_eq_of_slow hs hF.reg a hq, inv_mul_cancel_left₀ (A.eps_pos _).ne']

end Good

/-- The rotation of a family without angular dependence has none. -/
theorem slowRot_slow (hs : SeedTaperSlow A.toSeedTaperWindow F) (a : Plane) :
    SeedTaperSlow A.toSeedTaperWindow (A.slowRot a F) := by
  intro k z hz α β
  have h1 (d : Lift) : seedTaperDir d F k (z, α) = seedTaperDir d F k (z, β) := by
    have h2 : (fun p : Lift ↦ F k (p + (0, β - α))) =ᶠ[𝓝 (z, α)] F k := by
      filter_upwards [(A.isOpen_dom k).mem_nhds (show ((z, α) : Lift) ∈ A.dom k from
        ⟨hz, mem_univ _⟩)] with p hp
      have h3 : p + (0, β - α) = (p.1, p.2 + (β - α)) := Prod.ext (add_zero _) rfl
      rw [h3]
      exact hs k p.1 hp.1 _ _
    have h3 := h2.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at h3
    have h4 : ((z, α) : Lift) + (0, β - α) = (z, β) := by
      refine Prod.ext (add_zero _) ?_
      change α + (β - α) = β
      rw [add_sub_cancel]
    rw [h4] at h3
    exact (DFunLike.congr_fun h3 d).symm
  have h5 : A.frame a k (z, α) = A.frame a k (z, β) := rfl
  simp only [SeedTaperAtlas.slowRot, h1, h5]

/-- Congruence modulo a power of `ε` with coefficients in the algebra. -/
@[expose] def EqMod (A : SeedTaperAtlas ι K) (m : ℕ) (F G : K → Lift → ℝ) : Prop :=
  ∃ E, A.Good E ∧ ∀ k, ∀ q ∈ A.dom k, F k q = G k q + A.eps (A.base k) ^ m * E k q

namespace EqMod

variable {m n : ℕ} {F' G' H : K → Lift → ℝ}

theorem of_eq (h : ∀ k, EqOn (F k) (G k) (A.dom k)) : A.EqMod m F G :=
  ⟨fun _ _ ↦ 0, Good.const A 0, fun k q hq ↦ by rw [h k hq, mul_zero, add_zero]⟩

theorem trans (h : A.EqMod m F G) (h' : A.EqMod m G H) : A.EqMod m F H := by
  obtain ⟨E, hE, he⟩ := h
  obtain ⟨E', hE', he'⟩ := h'
  exact ⟨_, hE.add hE', fun k q hq ↦ by rw [he k q hq, he' k q hq]; ring⟩

theorem symm (h : A.EqMod m F G) : A.EqMod m G F := by
  obtain ⟨E, hE, he⟩ := h
  exact ⟨_, hE.neg, fun k q hq ↦ by rw [he k q hq]; ring⟩

theorem add (h : A.EqMod m F G) (h' : A.EqMod m F' G') :
    A.EqMod m (fun k q ↦ F k q + F' k q) (fun k q ↦ G k q + G' k q) := by
  obtain ⟨E, hE, he⟩ := h
  obtain ⟨E', hE', he'⟩ := h'
  exact ⟨_, hE.add hE', fun k q hq ↦ by beta_reduce; rw [he k q hq, he' k q hq]; ring⟩

theorem mul_left (h : A.EqMod m F G) (hH : A.Good H) :
    A.EqMod m (fun k q ↦ H k q * F k q) (fun k q ↦ H k q * G k q) := by
  obtain ⟨E, hE, he⟩ := h
  exact ⟨_, hH.mul hE, fun k q hq ↦ by beta_reduce; rw [he k q hq]; ring⟩

/-- Multiplication by a power of `ε` raises the order of a congruence. -/
theorem eps_pow_mul (h : A.EqMod m F G) (n : ℕ) :
    A.EqMod (n + m) (fun k q ↦ A.eps (A.base k) ^ n * F k q)
      (fun k q ↦ A.eps (A.base k) ^ n * G k q) := by
  obtain ⟨E, hE, he⟩ := h
  exact ⟨E, hE, fun k q hq ↦ by beta_reduce; rw [he k q hq, pow_add]; ring⟩

theorem mono (h : A.EqMod n F G) (hm : m ≤ n) : A.EqMod m F G := by
  obtain ⟨E, hE, he⟩ := h
  refine ⟨_, (Good.eps_pow A (n - m)).mul hE, fun k q hq ↦ ?_⟩
  rw [he k q hq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]

theorem congr (h : A.EqMod m F G) (hF : ∀ k, EqOn (F' k) (F k) (A.dom k))
    (hG : ∀ k, EqOn (G' k) (G k) (A.dom k)) : A.EqMod m F' G' := by
  obtain ⟨E, hE, he⟩ := h
  exact ⟨E, hE, fun k q hq ↦ by rw [hF k hq, hG k hq, he k q hq]⟩

end EqMod

end SeedTaperAtlas

end NLW
