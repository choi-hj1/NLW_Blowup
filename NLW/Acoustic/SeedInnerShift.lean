module

public import NLW.Acoustic.SeedTaperCompose
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small changes of the radius in the layer algebra

Section 4.1, (4.8). On the negative part of the logarithmic interval a further correction of order
`ε⁴` is added to the graphs in `SeedInnerCorrection`. The corrected graphs are the moving graphs
read at the radius `r + ε² d` with a function `d` of the algebra. The algebra is preserved by this
change of the radius, and the change of a function of the algebra is `ε²` times a function of the
algebra. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The changed radius `r + ε² d`. -/
@[expose] def seedInnerRadius (d : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  q.1.1 + A.eps (A.base k) ^ 2 * d k q

/-- A family read at the changed radius. -/
@[expose] def seedInnerShift (d F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  F k (seedTaperGraphMap (A.seedInnerRadius d k) q)

/-- The change of the radius is at most one and preserves the intervals. -/
structure SeedInnerSmall (d : K → Lift → ℝ) : Prop where
  good : A.Good d
  le_one : ∀ k, ∀ q ∈ A.dom k, |A.eps (A.base k) ^ 2 * d k q| ≤ 1
  mem : ∀ k, ∀ q ∈ A.dom k, A.seedInnerRadius d k q ∈ Ioo (A.lo k) A.hi

variable {A} {d F G : K → Lift → ℝ}

namespace SeedInnerSmall

variable (h : A.SeedInnerSmall d)
include h

theorem radius_good : A.Good (A.seedInnerRadius d) := (good_radius A).add ((Good.eps_pow A 2).mul h.good)

theorem graph_mem {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperGraphMap (A.seedInnerRadius d k) q ∈ A.dom k := ⟨⟨h.mem k q hq, hq.1.2⟩, mem_univ _⟩

theorem shift_reg (hF : SeedTaperReg A.toSeedTaperWindow F) :
    SeedTaperReg A.toSeedTaperWindow (A.seedInnerShift d F) := by
  have hξ := h.radius_good.reg
  refine ⟨fun k q hq ↦ ?_, fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (seedTaperGraphMap (A.seedInnerRadius d k)) q := by
      unfold seedTaperGraphMap
      exact ((hξ.contDiffAt hq).prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd
    exact ((hF.contDiffAt (h.graph_mem hq)).comp q h1).contDiffWithinAt
  · have h1 := hξ.per₁ k z hz t s
    have h2 := (h.graph_mem (q := (z, (s, t))) ⟨hz, mem_univ _⟩).1
    change F k ((A.seedInnerRadius d k (z, (s + 2 * Real.pi, t)), z.2), (s + 2 * Real.pi, t)) = _
    rw [show A.seedInnerRadius d k (z, (s + 2 * Real.pi, t)) = A.seedInnerRadius d k (z, (s, t)) from h1]
    exact hF.per₁ k _ h2 t s
  · have h1 := hξ.per₂ k z hz s t
    have h2 := (h.graph_mem (q := (z, (s, t))) ⟨hz, mem_univ _⟩).1
    change F k ((A.seedInnerRadius d k (z, (s, t + 2 * Real.pi)), z.2), (s, t + 2 * Real.pi)) = _
    rw [show A.seedInnerRadius d k (z, (s, t + 2 * Real.pi)) = A.seedInnerRadius d k (z, (s, t)) from h1]
    exact hF.per₂ k _ h2 s t

/-- The chain rule. -/
theorem dir_shift (hF : SeedTaperReg A.toSeedTaperWindow F) (e : Lift) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir e (A.seedInnerShift d F) k q =
      (e.1.1 + A.eps (A.base k) ^ 2 * seedTaperDir e d k q) * A.seedInnerShift d (seedTaperDir ((1, 0), 0) F) k q +
        A.seedInnerShift d (seedTaperDir (seedTaperTangent e) F) k q := by
  have h₁ := seedTaper_fderiv_comp_graph (h.radius_good.reg.differentiableAt hq)
    (hF.differentiableAt (h.graph_mem hq)) (Filter.EventuallyEq.refl _ _) e
  refine h₁.trans (congrArg (· * _ + _) ?_)
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  exact DFunLike.congr_fun ((ℓ.hasFDerivAt (x := q)).add
    ((h.good.reg.differentiableAt hq).hasFDerivAt.const_mul (A.eps (A.base k) ^ 2))).fderiv e

private theorem wt_le {k : K} {q : Lift} (hq : q ∈ A.dom k) {r : ℝ} (hr : |r - q.1.1| ≤ 1) :
    1 + A.hi - r ≤ 2 * A.wt q := by
  have h₁ := A.one_le_wt hq
  have h₂ := (abs_le.mp hr).1
  change 1 + A.hi - r ≤ 2 * (1 + A.hi - q.1.1)
  change 1 ≤ 1 + A.hi - q.1.1 at h₁
  linarith only [h₁, h₂]

private theorem radius_sub {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    |A.seedInnerRadius d k q - q.1.1| ≤ 1 := by
  rw [seedInnerRadius, add_sub_cancel_left]
  exact h.le_one k q hq

private theorem shift_zero (hF : SeedTaperClass A.toSeedTaperWindow F) :
    SeedTaperJets A.toSeedTaperWindow 0 (A.seedInnerShift d F) := by
  obtain ⟨C, hC, b, hb⟩ := (hF 0).exists_abs_le
  refine seedTaperJets_zero_of_abs_le (h.shift_reg hF.reg) (C := C * 2 ^ b) (by positivity) b fun k q hq ↦ ?_
  have hm := h.graph_mem hq
  refine (hb k _ hm).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (A.one_le_wt hm))
    (h.wt_le hq (h.radius_sub hq)) b) hC

private theorem shift_class (hF : SeedTaperClass A.toSeedTaperWindow F) :
    SeedTaperClass A.toSeedTaperWindow (A.seedInnerShift d F) := by
  intro n
  induction n generalizing F with
  | zero => exact h.shift_zero hF
  | succ n ih =>
    refine (h.shift_zero hF).succ_of_dir fun e ↦ ?_
    have hc : SeedTaperClass A.toSeedTaperWindow fun k q ↦
        e.1.1 + A.eps (A.base k) ^ 2 * seedTaperDir e d k q :=
      (Good.const (A := A) e.1.1).1.add ((Good.eps_pow (A := A) 2).1.mul (h.good.1.dir e))
    exact ((hc n).mul (ih (hF.dir _))).add (ih (hF.dir _)) |>.congr fun k q hq ↦ h.dir_shift hF.reg e hq

/-- The algebra is preserved by a small change of the radius. -/
theorem shift_good (hF : A.Good F) : A.Good (A.seedInnerShift d F) := by
  refine ⟨h.shift_class hF.1, ?_⟩
  obtain ⟨f, hf⟩ := hF.2
  obtain ⟨x, hx⟩ := h.radius_good.2
  refine ⟨fun i r θ v ↦ f i (x i r θ v) θ v, fun k q hq ↦ ?_⟩
  refine (hf k (h.graph_mem hq)).trans ?_
  change f (A.base k) (A.seedInnerRadius d k q) (q.2 - _ • q.1.2) (A.point k q.1.2) = _
  rw [hx k hq]
  rfl

private theorem quotient_zero (hF : SeedTaperClass A.toSeedTaperWindow F) : SeedTaperJets A.toSeedTaperWindow 0 fun k q ↦
    (A.eps (A.base k) ^ 2)⁻¹ * (A.seedInnerShift d F k q - F k q) := by
  obtain ⟨C, hC, b, hb⟩ := (hF.dir ((1, 0), 0) 0).exists_abs_le
  obtain ⟨D, hD, c, hc⟩ := (h.good.1 0).exists_abs_le
  have hreg : SeedTaperReg A.toSeedTaperWindow fun k q ↦
      (A.eps (A.base k) ^ 2)⁻¹ * (A.seedInnerShift d F k q - F k q) := by
    refine ⟨fun k ↦ contDiffOn_const.mul (((h.shift_reg hF.reg).smooth k).sub (hF.reg.smooth k)),
      fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
    · exact congrArg₂ (fun a b ↦ (A.eps (A.base k) ^ 2)⁻¹ * (a - b)) ((h.shift_reg hF.reg).per₁ k z hz t s)
        (hF.reg.per₁ k z hz t s)
    · exact congrArg₂ (fun a b ↦ (A.eps (A.base k) ^ 2)⁻¹ * (a - b)) ((h.shift_reg hF.reg).per₂ k z hz s t)
        (hF.reg.per₂ k z hz s t)
  refine seedTaperJets_zero_of_abs_le hreg (C := C * 2 ^ b * D) (by positivity) (b + c) fun k q hq ↦ ?_
  have hw := A.one_le_wt hq
  have hε : 0 < A.eps (A.base k) ^ 2 := pow_pos (A.eps_pos _) 2
  let g : ℝ → ℝ := fun r ↦ F k ((r, q.1.2), q.2)
  let s : Set ℝ := Ioo (A.lo k) A.hi ∩ Metric.closedBall q.1.1 1
  have hs : Convex ℝ s := (convex_Ioo _ _).inter (convex_closedBall _ _)
  have hg : ∀ r ∈ s, HasDerivWithinAt g (seedTaperDir ((1, 0), 0) F k ((r, q.1.2), q.2)) s r := fun r hr ↦ by
    have h₁ := (hF.reg.differentiableAt (k := k) (q := ((r, q.1.2), q.2)) ⟨⟨hr.1, hq.1.2⟩, mem_univ _⟩).hasFDerivAt
    have h₂ : HasDerivAt (fun r : ℝ ↦ (((r, q.1.2), q.2) : Lift)) ((1, 0), 0) r :=
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r q.1.2)).prodMk (hasDerivAt_const r q.2)
    exact (h₁.comp_hasDerivAt r h₂).hasDerivWithinAt
  have hbound : ∀ r ∈ s, ‖seedTaperDir ((1, 0), 0) F k ((r, q.1.2), q.2)‖ ≤ C * (2 * A.wt q) ^ b := fun r hr ↦ by
    have hm : (((r, q.1.2), q.2) : Lift) ∈ A.dom k := ⟨⟨hr.1, hq.1.2⟩, mem_univ _⟩
    refine (hb k _ hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (A.one_le_wt hm))
      (h.wt_le hq ?_) b) hC)
    rw [← Real.dist_eq]
    exact Metric.mem_closedBall.mp hr.2
  have hmv := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound
    (x := q.1.1) (y := A.seedInnerRadius d k q) ⟨hq.1.1, Metric.mem_closedBall_self zero_le_one⟩
    ⟨h.mem k q hq, Metric.mem_closedBall.mpr (by rw [Real.dist_eq]; exact h.radius_sub hq)⟩
  have h₃ : ‖A.seedInnerRadius d k q - q.1.1‖ = A.eps (A.base k) ^ 2 * |d k q| := by
    rw [seedInnerRadius, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
  rw [h₃] at hmv
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  calc _ ≤ (A.eps (A.base k) ^ 2)⁻¹ * (C * (2 * A.wt q) ^ b * (A.eps (A.base k) ^ 2 * |d k q|)) :=
        mul_le_mul_of_nonneg_left hmv (inv_pos.mpr hε).le
    _ = C * (2 * A.wt q) ^ b * |d k q| := by
        have hε₀ := (A.eps_pos (A.base k)).ne'
        field_simp
    _ ≤ C * (2 * A.wt q) ^ b * (D * A.wt q ^ c) := mul_le_mul_of_nonneg_left (hc k q hq) (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

private theorem quotient_class (hF : SeedTaperClass A.toSeedTaperWindow F) :
    SeedTaperClass A.toSeedTaperWindow fun k q ↦
      (A.eps (A.base k) ^ 2)⁻¹ * (A.seedInnerShift d F k q - F k q) := by
  intro n
  induction n generalizing F with
  | zero => exact h.quotient_zero hF
  | succ n ih =>
    refine (h.quotient_zero hF).succ_of_dir fun e ↦ ?_
    have h₁ : SeedTaperJets A.toSeedTaperWindow n fun k q ↦ e.1.1 * ((A.eps (A.base k) ^ 2)⁻¹ *
        (A.seedInnerShift d (seedTaperDir ((1, 0), 0) F) k q - seedTaperDir ((1, 0), 0) F k q)) :=
      ((Good.const (A := A) e.1.1).1 n).mul (ih (hF.dir _))
    have h₂ := (h.good.1.dir e n).mul (h.shift_class (hF.dir ((1, 0), 0)) n)
    refine ((h₁.add h₂).add (ih (hF.dir (seedTaperTangent e)))).congr fun k q hq ↦ ?_
    have hε : A.eps (A.base k) ^ 2 ≠ 0 := pow_ne_zero 2 (A.eps_pos _).ne'
    have h₃ : seedTaperDir e (fun k q ↦ (A.eps (A.base k) ^ 2)⁻¹ * (A.seedInnerShift d F k q - F k q)) k q =
        (A.eps (A.base k) ^ 2)⁻¹ * (seedTaperDir e (A.seedInnerShift d F) k q - seedTaperDir e F k q) :=
      DFunLike.congr_fun ((((h.shift_reg hF.reg).differentiableAt hq).hasFDerivAt.sub
        (hF.reg.differentiableAt hq).hasFDerivAt).const_mul (A.eps (A.base k) ^ 2)⁻¹).fderiv e
    have h₄ : seedTaperDir e F k q = e.1.1 * seedTaperDir ((1, 0), 0) F k q +
        seedTaperDir (seedTaperTangent e) F k q := by
      have h₅ : e = e.1.1 • (((1, 0), 0) : Lift) + seedTaperTangent e := by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change e.1.1 = e.1.1 * 1 + 0
          ring
        · change e.1.2 = e.1.1 • (0 : ℝ × ℝ) + e.1.2
          rw [smul_zero, zero_add]
        · change e.2 = e.1.1 • (0 : Angles) + e.2
          rw [smul_zero, zero_add]
      change fderiv ℝ (F k) q e = e.1.1 * fderiv ℝ (F k) q ((1, 0), 0) + fderiv ℝ (F k) q (seedTaperTangent e)
      conv_lhs => rw [h₅, map_add, map_smul, smul_eq_mul]
    change seedTaperDir e (fun k q ↦ (A.eps (A.base k) ^ 2)⁻¹ * (A.seedInnerShift d F k q - F k q)) k q = _
    rw [h₃, h.dir_shift hF.reg e hq, h₄]
    have hε₀ := (A.eps_pos (A.base k)).ne'
    field_simp
    ring

/-- The change of a function of the algebra under a small change of the radius is `ε²` times a
function of the algebra. -/
theorem shift_eqMod (hF : A.Good F) : A.EqMod 2 (A.seedInnerShift d F) F := by
  refine ⟨fun k q ↦ (A.eps (A.base k) ^ 2)⁻¹ * (A.seedInnerShift d F k q - F k q),
    ⟨h.quotient_class hF.1, ?_⟩, fun k q _ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := (h.shift_good hF).2.sub hF.2
    exact ⟨fun i r θ v ↦ (A.eps i ^ 2)⁻¹ * f i r θ v, fun k q hq ↦ congrArg (_ * ·) (hf k hq)⟩
  · rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (A.eps_pos _).ne'), add_sub_cancel]

end SeedInnerSmall

end SeedTaperAtlas

end NLW
