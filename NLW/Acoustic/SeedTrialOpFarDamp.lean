module

public import NLW.Acoustic.SeedTrialOpFarPair
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The damping term of a trial field in the outer prescription

Proof of Lemma 6.2, the terms with `δ` on the outer interval. The damping adds the term `k δ ℋ / (2
w)` to the scaled equation (3.5), where `k = 1 + 2 α`. Its variation, averaged on the segment from
the base to the trial field, is a first-order operator. Its coefficients, without the factor `δ`,
have polynomially bounded derivatives and depend on the first derivatives of the trial field with a
polynomial Lipschitz constant. Applied to the trial field itself the operator is the difference of
the values of `k ℋ / (2 w)`.
-/

public section

set_option linter.concreteInstances false

open Finset Set MeasureTheory
open scoped ContDiff Topology Interval

namespace NLW

open ScaledAcousticJet

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

/-- The variation of `k ℋ / (2 w)` at the base `b`, `k = 1 + 2 α`. -/
@[expose] noncomputable def seedTrialOpDampVar (α L κ : ℝ) (b : SeedTrialOpInv) (t : SeedTrialOpInvArg) : ℝ :=
  1 / 2 * ((1 + 2 * α) * ((seedTrialOpVarN α L κ b t * b.slope α - b.numerator α L κ * (α * t.q₁)) *
    ((b.slope α)⁻¹ * (b.slope α)⁻¹)))

/-- The coefficients of the damping term, averaged on the segment from `p` to `p + w`. -/
@[expose] noncomputable def seedTrialOpDamp₁ (α L κ : ℝ) (p w : Frame → ℝ) (k : Frame) : ℝ :=
  ∫ t in (0 : ℝ)..1, seedTrialOpDampVar α L κ (seedTrialOpInvOf (p + t • w) 0)
    (seedTrialOpArgOf (p + t • w) 0 (Pi.single k 1) 0)

/-- The coefficients of the damping term for the equation with the parameter `α`. -/
@[expose] noncomputable def seedTrialOpFarDamp₁ (q : JoinedParams) (α : ℝ) (A V : Smooth) (k : Frame)
    (z : Outer) : ℝ :=
  seedTrialOpDamp₁ α q.L (1 + q.ε * z.1) (seedTrialOpFirstAt q A z) (seedTrialOpTrialAt q V z) k

section Exact

variable (α L κ : ℝ)

/-- The variation is linear in the first derivatives of the argument. -/
theorem seedTrialOpDampVar_sum (u q : Frame → ℝ) :
    ∑ k, seedTrialOpDampVar α L κ (seedTrialOpInvOf u 0) (seedTrialOpArgOf u 0 (Pi.single k 1) 0) * q k =
      seedTrialOpDampVar α L κ (seedTrialOpInvOf u 0) (seedTrialOpArgOf u 0 q 0) := by
  let b := seedTrialOpInvOf u 0
  let W := (b.slope α)⁻¹ * (b.slope α)⁻¹
  let c₀ := 1 / 2 * ((1 + 2 * α) * ((4 - 4 * (α * (κ * b.R))) * b.slope α * W))
  let c₁ := -(1 / 2 * ((1 + 2 * α) * (b.numerator α L κ * α * W)))
  let c₂ := -(1 / 2 * ((1 + 2 * α) * (α * (angularCoeff α L κ * 2) * b.slope α * W)))
  have key (q : Frame → ℝ) : seedTrialOpDampVar α L κ b (seedTrialOpArgOf u 0 q 0) =
      c₀ * q none + c₁ * q (some none) + c₂ * ∑ i, u (some (some i)) * q (some (some i)) := by
    simp only [seedTrialOpDampVar, seedTrialOpVarN, seedTrialOpArgOf, c₀, c₁, c₂, W]
    ring
  have hsingle (n : Frame) : ∑ k, (Pi.single k (1 : ℝ) : Frame → ℝ) n * q k = q n := by
    simp [Pi.single_apply]
  change ∑ k, seedTrialOpDampVar α L κ b _ * q k = seedTrialOpDampVar α L κ b _
  rw [key q]
  simp only [key, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hsingle]
  congr 2
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, hsingle]

variable {α L κ}

/-- The derivative of `k ℋ / (2 w)` along a segment of first jets. -/
private theorem hasDerivAt_quotient (p w : Frame → ℝ) {t : ℝ}
    (ht : (seedTrialOpInvOf (p + t • w) 0).slope α ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / 2 * ((1 + 2 * α) * ((seedTrialOpInvOf (p + t • w) 0).numerator α L κ *
      ((seedTrialOpInvOf (p + t • w) 0).slope α)⁻¹)))
        (seedTrialOpDampVar α L κ (seedTrialOpInvOf (p + t • w) 0) (seedTrialOpArgOf (p + t • w) 0 w 0)) t := by
  have hc (n : Frame) : HasDerivAt (fun t : ℝ => (p + t • w) n) (w n) t := by
    have h := ((hasDerivAt_id' t).mul_const (w n)).const_add (p n)
    rw [one_mul] at h
    exact h
  have hR : HasDerivAt (fun t : ℝ => (seedTrialOpInvOf (p + t • w) 0).R) (2 * w none) t := (hc none).const_mul 2
  have hs : HasDerivAt (fun t : ℝ => (seedTrialOpInvOf (p + t • w) 0).s)
      (∑ i : Fin 3, (w (some (some i)) * (p + t • w) (some (some i)) +
        (p + t • w) (some (some i)) * w (some (some i)))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun (i : Fin 3) (t : ℝ) => (p + t • w) (some (some i)) *
      (p + t • w) (some (some i))) fun i _ => (hc (some (some i))).fun_mul (hc (some (some i)))
  have hN : HasDerivAt (fun t : ℝ => (seedTrialOpInvOf (p + t • w) 0).numerator α L κ)
      (seedTrialOpVarN α L κ (seedTrialOpInvOf (p + t • w) 0) (seedTrialOpArgOf (p + t • w) 0 w 0)) t := by
    refine (((hR.const_mul 2).fun_sub (((hR.fun_mul hR).const_mul κ).const_mul α)).fun_sub
      ((hs.const_mul (angularCoeff α L κ)).const_mul α)).congr_deriv ?_
    have h₁ : ∑ i : Fin 3, (w (some (some i)) * (p + t • w) (some (some i)) +
        (p + t • w) (some (some i)) * w (some (some i))) =
          2 * ∑ i : Fin 3, (p + t • w) (some (some i)) * w (some (some i)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [h₁]
    simp only [seedTrialOpVarN, seedTrialOpArgOf]
    ring
  have hw : HasDerivAt (fun t : ℝ => (seedTrialOpInvOf (p + t • w) 0).slope α) (α * w (some none)) t :=
    ((hc (some none)).const_mul α).const_add 1
  refine (((hN.fun_mul (hw.fun_inv ht)).const_mul (1 + 2 * α)).const_mul (1 / 2)).congr_deriv ?_
  simp only [seedTrialOpDampVar]
  have h₂ : (seedTrialOpArgOf (p + t • w) 0 w 0).q₁ = w (some none) := rfl
  rw [h₂]
  field_simp
  ring

/-- Proof of Lemma 6.2, the terms with `δ` on the outer interval: the averaged variation applied to
the trial field is the difference of the values of `k ℋ / (2 w)`. -/
theorem seedTrialOpDamp₁_sum (p w : Frame → ℝ)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (p + t • w) 0).slope α ≠ 0) :
    ∑ k, seedTrialOpDamp₁ α L κ p w k * w k =
      1 / 2 * ((1 + 2 * α) * ((seedTrialOpInvOf (p + w) 0).numerator α L κ *
          ((seedTrialOpInvOf (p + w) 0).slope α)⁻¹)) -
        1 / 2 * ((1 + 2 * α) * ((seedTrialOpInvOf p 0).numerator α L κ * ((seedTrialOpInvOf p 0).slope α)⁻¹)) := by
  have hcoord (n : Frame) : Continuous fun t : ℝ => (p + t • w) n :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hslope : Continuous fun t : ℝ => (seedTrialOpInvOf (p + t • w) 0).slope α :=
    continuous_const.add (continuous_const.mul (hcoord _))
  have hs : Continuous fun t : ℝ => (seedTrialOpInvOf (p + t • w) 0).s :=
    continuous_finsetSum (f := fun (i : Fin 3) (t : ℝ) => (p + t • w) (some (some i)) *
      (p + t • w) (some (some i))) Finset.univ fun i _ => (hcoord _).fun_mul (hcoord _)
  have hR : Continuous fun t : ℝ => (seedTrialOpInvOf (p + t • w) 0).R := continuous_const.mul (hcoord _)
  have hN : Continuous fun t : ℝ => (seedTrialOpInvOf (p + t • w) 0).numerator α L κ :=
    ((continuous_const.fun_mul hR).fun_sub (continuous_const.fun_mul (continuous_const.fun_mul
      (hR.fun_mul hR)))).fun_sub (continuous_const.fun_mul (continuous_const.fun_mul hs))
  have hcont (q : Frame → ℝ) : ContinuousOn (fun t : ℝ => seedTrialOpDampVar α L κ
      (seedTrialOpInvOf (p + t • w) 0) (seedTrialOpArgOf (p + t • w) 0 q 0)) (Icc 0 1) := by
    have hq : Continuous fun t : ℝ => (seedTrialOpArgOf (p + t • w) 0 q 0).gq :=
      continuous_finsetSum (f := fun (i : Fin 3) (t : ℝ) => (p + t • w) (some (some i)) * q (some (some i)))
        Finset.univ fun i _ => (hcoord _).fun_mul continuous_const
    have h₀ (t : ℝ) : (seedTrialOpArgOf (p + t • w) 0 q 0).q₀ = 2 * q none := rfl
    have h₁ (t : ℝ) : (seedTrialOpArgOf (p + t • w) 0 q 0).q₁ = q (some none) := rfl
    have hV : Continuous fun t : ℝ => seedTrialOpVarN α L κ (seedTrialOpInvOf (p + t • w) 0)
        (seedTrialOpArgOf (p + t • w) 0 q 0) := by
      simp only [seedTrialOpVarN, h₀]
      exact (continuous_const.fun_sub (continuous_const.fun_mul (continuous_const.fun_mul (continuous_const.fun_mul
        (hR.fun_mul continuous_const))))).fun_sub (continuous_const.fun_mul (continuous_const.fun_mul
          (continuous_const.fun_mul hq)))
    have hi : ContinuousOn (fun t : ℝ => ((seedTrialOpInvOf (p + t • w) 0).slope α)⁻¹) (Icc 0 1) :=
      hslope.continuousOn.inv₀ hw
    simp only [seedTrialOpDampVar, h₁]
    exact continuousOn_const.fun_mul (continuousOn_const.fun_mul (((hV.fun_mul hslope).fun_sub
      (hN.fun_mul continuous_const)).continuousOn.fun_mul (hi.fun_mul hi)))
  have hint (q : Frame → ℝ) : IntervalIntegrable (fun t : ℝ => seedTrialOpDampVar α L κ
      (seedTrialOpInvOf (p + t • w) 0) (seedTrialOpArgOf (p + t • w) 0 q 0)) volume 0 1 :=
    (hcont q).intervalIntegrable_of_Icc zero_le_one
  have h₁ : ∑ k, seedTrialOpDamp₁ α L κ p w k * w k = ∫ t in (0 : ℝ)..1, seedTrialOpDampVar α L κ
      (seedTrialOpInvOf (p + t • w) 0) (seedTrialOpArgOf (p + t • w) 0 w 0) := by
    simp only [seedTrialOpDamp₁, ← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum fun k _ => (hint _).mul_const _]
    exact intervalIntegral.integral_congr fun t _ => seedTrialOpDampVar_sum α L κ (p + t • w) w
  rw [h₁, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hasDerivAt_quotient p w (hw t (by
    rwa [Set.uIcc_of_le zero_le_one] at ht))) (hint w)]
  simp only [one_smul, zero_smul, add_zero]

end Exact

section Bounds

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The variation of `k ℋ / (2 w)`: polynomial bounds, and the Lipschitz bound for two systems. -/
theorem exists_seedTrialOpDampVar_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {b b' : D → SeedTrialOpInv}
      {t t' : D → SeedTrialOpInvArg} {x : D},
    SeedTrialOpInvData m j k Λ η α α' L κ b b' x → SeedTrialOpInvArgData m k Λ η t t' x →
    SeedTrialOpPair m Λ η N (fun y => seedTrialOpDampVar α L (κ y) (b y) (t y))
      (fun y => seedTrialOpDampVar α' L (κ y) (b' y) (t' y)) x := by
  obtain ⟨B, hB⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨M, hM⟩ := exists_seedTrialOpInv_parts_pair (D := D) m j k
  apply Exists.intro
  intro _ Λ η α α' L κ b b' t t' x h u
  have s := h.scale
  have a := s.alpha_pair x
  have one := s.test_pair (c := 1) (by norm_num) x
  have half := s.test_pair (c := 1 / 2) (by norm_num [abs_of_pos]) x
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have hb := hB s h.height h.gap.chart h.gap'.chart
  obtain ⟨hn, -, hs, hw, -, -, -⟩ := hM h
  have vN := s.sub (s.sub (s.mul two u.q₀) (s.mul a (s.mul two (s.mul h.height_pair
    (s.mul h.R u.q₀))))) (s.mul a (s.mul hb (s.mul two u.gq)))
  exact s.mul half (s.mul (s.add one (s.mul two a)) (s.mul (s.sub (s.mul vN hs) (s.mul hn (s.mul a u.q₁)))
    (s.mul hw hw)))

private theorem abs_single_le (k n : Frame) : |(Pi.single k (1 : ℝ) : Frame → ℝ) n| ≤ 1 := by
  by_cases h : n = k
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficients of the damping term: polynomial bounds and the Lipschitz bound. -/
theorem exists_seedTrialOpDamp₁_pair (m j k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : E → ℝ}
    {p p' w w' : E → Frame → ℝ} {x : E},
    SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpJet m κ x (Λ ^ k) →
    (∀ n, SeedTrialOpPair m Λ η k (fun y => p y n) (fun y => p' y n) x) →
    (∀ n, SeedTrialOpPair m Λ η k (fun y => w y n) (fun y => w' y n) x) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpInvGap j Λ α L (κ x) (seedTrialOpInvOf (p x + t • w x) 0)) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpInvGap j Λ α' L (κ x) (seedTrialOpInvOf (p' x + t • w' x) 0)) →
    ∀ a : Frame, SeedTrialOpPair m Λ η N (fun y => seedTrialOpDamp₁ α L (κ y) (p y) (w y) a)
      (fun y => seedTrialOpDamp₁ α' L (κ y) (p' y) (w' y) a) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOpDampVar_pair (D := E × ℝ) m j (42 * (2 * k + 2) + 41)
  refine ⟨N, fun [SeedTrialOpWeight] {Λ η α α' L κ p p' w w' x} s hκ hp hw hg hg' a => ?_⟩
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans s.two_le
  have hconst {c : ℝ} (hc : |c| ≤ 1) (z : E × ℝ) :
      SeedTrialOpPair m Λ η (2 * k + 2) (fun _ : E × ℝ => c) (fun _ => c) z :=
    SeedTrialOpPair.const (hc.trans (one_le_pow₀ h1)) s.nonneg s.eta
  refine SeedTrialOpPair.average (F := fun z : E × ℝ => seedTrialOpDampVar α L (κ z.1)
    (seedTrialOpInvOf (p z.1 + z.2 • w z.1) 0)
    (seedTrialOpArgOf (p z.1 + z.2 • w z.1) 0 (Pi.single a 1) 0))
    (G := fun z : E × ℝ => seedTrialOpDampVar α' L (κ z.1)
    (seedTrialOpInvOf (p' z.1 + z.2 • w' z.1) 0)
    (seedTrialOpArgOf (p' z.1 + z.2 • w' z.1) 0 (Pi.single a 1) 0)) fun t ht => ?_
  have hT : SeedTrialOpPair m Λ η 0 (fun z : E × ℝ => z.2) (fun z => z.2) (x, t) :=
    SeedTrialOpPair.same (by
      rw [pow_zero]
      exact SeedTrialOpJet.snd (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) s.nonneg s.eta
  have hle : k ≤ 2 * k + 2 := by omega
  have data : SeedTrialOpLetterData m j (2 * k + 2) Λ η α α' L (fun z : E × ℝ => κ z.1)
      (fun z => p z.1 + z.2 • w z.1) (fun z => p' z.1 + z.2 • w' z.1) (fun _ => 0) (fun _ => 0) (x, t) :=
    ⟨s, (hκ.fst t).mono (pow_le_pow_right₀ h1 hle), fun n =>
      (s.add ((hp n).fst t) (s.mul hT ((hw n).fst t))).mono h1 s.eta (by omega),
      fun n l => hconst (by simp) _, hg t ht, hg' t ht⟩
  exact hN data.inv (data.arg (q := fun _ => Pi.single a 1) (q' := fun _ => Pi.single a 1)
    (K := fun _ => 0) (K' := fun _ => 0) (fun n => hconst (abs_single_le a n) _) fun n l => hconst (by simp) _)

/-- The coefficients of the damping term are smooth. -/
theorem contDiffAt_seedTrialOpDamp₁ {j : ℕ} {Λ α L : ℝ} {κ : E → ℝ} {p w : E → Frame → ℝ} {x : E}
    (hα : |α| ≤ 1) (hL : |L| ≤ 1) (hΛ : 0 ≤ Λ) (hκ : ContDiffAt ℝ ∞ κ x)
    (hp : ∀ n, ContDiffAt ℝ ∞ (fun y => p y n) x) (hw : ∀ n, ContDiffAt ℝ ∞ (fun y => w y n) x)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpInvGap j Λ α L (κ x) (seedTrialOpInvOf (p x + t • w x) 0))
    (k : Frame) : ContDiffAt ℝ ∞ (fun y => seedTrialOpDamp₁ α L (κ y) (p y) (w y) k) x := by
  refine contDiffAt_infty.2 fun m => ?_
  obtain ⟨N, hN⟩ := exists_seedTrialOpDamp₁_pair (E := E) m j 1
  obtain ⟨A, h₁, h₂, h₂', h₃, h₄⟩ := ((exists_seedTrialOpJet hκ m).and
    ((Filter.eventually_all.2 fun n => exists_seedTrialOpJet (hp n) m).and
      ((Filter.eventually_all.2 fun n => exists_seedTrialOpJet (hw n) m).and
        ((Filter.eventually_ge_atTop (seedTrialOpThreshold m)).and (Filter.eventually_ge_atTop Λ))))).exists
  have h0 : 0 ≤ A := hΛ.trans h₄
  have s : SeedTrialOpOuterScale m A 1 α α L := ⟨h₃, zero_le_one, hα, hα, by simp, hL⟩
  have e {f : E → ℝ} (hf : SeedTrialOpJet m f x A) : SeedTrialOpPair m A 1 1 f f x :=
    .same (by rwa [pow_one]) h0 zero_le_one
  exact (hN (p := p) (p' := p) (w := w) (w' := w) s (by rwa [pow_one]) (fun n => e (h₂ n)) (fun n => e (h₂' n))
    (fun t ht => (hgap t ht).mono hΛ h₄) (fun t ht => (hgap t ht).mono hΛ h₄) k).left.smooth

end Bounds

/-- Proof of Lemma 6.2, the terms with `δ` on the outer interval: the coefficients of the damping
term for two trial fields and two values of the parameter `α`, in the coordinates near a point, with
the same assumptions as for the coefficients of the operator. -/
theorem exists_seedTrialOpFarDamp_pair (m a : ℕ) : ∃ N M : ℕ, ∀ [SeedTrialOpWeight] q A V V' α α' η z,
    SeedTrialOpFarTwo m a M q A V V' α α' η z →
    (∀ k, SeedTrialOpPair m q.ε⁻¹ η N
      (fun w => seedTrialOpFarDamp₁ q α A V k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (fun w => seedTrialOpFarDamp₁ q α' A V' k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
        (seedTrialOpZoomPoint z)) ∧
    ∀ k, ContDiffAt ℝ ∞ (fun z => seedTrialOpFarDamp₁ q α A V k (seedTrialOpProj z)) z := by
  obtain ⟨c, M, hM⟩ := exists_seedTrialOpFar_letters m a
  obtain ⟨N, hN⟩ := exists_seedTrialOpDamp₁_pair (E := Outer) m a c
  refine ⟨N, M, fun [SeedTrialOpWeight] q A V V' α α' η z h => ?_⟩
  obtain ⟨hsc, b₀, hp, hw, -, hgap, hgap'⟩ := hM q A V V' α α' η z h
  have hs := h.place.spot
  have hpt : seedTrialOpProj (seedTrialOpZoom q.S z.2.2 (seedTrialOpZoomPoint z)) = z := by
    rw [seedTrialOpZoom_point, seedTrialOpProj_eq hs.norm]
  have hsm (u : Smooth) : ContDiffAt ℝ ∞ (fun z => (u : Outer → ℝ) (seedTrialOpProj z)) z :=
    (joinedSmoothAlgebra_contDiff u).contDiffAt.comp z
      (contDiffAt_seedTrialOpProj (mem_seedTrialOpPunctured hs.norm))
  have hκs : ContDiffAt ℝ ∞ (fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1) z :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)
  have hpz : seedTrialOpProj z = z := seedTrialOpProj_eq hs.norm
  refine ⟨fun k => hN (κ := fun w : Outer => 1 + q.ε * (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)).1)
      (p := fun w => seedTrialOpFirstAt q A (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (p' := fun w => seedTrialOpFirstAt q A (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (w := fun w => seedTrialOpTrialAt q V (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (w' := fun w => seedTrialOpTrialAt q V' (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      hsc b₀ hp hw (fun t ht => ?_) (fun t ht => ?_) k, fun k => ?_⟩
  · rw [hpt]
    exact hgap 0 t ht
  · rw [hpt]
    exact hgap' 0 t ht
  · refine contDiffAt_seedTrialOpDamp₁ (κ := fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1)
      (p := fun z => seedTrialOpFirstAt q A (seedTrialOpProj z))
      (w := fun z => seedTrialOpTrialAt q V (seedTrialOpProj z)) (j := a) hsc.alpha hsc.scale hs.inv_nonneg
        hκs (fun n => hsm _) (fun n => hsm _) (fun t ht => ?_) k
    rw [hpz]
    exact hgap 0 t ht

end NLW
