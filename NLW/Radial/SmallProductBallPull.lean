module

public import NLW.Radial.SmallProductBallFields
public import NLW.Acoustic.BaseFamilySeedEstLocal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jets in two charts of the ball

Proposition 5.8, step 1 of the proof (local frames). The derivatives at a point of a composition
with a map from a smooth family with compact parameter set are bounded by the derivatives at the
image point, uniformly in the parameter. Two hyperbolic charts whose centers have bounded distance
differ by such a map, a boost of bounded size followed by a rotation. Hence the derivatives of a
field in the chart at `c` at a point are bounded by its derivatives in the chart centered at that
point, uniformly in `c`.
-/

public section

open Finset Metric Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

section Single

variable {T : Type*} [Fintype T] {t : T → ℝ × ℝ} {Φ : Space → Space} (hΦ : ContDiff ℝ ∞ Φ)

theorem smallJet_one_le (z : Cell) (n : ℕ) :
    smallJet (smallPoint z) (smallBallField t) n 1 ≤ 1 := by
  have h : smallPoint z 1 = 1 := abs_one
  cases n with
  | zero => exact h.le
  | succ n =>
    rw [smallJet, h]
    simp [smallJet_zero]

/-- The coefficients of the fields of a composition. -/
private noncomputable def pullMatrix (T : Type*) (Φ : Space → Space) (hΦ : ContDiff ℝ ∞ Φ) :
    T ⊕ Fin 3 → T ⊕ Fin 3 → Ball := by
  classical
  exact Sum.elim (fun i => Pi.single (Sum.inl i) 1) fun l =>
    Sum.elim (fun _ => 0) fun k => smallSpaceFunction _ (contDiff_smallJacobian hΦ l k)

private theorem field_pull (i : T ⊕ Fin 3) (f : Ball) :
    smallBallField t i (smallPull Φ hΦ f) =
      ∑ l, pullMatrix T Φ hΦ i l * smallPull Φ hΦ (smallBallField t l f) := by
  classical
  rcases i with i | l
  · have h : pullMatrix T Φ hΦ (Sum.inl i) = Pi.single (Sum.inl i) 1 := by
      simp [pullMatrix]
    rw [h, Fintype.sum_eq_single (Sum.inl i) fun j hj => by rw [Pi.single_eq_of_ne hj, zero_mul],
      Pi.single_eq_same, one_mul]
    exact smallTorusField_pull hΦ (t i) f
  · have h : pullMatrix T Φ hΦ (Sum.inr l) = Sum.elim (fun _ => 0)
        fun k => smallSpaceFunction _ (contDiff_smallJacobian hΦ l k) := by
      simp [pullMatrix]
    rw [h, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, zero_mul, sum_const_zero, zero_add, Sum.elim_inr]
    exact smallSpaceField_pull hΦ l f

/-- The constant for the values of the frame. -/
private noncomputable def framePullConstant (c : ℕ) (Λ : ℝ) (n : ℕ) : ℝ :=
  3 * ((1 + 2 * c) ^ n * (Λ * smallPullConstant c Λ n))

variable {Λ : ℝ} {n : ℕ} {θ : ℝ × ℝ} {w : Space}

private theorem jet_pull_le (hΛ : 1 ≤ Λ) (hJ : ∀ l k, smallJet (smallPoint (θ, w)) (smallBallField t) n
      (smallSpaceFunction _ (contDiff_smallJacobian hΦ l k)) ≤ Λ) (f : Ball) :
    smallJet (smallPoint (θ, w)) (smallBallField t) n (smallPull Φ hΦ f) ≤
      smallPullConstant (Fintype.card (T ⊕ Fin 3)) Λ n *
        smallJet (smallPoint (θ, Φ w)) (smallBallField t) n f := by
  classical
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  refine smallJet_pull_le (T := smallPull Φ hΦ) (μ := pullMatrix T Φ hΦ) (smallPoint_mul_le _)
    (fun f => le_rfl) (field_pull hΦ) hΛ₀ n (fun i l => ?_) f
  rcases i with i | i
  · have h : pullMatrix T Φ hΦ (Sum.inl i) = Pi.single (Sum.inl i) 1 := by
      simp [pullMatrix]
    rw [h]
    by_cases hl : l = Sum.inl i
    · rw [hl, Pi.single_eq_same]
      exact (smallJet_one_le _ n).trans hΛ
    · rw [Pi.single_eq_of_ne hl, smallJet_zero]
      exact hΛ₀
  · have h : pullMatrix T Φ hΦ (Sum.inr i) = Sum.elim (fun _ => 0)
        fun k => smallSpaceFunction _ (contDiff_smallJacobian hΦ i k) := by
      simp [pullMatrix]
    rw [h]
    rcases l with l | l
    · exact (smallJet_zero _ _ n).trans_le hΛ₀
    · exact hJ i l

private theorem frameJet_eq (p : Seminorm ℝ Ball) (Ω : ℝ × ℝ) (n : ℕ) (f : Ball) :
    smallFrameJet p (smallBallField t) (smallBallFrame Ω) n f =
      smallJet p (smallBallField t) n f + (smallJet p (smallBallField t) n (smallTorusField Ω f) +
        ∑ l, smallJet p (smallBallField t) n (smallSpaceField (smallAxis l) f)) := by
  rw [smallFrameJet, Fintype.sum_option, Fintype.sum_option]
  rfl

private theorem frameJet_pull_le (hΛ : 1 ≤ Λ) (hJ : ∀ l k,
    smallJet (smallPoint (θ, w)) (smallBallField t) n
      (smallSpaceFunction _ (contDiff_smallJacobian hΦ l k)) ≤ Λ) (Ω : ℝ × ℝ) (f : Ball) :
    smallFrameJet (smallPoint (θ, w)) (smallBallField t) (smallBallFrame Ω) n (smallPull Φ hΦ f) ≤
      framePullConstant (Fintype.card (T ⊕ Fin 3)) Λ n *
        smallFrameJet (smallPoint (θ, Φ w)) (smallBallField t) (smallBallFrame Ω) n f := by
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  set c := Fintype.card (T ⊕ Fin 3) with hc
  set K := smallPullConstant c Λ n with hKdef
  have hK : 0 ≤ K := zero_le_one.trans (one_le_smallPullConstant _ hΛ₀ n)
  have hB : (1 : ℝ) ≤ (1 + 2 * c) ^ n := one_le_pow₀ (by
    have : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    linarith)
  have hKC : K ≤ framePullConstant c Λ n := by
    have h₁ : K ≤ Λ * K := le_mul_of_one_le_left hK hΛ
    have h₂ : Λ * K ≤ (1 + 2 * c) ^ n * (Λ * K) := le_mul_of_one_le_left (by positivity) hB
    unfold framePullConstant
    rw [← hKdef]
    have h₃ : 0 ≤ (1 + 2 * (c : ℝ)) ^ n * (Λ * K) := by positivity
    linarith
  let J (f : Ball) : ℝ := smallJet (smallPoint (θ, w)) (smallBallField t) n f
  let J' (f : Ball) : ℝ := smallJet (smallPoint (θ, Φ w)) (smallBallField t) n f
  have hJ' (f : Ball) : 0 ≤ J' f := smallJet_nonneg _ _ _ _
  have h₀ (f : Ball) : J (smallPull Φ hΦ f) ≤ K * J' f := jet_pull_le hΦ hΛ hJ f
  have h₁ (f : Ball) : J (smallPull Φ hΦ f) ≤ framePullConstant c Λ n * J' f :=
    (h₀ f).trans (mul_le_mul_of_nonneg_right hKC (hJ' f))
  have h₂ (l : Fin 3) : J (smallSpaceField (smallAxis l) (smallPull Φ hΦ f)) ≤
      (1 + 2 * c) ^ n * (Λ * K) * ∑ k, J' (smallSpaceField (smallAxis k) f) := by
    rw [smallSpaceField_pull, mul_sum]
    refine (smallJet_sum_le _ _ _ n _).trans (sum_le_sum fun k _ => ?_)
    refine (smallJet_mul_le_of_bound (smallPoint_mul_le _) (hJ l k) _).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₀ _) hΛ₀) (by positivity)
  rw [frameJet_eq, frameJet_eq, mul_add, mul_add]
  refine add_le_add (h₁ f) (add_le_add ?_ ?_)
  · rw [smallTorusField_pull]
    exact h₁ _
  · refine (sum_le_sum fun l _ => h₂ l).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold framePullConstant
    push_cast
    ring

end Single

section Family

variable {T : Type*} [Fintype T] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem contDiff_mapSlice {Φ : Space × Q → Space} (hΦ : ContDiff ℝ ∞ Φ) (q : Q) :
    ContDiff ℝ ∞ fun w => Φ (w, q) := hΦ.comp (contDiff_id.prodMk contDiff_const)

/-- The entries of the Jacobian for the parameters in a compact set. -/
private theorem exists_jacobian_le (T : Type*) [Fintype T] (n : ℕ) {K : Set (Space × Q)}
    (hK : IsCompact K) {Φ : Space × Q → Space} (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (t : T → ℝ × ℝ) (θ : ℝ × ℝ) (w : Space) (q : Q), (w, q) ∈ K →
      ∀ l k, smallJet (smallPoint (θ, w)) (smallBallField t) n
        (smallSpaceFunction _ (contDiff_smallJacobian (contDiff_mapSlice hΦ q) l k)) ≤ Λ := by
  have hF (l k : Fin 3) : ContDiff ℝ ∞ fun x : Space × Q =>
      ⟪smallAxis k, fderiv ℝ Φ x (smallAxis l, 0)⟫ :=
    contDiff_const.inner ℝ ((hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  choose Λ hΛ₀ hΛ using fun l k => exists_smallJet_slice_le (T := T) n hK (hF l k)
  have hle (l k : Fin 3) : Λ l k ≤ 1 + ∑ l, ∑ k, Λ l k := by
    have h₁ : Λ l k ≤ ∑ k, Λ l k := single_le_sum (fun k _ => hΛ₀ l k) (Finset.mem_univ k)
    have h₂ : ∑ k, Λ l k ≤ ∑ l, ∑ k, Λ l k :=
      single_le_sum (f := fun l => ∑ k, Λ l k) (fun l _ => sum_nonneg fun k _ => hΛ₀ l k)
        (Finset.mem_univ l)
    linarith
  refine ⟨1 + ∑ l, ∑ k, Λ l k,
    le_add_of_nonneg_right (sum_nonneg fun l _ => sum_nonneg fun k _ => hΛ₀ l k),
    fun t θ w q hq l k => ?_⟩
  refine le_trans (le_of_eq ?_) ((hΛ l k t θ w q hq).trans (hle l k))
  refine congrArg _ (Subtype.ext <| funext fun z => ?_)
  have h := ((hΦ.differentiable (by simp)) (z.2, q)).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.2 q)
  exact congrArg (fun L : Space →L[ℝ] Space => ⟪smallAxis k, L (smallAxis l)⟫) h.fderiv

/-- The derivatives of a composition with a map from a smooth family are bounded
uniformly for the parameters in a compact set. -/
theorem exists_jet_pull_le (n : ℕ) {K : Set (Space × Q)} (hK : IsCompact K)
    {Φ : Space × Q → Space} (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ) (θ : ℝ × ℝ) (w : Space) (q : Q), (w, q) ∈ K → ∀ f : Ball,
      smallJet (smallPoint (θ, w)) (smallBallField t) n
        (smallPull (fun w => Φ (w, q)) (contDiff_mapSlice hΦ q) f) ≤
      C * smallJet (smallPoint (θ, Φ (w, q))) (smallBallField t) n f := by
  obtain ⟨Λ, hΛ, h⟩ := exists_jacobian_le T n hK hΦ
  exact ⟨_, zero_le_one.trans (one_le_smallPullConstant _ (zero_le_one.trans hΛ) n),
    fun t θ w q hq f => jet_pull_le (contDiff_mapSlice hΦ q) hΛ (h t θ w q hq) f⟩

/-- The derivatives of the values of the frame of a composition with a map from a
smooth family are bounded uniformly for the parameters in a compact set. -/
theorem exists_frameJet_pull_le (n : ℕ) {K : Set (Space × Q)} (hK : IsCompact K)
    {Φ : Space × Q → Space} (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ) (Ω θ : ℝ × ℝ) (w : Space) (q : Q), (w, q) ∈ K → ∀ f : Ball,
      smallFrameJet (smallPoint (θ, w)) (smallBallField t) (smallBallFrame Ω) n
        (smallPull (fun w => Φ (w, q)) (contDiff_mapSlice hΦ q) f) ≤
      C * smallFrameJet (smallPoint (θ, Φ (w, q))) (smallBallField t) (smallBallFrame Ω) n f := by
  obtain ⟨Λ, hΛ, h⟩ := exists_jacobian_le T n hK hΦ
  have hpos : 0 ≤ framePullConstant (Fintype.card (T ⊕ Fin 3)) Λ n := by
    have h := one_le_smallPullConstant (Fintype.card (T ⊕ Fin 3)) (zero_le_one.trans hΛ) n
    unfold framePullConstant
    have : 0 ≤ Λ := zero_le_one.trans hΛ
    positivity
  exact ⟨_, hpos, fun t Ω θ w q hq f =>
    frameJet_pull_le (contDiff_mapSlice hΦ q) hΛ (h t θ w q hq) Ω f⟩

end Family

section Chart

/-- The field in the hyperbolic chart with center `c`. -/
@[expose] noncomputable def smallChart (c : Space) : Ball →ₗ[ℝ] Ball :=
  smallPull (fun w => joinedHyperboloidBoost w (-c)) (contDiff_joinedHyperboloidBoost_fixed (-c))

theorem smallChart_apply (c : Space) (f : Ball) (z : Cell) :
    (smallChart c f : Cell → ℝ) z = (f : Cell → ℝ) (z.1, joinedHyperboloidBoost z.2 (-c)) := rfl

theorem smallChart_mul (c : Space) (f g : Ball) :
    smallChart c (f * g) = smallChart c f * smallChart c g := rfl

theorem contDiff_joinedHyperboloidBoost_pair :
    ContDiff ℝ ∞ (fun q : Space × Space => joinedHyperboloidBoost q.1 q.2) := by
  have ht : ContDiff ℝ ∞ joinedHyperboloidTime :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ => ne_of_gt (by positivity)
  unfold joinedHyperboloidBoost
  refine contDiff_fst.add ((((contDiff_fst.inner ℝ contDiff_snd).div
    (contDiff_const.add (ht.comp contDiff_snd)) fun q => ?_).sub
      (ht.comp contDiff_fst)).smul contDiff_snd)
  have h : 0 < joinedHyperboloidTime q.2 := Real.sqrt_pos.2 (by positivity)
  exact (add_pos one_pos h).ne'

private theorem boost_self (x : Space) : joinedHyperboloidBoost x x = 0 := by
  have h := hyperbolicChartDist_self x
  unfold hyperbolicChartDist at h
  exact norm_eq_zero.mp (Real.arsinh_eq_zero_iff.mp h)

/-- Proposition 5.8, step 1 of the proof (local frames): the derivatives of a field in the chart
with center `c` at a point at bounded distance from the center are bounded by its derivatives in the
chart centered at this point. The constant does not depend on `c`. -/
theorem exists_frameJet_chart_le {T : Type*} [Fintype T] (n : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ) (Ω θ : ℝ × ℝ) (c w : Space), ‖w‖ ≤ b → ∀ f : Ball,
      smallFrameJet (smallPoint (θ, w)) (smallBallField t) (smallBallFrame Ω) n (smallChart c f) ≤
      C * smallFrameJet (smallPoint (θ, 0)) (smallBallField t) (smallBallFrame Ω) n
        (smallChart (joinedHyperboloidBoost w (-c)) f) := by
  let _ : ProperSpace (Space →L[ℝ] Space) := FiniteDimensional.proper ℝ _
  let Φ : Space × (Space × (Space →L[ℝ] Space)) → Space :=
    fun x => x.2.2 (joinedHyperboloidBoost x.1 x.2.1)
  have hΦ : ContDiff ℝ ∞ Φ := (contDiff_snd.comp contDiff_snd).clm_apply
    (contDiff_joinedHyperboloidBoost_pair.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  let K : Set (Space × (Space × (Space →L[ℝ] Space))) :=
    closedBall 0 b ×ˢ (closedBall 0 b ×ˢ closedBall 0 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC₀, hC⟩ := exists_frameJet_pull_le (T := T) n hK hΦ
  refine ⟨C, hC₀, fun t Ω θ c w hw f => ?_⟩
  obtain ⟨R, hR⟩ := exists_rotation_boost_comp c w
  let q : Space × (Space →L[ℝ] Space) := (w, R.toContinuousLinearMap)
  have hq : (w, q) ∈ K := ⟨mem_closedBall_zero_iff.2 hw, mem_closedBall_zero_iff.2 hw,
    mem_closedBall_zero_iff.2 R.norm_toContinuousLinearMap_le⟩
  have h₀ : Φ (w, q) = 0 := by
    change R (joinedHyperboloidBoost w w) = 0
    rw [boost_self, map_zero]
  have he : smallChart c f = smallPull (fun w => Φ (w, q)) (contDiff_mapSlice hΦ q)
      (smallChart (joinedHyperboloidBoost w (-c)) f) := Subtype.ext <| funext fun z => by
    rw [smallChart_apply, smallPull_apply, smallChart_apply]
    refine congrArg (fun y => (f : Cell → ℝ) (z.1, y)) ?_
    change _ = joinedHyperboloidBoost (R (joinedHyperboloidBoost z.2 w)) _
    rw [← hR, joinedHyperboloidBoost_neg_inverse]
  have h := hC t Ω θ w q hq (smallChart (joinedHyperboloidBoost w (-c)) f)
  rwa [h₀, ← he] at h

private theorem boost_neg_right (x c : Space) :
    joinedHyperboloidBoost (joinedHyperboloidBoost x (-c)) c = x := by
  simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse x (-c)

/-- The derivatives of a field in the chart centered at a point are bounded by its
derivatives at this point in a chart whose center has bounded distance. -/
theorem exists_jet_center_le {T : Type*} [Fintype T] (n : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ) (θ : ℝ × ℝ) (c w : Space), ‖w‖ ≤ b → ∀ f : Ball,
      smallJet (smallPoint (θ, 0)) (smallBallField t) n
        (smallChart (joinedHyperboloidBoost w (-c)) f) ≤
      C * smallJet (smallPoint (θ, w)) (smallBallField t) n (smallChart c f) := by
  let _ : ProperSpace (Space →L[ℝ] Space) := FiniteDimensional.proper ℝ _
  let Φ : Space × (Space × (Space →L[ℝ] Space)) → Space :=
    fun x => joinedHyperboloidBoost (x.2.2 x.1) (-x.2.1)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_joinedHyperboloidBoost_pair.comp
    (((contDiff_snd.comp contDiff_snd).clm_apply contDiff_fst).prodMk
      (contDiff_fst.comp contDiff_snd).neg)
  let K : Set (Space × (Space × (Space →L[ℝ] Space))) :=
    {0} ×ˢ (closedBall 0 b ×ˢ closedBall 0 1)
  have hK : IsCompact K := isCompact_singleton.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC₀, hC⟩ := exists_jet_pull_le (T := T) n hK hΦ
  refine ⟨C, hC₀, fun t θ c w hw f => ?_⟩
  obtain ⟨R, hR⟩ := exists_rotation_boost_comp c w
  let R' : Space ≃ₗᵢ[ℝ] Space := R.toLinearIsometryEquiv rfl
  let q : Space × (Space →L[ℝ] Space) := (w, R'.symm.toLinearIsometry.toContinuousLinearMap)
  have hq : ((0 : Space), q) ∈ K := ⟨rfl, mem_closedBall_zero_iff.2 hw,
    mem_closedBall_zero_iff.2 R'.symm.toLinearIsometry.norm_toContinuousLinearMap_le⟩
  have h₀ : Φ (0, q) = w := by
    change joinedHyperboloidBoost (R'.symm 0) (-w) = w
    rw [map_zero, seedLocal_boost_pole]
  have he : smallChart (joinedHyperboloidBoost w (-c)) f =
      smallPull (fun w => Φ (w, q)) (contDiff_mapSlice hΦ q) (smallChart c f) :=
    Subtype.ext <| funext fun z => by
      rw [smallChart_apply, smallPull_apply, smallChart_apply]
      refine congrArg (fun y => (f : Cell → ℝ) (z.1, y)) ?_
      change _ = joinedHyperboloidBoost (joinedHyperboloidBoost (R'.symm z.2) (-w)) (-c)
      have h := hR (joinedHyperboloidBoost (R'.symm z.2) (-w))
      rw [boost_neg_right] at h
      have h' : R (R'.symm z.2) = z.2 := R'.apply_symm_apply z.2
      rw [h'] at h
      conv_lhs => rw [← h, joinedHyperboloidBoost_neg_inverse]
  have h := hC t θ 0 q hq (smallChart c f)
  rwa [h₀, ← he] at h

end Chart

end NLW
