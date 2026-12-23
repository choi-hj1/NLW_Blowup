module

public import NLW.Radial.SmallProductBallCoefficient
public import NLW.Cauchy.CompactIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Derivatives of integrals of smooth families on the ball

Appendix B.1 (averages of a family of functions). A smooth function of a point of the ball times the
torus and of a parameter defines a family of smooth functions. The derivatives of a function of the
family at a point are jointly continuous in the point and the parameter. The derivatives of the
average of the family over a compact probability space are at most the averages of the derivatives.
-/

public section

open Finset MeasureTheory
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

section Slice

variable {T : Type*} [Fintype T] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A function of a smooth family. -/
@[expose] noncomputable def smallSlice (F : Cell × Q → ℝ) (hF : ContDiff ℝ ∞ F) (q : Q) : Ball :=
  ⟨fun z => F (z, q), mem_joinedSmoothAlgebra (hF.comp (contDiff_id.prodMk contDiff_const))⟩

theorem contDiff_smallSlice_deriv {F : Cell × Q → ℝ} (hF : ContDiff ℝ ∞ F) (v : Cell) :
    ContDiff ℝ ∞ fun x : Cell × Q => fderiv ℝ F x (v, 0) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem hasFDerivAt_slice {F : Cell × Q → ℝ} (hF : ContDiff ℝ ∞ F) (z : Cell) (q : Q) :
    HasFDerivAt (fun z => F (z, q)) (fderiv ℝ F (z, q) ∘L ContinuousLinearMap.inl ℝ Cell Q) z :=
  ((hF.differentiable (by simp)) (z, q)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z q)

theorem constant_smallSlice {F : Cell × Q → ℝ} (hF : ContDiff ℝ ∞ F) (v : Cell) (q : Q) :
    joinedAffineDerivation v 0 (smallSlice F hF q) =
      smallSlice (fun x => fderiv ℝ F x (v, 0)) (contDiff_smallSlice_deriv hF v) q :=
  Subtype.ext <| funext fun z => by
    rw [joinedAffineDerivation_apply, zero_apply, add_zero]
    exact congrArg (fun L : Cell →L[ℝ] ℝ => L v) (hasFDerivAt_slice hF z q).fderiv

omit [Fintype T] in
private theorem field_constant (t : T → ℝ × ℝ) (i : T ⊕ Fin 3) :
    ∃ v : Cell, smallBallField t i = joinedAffineDerivation v 0 := by
  rcases i with i | l
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem frame_constant (Ω : ℝ × ℝ) (l : Option (Fin 3)) :
    ∃ v : Cell, ∀ u, smallBallFrame Ω (some l) u = joinedAffineDerivation v 0 u := by
  rcases l with - | l
  · exact ⟨_, fun _ => rfl⟩
  · exact ⟨_, fun _ => rfl⟩

/-- The derivatives of the functions of a smooth family are jointly continuous. -/
theorem continuous_smallJet_slice (t : T → ℝ × ℝ) (n : ℕ) {F : Cell × Q → ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous fun x : Cell × Q =>
      smallJet (smallPoint x.1) (smallBallField t) n (smallSlice F hF x.2) := by
  induction n generalizing F with
  | zero => exact hF.continuous.abs
  | succ n ih =>
    refine hF.continuous.abs.add (continuous_finsetSum _ fun i _ => ?_)
    obtain ⟨v, hv⟩ := field_constant t i
    simp only [hv, constant_smallSlice]
    exact ih _

theorem continuous_smallFrameJet_slice (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) {F : Cell × Q → ℝ}
    (hF : ContDiff ℝ ∞ F) : Continuous fun x : Cell × Q => smallFrameJet (smallPoint x.1)
      (smallBallField t) (smallBallFrame Ω) n (smallSlice F hF x.2) := by
  refine continuous_finsetSum _ fun l _ => ?_
  rcases l with - | l
  · exact continuous_smallJet_slice t n hF
  · obtain ⟨v, hv⟩ := frame_constant Ω l
    simp only [hv, constant_smallSlice]
    exact continuous_smallJet_slice t n _

/-- The derivatives of a translate in the torus variables. -/
theorem smallJet_shift (t : T → ℝ × ℝ) (n : ℕ) {f g : Ball} (u : ℝ × ℝ)
    (h : ∀ z, (g : Cell → ℝ) z = (f : Cell → ℝ) (z + (u, 0))) (z : Cell) :
    smallJet (smallPoint z) (smallBallField t) n g =
      smallJet (smallPoint (z + (u, 0))) (smallBallField t) n f := by
  induction n generalizing f g with
  | zero => exact congrArg abs (h z)
  | succ n ih =>
    have h₁ : smallPoint z g = smallPoint (z + (u, 0)) f := congrArg abs (h z)
    rw [smallJet, smallJet, h₁]
    refine congrArg (smallPoint (z + (u, 0)) f + ·) (sum_congr rfl fun i _ => ih fun y => ?_)
    obtain ⟨v, hv⟩ := field_constant t i
    rw [hv]
    change fderiv ℝ (g : Cell → ℝ) y (v + 0) = fderiv ℝ (f : Cell → ℝ) (y + (u, 0)) (v + 0)
    rw [← fderiv_comp_add_right, show (g : Cell → ℝ) = fun z => (f : Cell → ℝ) (z + (u, 0)) from
      funext h]

theorem smallFrameJet_shift (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) {f g : Ball} (u : ℝ × ℝ)
    (h : ∀ z, (g : Cell → ℝ) z = (f : Cell → ℝ) (z + (u, 0))) (z : Cell) :
    smallFrameJet (smallPoint z) (smallBallField t) (smallBallFrame Ω) n g =
      smallFrameJet (smallPoint (z + (u, 0))) (smallBallField t) (smallBallFrame Ω) n f := by
  refine sum_congr rfl fun l _ => ?_
  rcases l with - | l
  · exact smallJet_shift t n u h z
  · obtain ⟨v, hv⟩ := frame_constant Ω l
    rw [hv, hv]
    refine smallJet_shift t n u (fun y => ?_) z
    change fderiv ℝ (g : Cell → ℝ) y (v + 0) = fderiv ℝ (f : Cell → ℝ) (y + (u, 0)) (v + 0)
    rw [← fderiv_comp_add_right, show (g : Cell → ℝ) = fun z => (f : Cell → ℝ) (z + (u, 0)) from
      funext h]

end Slice

section Integral

variable {T : Type*} [Fintype T] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {κ : Measure K} [IsProbabilityMeasure κ] {a : K → Q}

private theorem integrable_of_continuous {φ : K → ℝ} (hφ : Continuous φ) : Integrable φ κ :=
  hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A constant derivative of the average of a family. -/
theorem constant_smallSlice_integral (ha : Continuous a) {F : Cell × Q → ℝ} (hF : ContDiff ℝ ∞ F)
    {u : Ball} (hu : ∀ z, (u : Cell → ℝ) z = ∫ k, F (z, a k) ∂κ) (v z : Cell) :
    (joinedAffineDerivation v 0 u : Cell → ℝ) z = ∫ k, fderiv ℝ F (z, a k) (v, 0) ∂κ := by
  have hc : Continuous fun p : Cell × K => ((p.1, a p.2) : Cell × Q) :=
    continuous_fst.prodMk (ha.comp continuous_snd)
  have hd : Continuous fun p : Cell × K =>
      fderiv ℝ F (p.1, a p.2) ∘L ContinuousLinearMap.inl ℝ Cell Q :=
    ((hF.continuous_fderiv (by simp)).comp hc).clm_comp continuous_const
  have h := hasFDerivAt_compact_integral (μ := κ) (F := fun (z : Cell) k => F (z, a k))
    (F' := fun z k => fderiv ℝ F (z, a k) ∘L ContinuousLinearMap.inl ℝ Cell Q)
    (hF.continuous.comp hc) hd (fun z k => hasFDerivAt_slice hF z (a k)) z
  have hi : Integrable (fun k => fderiv ℝ F (z, a k) ∘L ContinuousLinearMap.inl ℝ Cell Q) κ :=
    (hd.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [joinedAffineDerivation_apply, zero_apply, add_zero, show (u : Cell → ℝ) =
    fun z => ∫ k, F (z, a k) ∂κ from funext hu, h.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

/-- The derivatives of the average of a family are at most the averages of the
derivatives. -/
theorem smallJet_integral_le (t : T → ℝ × ℝ) (n : ℕ) (ha : Continuous a) {F : Cell × Q → ℝ}
    (hF : ContDiff ℝ ∞ F) {u : Ball} (hu : ∀ z, (u : Cell → ℝ) z = ∫ k, F (z, a k) ∂κ) (z : Cell) :
    smallJet (smallPoint z) (smallBallField t) n u ≤
      ∫ k, smallJet (smallPoint z) (smallBallField t) n (smallSlice F hF (a k)) ∂κ := by
  induction n generalizing F u with
  | zero =>
    change |(u : Cell → ℝ) z| ≤ ∫ k, |F (z, a k)| ∂κ
    rw [hu]
    exact abs_integral_le_integral_abs
  | succ n ih =>
    have hc : Continuous fun k => ((z, a k) : Cell × Q) := continuous_const.prodMk ha
    have h₁ : Integrable (fun k => |F (z, a k)|) κ :=
      integrable_of_continuous (hF.continuous.comp hc).abs
    have h₂ (i : T ⊕ Fin 3) : ∃ (G : Cell × Q → ℝ) (hG : ContDiff ℝ ∞ G),
        (∀ q, smallBallField t i (smallSlice F hF q) = smallSlice G hG q) ∧
          ∀ z, (smallBallField t i u : Cell → ℝ) z = ∫ k, G (z, a k) ∂κ := by
      obtain ⟨v, hv⟩ := field_constant t i
      rw [hv]
      exact ⟨_, contDiff_smallSlice_deriv hF v, constant_smallSlice hF v,
        constant_smallSlice_integral ha hF hu v⟩
    have h₃ (i : T ⊕ Fin 3) : Integrable (fun k => smallJet (smallPoint z) (smallBallField t) n
        (smallBallField t i (smallSlice F hF (a k)))) κ := by
      obtain ⟨G, hG, h, -⟩ := h₂ i
      simp only [h]
      exact integrable_of_continuous ((continuous_smallJet_slice t n hG).comp hc)
    change |(u : Cell → ℝ) z| + ∑ i, smallJet (smallPoint z) (smallBallField t) n
      (smallBallField t i u) ≤ ∫ k, (|F (z, a k)| + ∑ i, smallJet (smallPoint z) (smallBallField t) n
        (smallBallField t i (smallSlice F hF (a k)))) ∂κ
    rw [integral_add h₁ (integrable_finsetSum _ fun i _ => h₃ i),
      integral_finsetSum _ fun i _ => h₃ i]
    refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
    · rw [hu]
      exact abs_integral_le_integral_abs
    · obtain ⟨G, hG, h, h'⟩ := h₂ i
      simp only [h]
      exact ih hG h'

theorem smallFrameJet_integral_le (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) (ha : Continuous a)
    {F : Cell × Q → ℝ} (hF : ContDiff ℝ ∞ F) {u : Ball}
    (hu : ∀ z, (u : Cell → ℝ) z = ∫ k, F (z, a k) ∂κ) (z : Cell) :
    smallFrameJet (smallPoint z) (smallBallField t) (smallBallFrame Ω) n u ≤
      ∫ k, smallFrameJet (smallPoint z) (smallBallField t) (smallBallFrame Ω) n
        (smallSlice F hF (a k)) ∂κ := by
  have hc : Continuous fun k => ((z, a k) : Cell × Q) := continuous_const.prodMk ha
  have h₂ (l : Option (Option (Fin 3))) : ∃ (G : Cell × Q → ℝ) (hG : ContDiff ℝ ∞ G),
      (∀ q, smallBallFrame Ω l (smallSlice F hF q) = smallSlice G hG q) ∧
        ∀ z, (smallBallFrame Ω l u : Cell → ℝ) z = ∫ k, G (z, a k) ∂κ := by
    rcases l with - | l
    · exact ⟨F, hF, fun _ => rfl, hu⟩
    · obtain ⟨v, hv⟩ := frame_constant Ω l
      simp only [hv]
      exact ⟨_, contDiff_smallSlice_deriv hF v, constant_smallSlice hF v,
        constant_smallSlice_integral ha hF hu v⟩
  have h₃ (l : Option (Option (Fin 3))) : Integrable (fun k => smallJet (smallPoint z)
      (smallBallField t) n (smallBallFrame Ω l (smallSlice F hF (a k)))) κ := by
    obtain ⟨G, hG, h, -⟩ := h₂ l
    simp only [h]
    exact integrable_of_continuous ((continuous_smallJet_slice t n hG).comp hc)
  unfold smallFrameJet
  rw [integral_finsetSum _ fun l _ => h₃ l]
  refine sum_le_sum fun l _ => ?_
  obtain ⟨G, hG, h, h'⟩ := h₂ l
  simp only [h]
  exact smallJet_integral_le t n ha hG h' z

end Integral

end NLW
