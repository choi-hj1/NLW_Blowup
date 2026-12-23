module

public import NLW.Acoustic.FiniteNonlinearGalerkin
public import NLW.Acoustic.BaseFamilyOuterLeadingPolynomial
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedOuterSystemRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The reconstructed outgoing jet as a function of all parameters

Section 6.2, (6.9). The point of the finite outgoing system and the parameters `ε, α, ℓ, δ, γ` are
joint variables. The moving frame and the reconstructed first jet are polynomial in the coordinates,
in `ε⁻¹` and in the reciprocal of the height speed.
-/

public section

noncomputable section

open Set
open scoped ContDiff BigOperators Matrix Topology

namespace NLW

local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)
local notation "PJ" => polynomial_jets
local notation "First" => AcousticOuterFirstJet
local notation "Second" => AcousticOuterSecondJet

/-- Freezing the second variable does not increase the derivatives. -/
theorem norm_iteratedFDeriv_freeze_le {E E' G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E × E' → G} {U : Set (E × E')} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {p : E} {c : E'}
    (h : (p, c) ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun q => F (q, c)) p‖ ≤ ‖iteratedFDeriv ℝ n F (p, c)‖ := by
  let L : E →L[ℝ] E × E' := ContinuousLinearMap.inl ℝ E E'
  let a : E × E' := (0, c)
  have hshift (q : E) : L q + a = (q, c) := Prod.ext (add_zero q) (zero_add c)
  let V : Set (E × E') := (fun z => z + a) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hp : L p ∈ V := by
    change L p + a ∈ U
    rwa [hshift]
  have hg : ContDiffOn ℝ ∞ (fun z => F (z + a)) V :=
    hF.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)
  have he := L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn
    (hV.preimage L.continuous).uniqueDiffOn hp (i := n) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ (hV.preimage L.continuous) hp,
    iteratedFDerivWithin_of_isOpen _ hV hp, iteratedFDeriv_comp_add_right n a (L p), hshift] at he
  have hfun : (fun z => F (z + a)) ∘ L = fun q => F (q, c) :=
    funext fun q => congrArg F (hshift q)
  rw [hfun] at he
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ E E'))

/-! ## Closure rules -/

private structure JetFrame {Y : Type} [NormedAddCommGroup Y] (U S : Set Y) (B : Y → ℝ) :
    Prop where
  isOpen : IsOpen U
  subset : S ⊆ U
  one_le : ∀ y ∈ S, 1 ≤ B y

namespace JetFrame

variable {Y F G : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {U S : Set Y} {B : Y → ℝ}

private theorem fst (h : JetFrame U S B) {f : Y → F × G} (hf : PJ U S B f) :
    PJ U S B (fun y => (f y).1) :=
  hf.clm_comp (ContinuousLinearMap.fst ℝ F G) h.isOpen h.subset h.one_le

private theorem snd (h : JetFrame U S B) {f : Y → F × G} (hf : PJ U S B f) :
    PJ U S B (fun y => (f y).2) :=
  hf.clm_comp (ContinuousLinearMap.snd ℝ F G) h.isOpen h.subset h.one_le

private theorem app (h : JetFrame U S B) {ι : Type} [Fintype ι] {f : Y → ι → G}
    (hf : PJ U S B f) (i : ι) : PJ U S B (fun y => f y i) :=
  hf.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => G) i) h.isOpen h.subset
    h.one_le

private theorem add (h : JetFrame U S B) {f g : Y → F} (hf : PJ U S B f) (hg : PJ U S B g) :
    PJ U S B (fun y => f y + g y) := hf.add hg h.isOpen h.subset h.one_le

private theorem sub (h : JetFrame U S B) {f g : Y → F} (hf : PJ U S B f) (hg : PJ U S B g) :
    PJ U S B (fun y => f y - g y) := hf.sub hg h.isOpen h.subset h.one_le

private theorem mul (h : JetFrame U S B) {f g : Y → ℝ} (hf : PJ U S B f) (hg : PJ U S B g) :
    PJ U S B (fun y => f y * g y) := hf.mul hg h.isOpen h.subset h.one_le

private theorem pow (h : JetFrame U S B) {f : Y → ℝ} (hf : PJ U S B f) (k : ℕ) :
    PJ U S B (fun y => f y ^ k) := hf.pow k h.isOpen h.subset h.one_le

private theorem div (h : JetFrame U S B) {f g : Y → ℝ} (hf : PJ U S B f)
    (hg : PJ U S B (fun y => (g y)⁻¹)) : PJ U S B (fun y => f y / g y) := by
  simpa only [div_eq_mul_inv] using h.mul hf hg

private theorem prod (h : JetFrame U S B) {f : Y → F} {g : Y → G} (hf : PJ U S B f)
    (hg : PJ U S B g) : PJ U S B (fun y => (f y, g y)) :=
  hf.prodMk hg h.isOpen h.subset h.one_le

private theorem sum (h : JetFrame U S B) {ι : Type} [Fintype ι] {f : ι → Y → F}
    (hf : ∀ i, PJ U S B (f i)) : PJ U S B (fun y => ∑ i, f i y) :=
  polynomial_jets.sum Finset.univ (fun i _ => hf i) h.isOpen h.subset h.one_le

private theorem pi (h : JetFrame U S B) {ι : Type} [Fintype ι] {f : Y → ι → G}
    (hf : ∀ i, PJ U S B (fun y => f y i)) : PJ U S B f :=
  polynomial_jets.pi hf h.isOpen h.subset h.one_le

private theorem congr (h : JetFrame U S B) {f g : Y → F} (hf : PJ U S B f)
    (he : ∀ y, g y = f y) : PJ U S B g :=
  polynomial_jets.congr hf (fun y _ => he y) h.isOpen h.subset

end JetFrame

/-- The joint frame on points and parameters: the coordinates, `ε⁻¹` and the
reciprocal of the height speed have polynomial jets. -/
private structure PointFrame (U S : Set Z) (B : Z → ℝ) : Prop extends JetFrame U S B where
  id : PJ U S B (fun z => z)
  epsInv : PJ U S B (fun z => (z.2.1)⁻¹)
  speedInv : PJ U S B (fun z => (z.1.speed)⁻¹)

/-- The reconstructed first jet in the joint variables. -/
private def pointJet (z : Z) : First := finiteAcousticPointJet .outgoing z.2.1 z.2.2.2.2.2 z.1

namespace PointFrame

variable {U S : Set Z} {B : Z → ℝ}

private theorem mono (h : PointFrame U S B) {U' S' : Set Z} (hU' : IsOpen U') (hU : U' ⊆ U)
    (hS : S' ⊆ S) (hSU : S' ⊆ U') : PointFrame U' S' B :=
  ⟨⟨hU', hSU, fun y hy => h.one_le y (hS hy)⟩, h.id.mono hU hS, h.epsInv.mono hU hS,
    h.speedInv.mono hU hS⟩

private theorem eps (h : PointFrame U S B) : PJ U S B (fun z => z.2.1) := h.fst (h.snd h.id)
private theorem alpha (h : PointFrame U S B) : PJ U S B (fun z => z.2.2.1) :=
  h.fst (h.snd (h.snd h.id))
private theorem ell (h : PointFrame U S B) : PJ U S B (fun z => z.2.2.2.1) :=
  h.fst (h.snd (h.snd (h.snd h.id)))
private theorem damping (h : PointFrame U S B) : PJ U S B (fun z => z.2.2.2.2.1) :=
  h.fst (h.snd (h.snd (h.snd (h.snd h.id))))
private theorem shift (h : PointFrame U S B) : PJ U S B (fun z => z.2.2.2.2.2) :=
  h.snd (h.snd (h.snd (h.snd (h.snd h.id))))
private theorem speed (h : PointFrame U S B) : PJ U S B (fun z => z.1.speed) :=
  h.fst (h.fst (h.fst (h.fst (h.fst (h.fst h.id)))))
private theorem height (h : PointFrame U S B) : PJ U S B (fun z => z.1.height) :=
  h.snd (h.fst (h.fst (h.fst (h.fst (h.fst h.id)))))
private theorem shear (h : PointFrame U S B) (i : Fin 4) : PJ U S B (fun z => z.1.shear i) :=
  h.app (h.fst (h.snd (h.fst (h.fst (h.fst (h.fst h.id)))))) i
private theorem frame (h : PointFrame U S B) (i : Fin 2) (j : Fin 3) :
    PJ U S B (fun z => z.1.frame i j) :=
  h.app (h.app (h.snd (h.snd (h.fst (h.fst (h.fst (h.fst h.id)))))) i) j
private theorem weightGrad (h : PointFrame U S B) (i : Fin 4) :
    PJ U S B (fun z => z.1.weightGrad i) :=
  h.app (h.fst (h.fst (h.snd (h.fst (h.fst (h.fst h.id)))))) i
private theorem weightTime (h : PointFrame U S B) : PJ U S B (fun z => z.1.weightTime) :=
  h.snd (h.fst (h.snd (h.fst (h.fst (h.fst h.id)))))
private theorem connection (h : PointFrame U S B) (i j : Fin 4) (k : Fin 5) :
    PJ U S B (fun z => z.1.connection i j k) :=
  h.app (h.app (h.app (h.fst (h.snd (h.snd (h.fst (h.fst (h.fst h.id)))))) i) j) k
private theorem sphere (h : PointFrame U S B) (i : Fin 3) :
    PJ U S B (fun z => z.1.sphere i) :=
  (h.snd (h.snd (h.snd (h.fst (h.fst (h.fst h.id)))))).clm_comp
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ) h.isOpen h.subset h.one_le
private theorem prevFirst (h : PointFrame U S B) : PJ U S B (fun z => z.1.prevFirst) :=
  h.fst (h.fst (h.snd (h.fst (h.fst h.id))))
private theorem prevSecond (h : PointFrame U S B) : PJ U S B (fun z => z.1.prevSecond) :=
  h.snd (h.fst (h.snd (h.fst (h.fst h.id))))
private theorem undoShift (h : PointFrame U S B) : PJ U S B (fun z => z.1.undoShift) :=
  h.snd (h.snd (h.fst (h.fst h.id)))
private theorem state (h : PointFrame U S B) (i : Fin 6) : PJ U S B (fun z => z.1.2 i) :=
  h.app (h.snd (h.fst h.id)) i

private theorem b (h : PointFrame U S B) :
    PJ U S B (fun z => FiniteGraphNormalization.outgoing.b z.2.1 z.1.speed) :=
  h.congr (h.mul h.speed (h.mul (polynomial_jets.const (2 : ℝ)⁻¹) h.epsInv)) fun z => by
    change z.1.speed / (2 * z.2.1) = _
    rw [div_eq_mul_inv, mul_inv]

private theorem bInv (h : PointFrame U S B) :
    PJ U S B (fun z => (FiniteGraphNormalization.outgoing.b z.2.1 z.1.speed)⁻¹) :=
  h.congr (h.mul (h.mul (polynomial_jets.const (2 : ℝ)) h.eps) h.speedInv) fun z => by
    change (z.1.speed / (2 * z.2.1))⁻¹ = _
    rw [inv_div, div_eq_mul_inv]

private theorem eta (h : PointFrame U S B) :
    PJ U S B (fun z => FiniteGraphNormalization.outgoing.eta z.2.1) := h.pow h.eps 4

private theorem weight (h : PointFrame U S B) (i : Fin 4) :
    PJ U S B (fun z => finiteGraphWeight z.2.1 i) := by
  by_cases hi : i = 0
  · simpa only [finiteGraphWeight, hi, ite_true] using h.pow h.eps 2
  · simpa only [finiteGraphWeight, hi, ite_false] using
      (polynomial_jets.const (1 : ℝ) : PJ U S B fun _ => (1 : ℝ))

private theorem weightInv (h : PointFrame U S B) (i : Fin 4) :
    PJ U S B (fun z => (finiteGraphWeight z.2.1 i)⁻¹) := by
  by_cases hi : i = 0
  · simpa only [finiteGraphWeight, hi, ite_true, inv_pow] using h.pow h.epsInv 2
  · simpa only [finiteGraphWeight, hi, ite_false] using
      (polynomial_jets.const (1 : ℝ)⁻¹ : PJ U S B fun _ => (1 : ℝ)⁻¹)

private theorem frameEntry (h : PointFrame U S B) (i : Fin 4) (j : Fin 5) :
    PJ U S B (fun z => acousticTrialPointFrame .outgoing z.2.1 z.1 i j) := by
  let W (z : Z) : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of (Fin.cases (z.2.1⁻¹ • finiteGraphE0)
      (fun i => Fin.cases 0 ((z.2.1⁻¹ • Matrix.of z.1.frame) i)))
  have hW (i : Fin 3) (j : Fin 4) : PJ U S B (fun z => W z i j) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact h.mul h.epsInv (polynomial_jets.const (finiteGraphE0 j))
    · refine Fin.cases ?_ (fun l => ?_) j
      · exact polynomial_jets.const (0 : ℝ)
      · exact h.mul h.epsInv (h.frame k l)
  have hrate : PJ U S B (fun z => (FiniteGraphNormalization.outgoing.heightRate z.2.1
      z.1.speed)⁻¹) := h.congr h.speedInv.neg fun z => inv_neg
  change PJ U S B (fun z => acousticOuterSectionFrame
    (FiniteGraphNormalization.outgoing.heightRate z.2.1 z.1.speed) z.1.shear (W z) i j)
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact hrate
    · exact polynomial_jets.const (0 : ℝ)
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact h.div (h.sum fun l => h.mul (hW k l) (h.shear l)).neg hrate
    · exact hW k l

private theorem jet (h : PointFrame U S B) : PJ U S B pointJet := by
  let w (i : Fin 4) (z : Z) : ℝ := ∑ j, acousticTrialPointFrame .outgoing z.2.1 z.1 i j *
    Fin.cases (motive := fun _ => ℝ) (FiniteGraphNormalization.outgoing.b z.2.1 z.1.speed *
      (z.1.2 1 - FiniteGraphNormalization.outgoing.eta z.2.1 * (finiteGraphWeight z.2.1 0)⁻¹ *
        z.1.2 2))
      (fun i : Fin 4 => (finiteGraphWeight z.2.1 i)⁻¹ * z.1.2 i.succ.succ) j
  have hw (i : Fin 4) : PJ U S B (w i) := by
    refine h.sum fun j => h.mul (h.frameEntry i j) ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · exact h.mul h.b (h.sub (h.state 1) (h.mul (h.mul h.eta (h.weightInv 0)) (h.state 2)))
    · exact h.mul (h.weightInv k) (h.state k.succ.succ)
  have hc : PJ U S B (fun z => -z.2.1 * z.1.undoShift) := h.mul h.eps.neg h.undoShift
  refine h.congr (h.prod (h.add (h.fst h.prevFirst)
    (h.mul hc (h.mul (polynomial_jets.const (2 : ℝ)) (hw 0))))
    (h.prod (h.add (h.fst (h.snd h.prevFirst)) (h.mul hc (h.sub (hw 1) (h.mul h.shift (h.state 0)))))
      (h.prod (h.add (h.fst (h.snd (h.snd h.prevFirst))) (h.mul hc (hw 2)))
        (h.add (h.snd (h.snd (h.snd h.prevFirst))) (h.mul hc (hw 3)))))) fun z => rfl

end PointFrame

end NLW
