module

public import NLW.Angular.InwardScaledTransfer
public import NLW.Angular.InwardGraphJetBudget

import NLW.Acoustic.ParameterRange
import NLW.Angular.InwardRadialTaper
import all NLW.Angular.InwardSpherePatch
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closed inward transfer from interior cutoffs

The physical graph is differentiated within the starting half-space. Its
first and second within differentials give the acoustic jet at the starting
slice and the same jet as the ambient graph at strictly larger radii.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

open AcousticJetParameters

/-- The time-radius-space half-space on which the physical graph is defined. -/
@[expose] def inwardPhysicalHalfSpace (lo : ℝ) : Set (ℝ × ℝ × Space) :=
  univ ×ˢ (Ici lo ×ˢ univ)

/-- The starting half-space has unique within differentials. -/
theorem uniqueDiffOn_inwardPhysicalHalfSpace (lo : ℝ) :
    UniqueDiffOn ℝ (inwardPhysicalHalfSpace lo) :=
  uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici lo).prod uniqueDiffOn_univ)

/-- The first within differential evaluated in physical directions. -/
@[expose] noncomputable def inwardPhysicalDifferentialWithin (lo J : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (z : ℝ × ℝ × Space) :
    (ℝ × ℝ × Space) →L[ℝ] ℝ :=
  (fderivWithin ℝ G (inwardPhysicalHalfSpace lo) z).comp (inwardAngularDirection J)

/-- The second within differential evaluated in two physical directions. -/
@[expose] noncomputable def inwardPhysicalSecondDifferentialWithin (lo J : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (z : ℝ × ℝ × Space) :
    (ℝ × ℝ × Space) →L[ℝ] (ℝ × ℝ × Space) →L[ℝ] ℝ :=
  let P := ℝ × ℝ × Space
  let S := inwardAngularDirection J
  let H := inwardPhysicalHalfSpace lo
  ((ContinuousLinearMap.compL ℝ P P ℝ).flip S).comp
    ((fderivWithin ℝ (fderivWithin ℝ G H) H z).comp S)

/-- The scaled radial velocity defined by the within differential. -/
@[expose] noncomputable def inwardPhysicalRadialWithin (lo : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (z : ℝ × ℝ × Space) : ℝ :=
  2 * fderivWithin ℝ G (inwardPhysicalHalfSpace lo) z (0, 1, 0)

/-- Acoustic parameters from the within graph jet. The angular Hessian
includes the curvature term from restriction to the reference sphere. -/
@[expose] noncomputable def inwardAcousticParametersWithin {E : Type*}
    (lo J L δ : ℝ) (G : ℝ × ℝ × Space → ℝ) (a κ : E → ℝ) (ang : E → UnitSphere)
    (e : E → OrthonormalBasis (Fin 3) ℝ Space) (y : E) : Base :=
  let H := inwardPhysicalHalfSpace lo
  let p := (a y, κ y, (ang y : Space))
  let D := fderivWithin ℝ G H p
  let K := fderivWithin ℝ (fderivWithin ℝ G H) H p
  let v := fun i => ((0, 0, e y i) : ℝ × ℝ × Space)
  let g := fun i => J⁻¹ * D (v i)
  let b := fun u i => J⁻¹ * K u (v i)
  let h := fun i j => J⁻¹ ^ 2 *
    (K (v i) (v j) - inner ℝ (e y i) (e y j) * D (0, 0, (ang y : Space)))
  (![2 * D (0, 1, 0), 2 * K (0, 1, 0) (0, 1, 0), 2 * K (1, 0, 0) (0, 1, 0),
    D (1, 0, 0), K (1, 0, 0) (1, 0, 0), g 1, g 2, b (0, 1, 0) 1, b (0, 1, 0) 2,
    b (1, 0, 0) 1, b (1, 0, 0) 2, h 1 1, h 1 2, h 2 2], L, κ y, δ)

private theorem contDiff_withAlpha (α : ℝ) : ContDiff ℝ ∞ (withAlpha α) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_snd.snd.fst.prodMk (contDiff_snd.snd.snd.prodMk contDiff_const)))

private theorem contDiffOn_halfSpace_fderivWithin {lo : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × ℝ × Space → F} (hG : ContDiffOn ℝ ∞ G (inwardPhysicalHalfSpace lo)) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ G (inwardPhysicalHalfSpace lo))
      (inwardPhysicalHalfSpace lo) :=
  fun _ hz => (hG _ hz).fderivWithin_right (uniqueDiffOn_inwardPhysicalHalfSpace lo) (by simp) hz

/-- A smooth within graph and smooth chart data give smooth acoustic
parameters throughout the closed parameter set. -/
theorem contDiffOn_inwardAcousticParametersWithin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {lo J L δ : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {a κ : E → ℝ} {ang : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space}
    (hG : ContDiffOn ℝ ∞ G (inwardPhysicalHalfSpace lo))
    (ha : ContDiffOn ℝ ∞ a s) (hκ : ContDiffOn ℝ ∞ κ s)
    (hang : ContDiffOn ℝ ∞ (fun y => (ang y : Space)) s)
    (he : ∀ i, ContDiffOn ℝ ∞ (fun y => e y i) s) (hlo : ∀ y ∈ s, lo ≤ κ y) :
    ContDiffOn ℝ ∞ (inwardAcousticParametersWithin lo J L δ G a κ ang e) s := by
  let p := fun y => (a y, κ y, (ang y : Space))
  have hp : ContDiffOn ℝ ∞ p s := ha.prodMk (hκ.prodMk hang)
  have hm : MapsTo p s (inwardPhysicalHalfSpace lo) :=
    fun y hy => ⟨mem_univ _, hlo y hy, mem_univ _⟩
  have hDG := contDiffOn_halfSpace_fderivWithin hG
  have hD := hDG.comp hp hm
  have hK := (contDiffOn_halfSpace_fderivWithin hDG).comp hp hm
  have hW (i : Fin 3) : ContDiffOn ℝ ∞ (fun y => ((0, 0, e y i) : ℝ × ℝ × Space)) s :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk (he i))
  have hV : ContDiffOn ℝ ∞ (fun y => ((0, 0, (ang y : Space)) : ℝ × ℝ × Space)) s :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hang)
  apply ContDiffOn.prodMk _ (contDiffOn_const.prodMk (hκ.prodMk contDiffOn_const))
  apply contDiffOn_pi.mpr
  intro i
  have hd (v : ℝ × ℝ × Space) := hD.clm_apply (contDiffOn_const (c := v))
  have hk (u v : ℝ × ℝ × Space) :=
    (hK.clm_apply (contDiffOn_const (c := u))).clm_apply (contDiffOn_const (c := v))
  have hg (i : Fin 3) := (contDiffOn_const (c := J⁻¹)).mul (hD.clm_apply (hW i))
  have hb (u : ℝ × ℝ × Space) (i : Fin 3) :=
    (contDiffOn_const (c := J⁻¹)).mul
      ((hK.clm_apply (contDiffOn_const (c := u))).clm_apply (hW i))
  have hh (i j : Fin 3) :=
    (contDiffOn_const (c := J⁻¹ ^ 2)).mul
      (((hK.clm_apply (hW i)).clm_apply (hW j)).sub
        ((ContDiffOn.inner ℝ (he i) (he j)).mul (hD.clm_apply hV)))
  fin_cases i
  · exact contDiffOn_const.mul (hd (0, 1, 0))
  · exact contDiffOn_const.mul (hk (0, 1, 0) (0, 1, 0))
  · exact contDiffOn_const.mul (hk (1, 0, 0) (0, 1, 0))
  · exact hd (1, 0, 0)
  · exact hk (1, 0, 0) (1, 0, 0)
  · exact hg 1
  · exact hg 2
  · exact hb (0, 1, 0) 1
  · exact hb (0, 1, 0) 2
  · exact hb (1, 0, 0) 1
  · exact hb (1, 0, 0) 2
  · exact hh 1 1
  · exact hh 1 2
  · exact hh 2 2


private theorem halfSpace_mem_nhds {lo : ℝ} {z : ℝ × ℝ × Space} (hz : lo < z.2.1) :
    inwardPhysicalHalfSpace lo ∈ 𝓝 z :=
  mem_of_superset ((continuous_fst.comp continuous_snd).continuousAt (Ioi_mem_nhds hz))
    (fun _ hw => ⟨mem_univ _, le_of_lt hw, mem_univ _⟩)

private theorem within_differentials_eq_of_germ {lo : ℝ} {z : ℝ × ℝ × Space}
    {G F : ℝ × ℝ × Space → ℝ} (hz : lo < z.2.1) (he : G =ᶠ[𝓝 z] F) :
    fderivWithin ℝ G (inwardPhysicalHalfSpace lo) z = fderiv ℝ F z ∧
    fderivWithin ℝ (fderivWithin ℝ G (inwardPhysicalHalfSpace lo))
      (inwardPhysicalHalfSpace lo) z = fderiv ℝ (fderiv ℝ F) z := by
  have hstrict : ∀ᶠ w : ℝ × ℝ × Space in 𝓝 z, lo < w.2.1 :=
    (continuous_fst.comp continuous_snd).continuousAt (Ioi_mem_nhds hz)
  have hfirst : fderivWithin ℝ G (inwardPhysicalHalfSpace lo) =ᶠ[𝓝 z] fderiv ℝ F := by
    filter_upwards [hstrict, he.fderiv (𝕜 := ℝ)] with w hw hD
    rw [fderivWithin_of_mem_nhds (halfSpace_mem_nhds hw), hD]
  exact ⟨hfirst.eq_of_nhds,
    (fderivWithin_of_mem_nhds (halfSpace_mem_nhds hz)).trans hfirst.fderiv_eq⟩

private theorem parametersWithin_eq_of_germ {E : Type*} {lo J L δ : ℝ}
    {G F : ℝ × ℝ × Space → ℝ} {a κ : E → ℝ} {ang : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space} {y : E}
    (hy : lo < κ y) (he : G =ᶠ[𝓝 (a y, κ y, (ang y : Space))] F) :
    inwardAcousticParametersWithin lo J L δ G a κ ang e y =
      inwardAcousticParameters J L δ F a κ ang e y := by
  obtain ⟨hD, hK⟩ := within_differentials_eq_of_germ hy he
  simp only [inwardAcousticParametersWithin, inwardAcousticParameters,
    scaledAcousticGraphJet, phaseGraphRadial, hD, hK]

/-- At strict radii the acoustic parameters use precisely the ambient graph jet. -/
theorem inwardAcousticParametersWithin_eq_of_lt {E : Type*} {lo J L δ : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {a κ : E → ℝ} {ang : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space} {y : E} (hy : lo < κ y) :
    inwardAcousticParametersWithin lo J L δ G a κ ang e y =
      inwardAcousticParameters J L δ G a κ ang e y :=
  parametersWithin_eq_of_germ hy (EventuallyEq.rfl)

private theorem exists_contDiff_inward_cutoff {lo : ℝ} {z : ℝ × ℝ × Space}
    {G : ℝ × ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (inwardPhysicalHalfSpace lo)) (hz : lo < z.2.1) :
    ∃ F : ℝ × ℝ × Space → ℝ, ContDiff ℝ ∞ F ∧ G =ᶠ[𝓝 z] F := by
  let r := z.2.1
  let t := fun w : ℝ × ℝ × Space => (r - w.2.1) / (r - lo)
  let F := fun w => inwardRadialCutoff (t w) * G w
  have ht : ContDiff ℝ ∞ t :=
    (contDiff_const.sub (contDiff_fst.comp contDiff_snd)).div_const _
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro w
    by_cases hw : lo < w.2.1
    · exact ((contDiff_inwardRadialCutoff.comp ht).contDiffAt).mul
        ((hG w ⟨mem_univ _, hw.le, mem_univ _⟩).contDiffAt (halfSpace_mem_nhds hw))
    · have ht' : (1 / 2 : ℝ) < t w := by
        apply (lt_div_iff₀ (sub_pos.mpr hz)).2
        change 1 / 2 * (r - lo) < r - w.2.1
        have hle := le_of_not_gt hw
        linarith only [hle, hz]
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [ht.continuous.continuousAt (Ioi_mem_nhds ht')] with v hv
      exact mul_eq_zero_of_left (inwardRadialCutoff_eq_zero (le_of_lt hv)) _
  · have ht' : t z < (1 / 4 : ℝ) := by
      change (r - r) / (r - lo) < 1 / 4
      rw [sub_self, zero_div]
      norm_num
    filter_upwards [ht.continuous.continuousAt (Iio_mem_nhds ht')] with v hv
    change G v = inwardRadialCutoff (t v) * G v
    rw [inwardRadialCutoff_eq_one (le_of_lt hv), one_mul]

/-- At an interior radius the parameter jet obeys the ambient polynomial
budget. The cutoff is identically one on a neighborhood of the chosen point,
so its derivative bounds do not enter the estimate. -/
theorem norm_iteratedFDerivWithin_inwardAcousticParametersWithin_le_of_lt {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E} {n : ℕ}
    {lo J L δ B : ℝ} {G : ℝ × ℝ × Space → ℝ} {a κ : E → ℝ}
    {ang : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hxlo : lo < κ x)
    (hG : ContDiffOn ℝ ∞ G (inwardPhysicalHalfSpace lo))
    (ha : ContDiffOn ℝ ∞ a s) (hκ : ContDiffOn ℝ ∞ κ s)
    (hang : ContDiffOn ℝ ∞ (fun y => (ang y : Space)) s)
    (he : ∀ i, ContDiffOn ℝ ∞ (fun y => e y i) s)
    (hB : 1 ≤ B) (hJ : |J⁻¹| ≤ B) (hL : |L| ≤ B) (hδ : |δ| ≤ B)
    (hg₁ : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
      (fun y => inwardPhysicalDifferentialWithin lo J G (a y, κ y, (ang y : Space))) s x‖ ≤ B)
    (hg₂ : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
      (fun y => inwardPhysicalSecondDifferentialWithin lo J G (a y, κ y, (ang y : Space))) s x‖ ≤ B)
    (hκB : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s x‖ ≤ B)
    (hangB : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun y => (ang y : Space)) s x‖ ≤ B)
    (heB : ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun y => e y j) s x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (inwardAcousticParametersWithin lo J L δ G a κ ang e) s x‖ ≤
      2 * (2 : ℝ) ^ (2 * n) * B ^ 3 := by
  let p := fun y => (a y, κ y, (ang y : Space))
  have hp : ContinuousWithinAt p s x := (ha.prodMk (hκ.prodMk hang)).continuousOn x hx
  obtain ⟨F, hF, hcut⟩ := exists_contDiff_inward_cutoff (z := p x) hG hxlo
  have hlocal : ∀ᶠ y in 𝓝[s] x, lo < κ y ∧ G =ᶠ[𝓝 (p y)] F := by
    have hn : ∀ᶠ z : ℝ × ℝ × Space in 𝓝 (p x), lo < z.2.1 :=
      (continuous_fst.comp continuous_snd).continuousAt (Ioi_mem_nhds hxlo)
    exact hp.eventually (hn.and (eventually_eventually_nhds.mpr hcut))
  have h₁ : (fun y => inwardPhysicalDifferentialWithin lo J G (p y)) =ᶠ[𝓝[s] x]
      fun y => inwardPhysicalDifferential J F (p y) :=
    hlocal.mono fun y ⟨hy, hcut'⟩ => by
      simp only [inwardPhysicalDifferentialWithin, inwardPhysicalDifferential,
        (within_differentials_eq_of_germ hy hcut').1]
  have h₂ : (fun y => inwardPhysicalSecondDifferentialWithin lo J G (p y)) =ᶠ[𝓝[s] x]
      fun y => inwardPhysicalSecondDifferential J F (p y) :=
    hlocal.mono fun y ⟨hy, hcut'⟩ => by
      simp only [inwardPhysicalSecondDifferentialWithin, inwardPhysicalSecondDifferential,
        (within_differentials_eq_of_germ hy hcut').2]
  have hq : inwardAcousticParametersWithin lo J L δ G a κ ang e =ᶠ[𝓝[s] x]
      inwardAcousticParameters J L δ F a κ ang e :=
    hlocal.mono fun _ ⟨hy, hcut'⟩ => parametersWithin_eq_of_germ hy hcut'
  rw [hq.iteratedFDerivWithin_eq (hq.eq_of_nhdsWithin hx) n]
  refine norm_iteratedFDerivWithin_inwardAcousticParameters_le hs hx hF ha hκ hang he
    hB hJ hL hδ (fun i hi => ?_) (fun i hi => ?_) hκB hangB heB
  · rw [← h₁.iteratedFDerivWithin_eq (h₁.eq_of_nhdsWithin hx) i]
    exact hg₁ i hi
  · rw [← h₂.iteratedFDerivWithin_eq (h₂.eq_of_nhdsWithin hx) i]
    exact hg₂ i hi


private theorem le_on_closure_of_continuousOn {E : Type*} [TopologicalSpace E]
    {s t : Set E} {f : E → ℝ} {b : ℝ} (hf : ContinuousOn f s)
    (ht : t ⊆ s) (h : ∀ y ∈ t, f y ≤ b) {x : E} (hx : x ∈ s)
    (hxt : x ∈ closure t) : f x ≤ b := by
  have hm : MapsTo f t (Iic b) := h
  have hmem := ((hf x hx).mono ht).mem_closure hxt hm
  rw [isClosed_Iic.closure_eq] at hmem
  exact hmem

/-- The exact and model operators read from the within jet agree separately
with the physical graph operators at every strict radius where the graph is
smooth and the acoustic denominators are nonzero. -/
theorem inwardAcousticRhsWithin_eq_of_lt {E : Type*} {lo α L δ : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {a κ : E → ℝ} {ang : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space} {y : E}
    (hG : ContDiffOn ℝ ∞ G (inwardPhysicalHalfSpace lo)) (hy : lo < κ y)
    (he : e y 0 = (ang y : Space))
    (hd : withAlpha α
      (inwardAcousticParametersWithin lo (nullSphereRadius (α * L)) L δ G a κ ang e y) ∈
      nondegenerateDomain) :
    let q := inwardAcousticParametersWithin lo (nullSphereRadius (α * L)) L δ G a κ ang e y
    scaledRhs (withAlpha α q) = scaledAcousticGraphRhs α L δ G (a y) (κ y) (ang y) ∧
      modelRhs (withAlpha α q) =
        acousticModelGraphRhs (nullSphereRadius (α * L)) L δ G (a y) (κ y) (ang y) := by
  dsimp only
  have hq := inwardAcousticParametersWithin_eq_of_lt (J := nullSphereRadius (α * L))
    (L := L) (δ := δ) (G := G) (a := a) (ang := ang) (e := e) hy
  rw [hq] at hd ⊢
  let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G (a y) (κ y) (ang y) (e y)
  have hj : ScaledAcousticJet.ofTuple
      (inwardAcousticParameters (nullSphereRadius (α * L)) L δ G a κ ang e y).1 = j := by
    dsimp only [j]
    unfold inwardAcousticParameters
    generalize scaledAcousticGraphJet (nullSphereRadius (α * L)) G
      (a y) (κ y) (ang y) (e y) = k
    cases k
    rfl
  have hG₂ : ContDiffAt ℝ 2 G (a y, κ y, (ang y : Space)) :=
    (hG.contDiffAt (halfSpace_mem_nhds hy)).of_le (by simp)
  have hw := hd.2.2.1
  change (ScaledAcousticJet.ofTuple
    (inwardAcousticParameters (nullSphereRadius (α * L)) L δ G a κ ang e y).1).slope α ≠ 0 at hw
  rw [hj] at hw
  change phaseGraphSlope α G (a y, κ y, (ang y : Space)) ≠ 0 at hw
  constructor
  · unfold scaledRhs withAlpha
    dsimp only
    rw [hj]
    exact scaledAcousticGraphJet_scaledRhs_eq he hG₂ hd.2.1 hw
  · unfold modelRhs withAlpha
    dsimp only
    rw [hj]
    exact scaledAcousticGraphJet_modelRhs_eq he hG₂

/-- Transfer from the exact scaled acoustic operator to the spherical model
for a physical graph smooth within the starting half-space. The strict
radial points are dense in the parameter set. Both operators are evaluated
from the within jet, including at the start. The constants depend on the
derivative order and are independent of the radius where the jet is taken. -/
theorem exists_norm_iteratedFDerivWithin_inward_scaled_transfer_within (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
        {lo α L δ B : ℝ} {G : ℝ × ℝ × Space → ℝ}
        {a κ : E → ℝ} {ang : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let J := nullSphereRadius (α * L)
        let p := fun y => (a y, κ y, (ang y : Space))
        let q := inwardAcousticParametersWithin lo J L δ G a κ ang e
        UniqueDiffOn ℝ s → x ∈ s →
        (∀ y ∈ s, lo ≤ κ y) → s ⊆ closure {y ∈ s | lo < κ y} →
        ContDiffOn ℝ ∞ G (inwardPhysicalHalfSpace lo) →
        ContDiffOn ℝ ∞ a s → ContDiffOn ℝ ∞ κ s →
        ContDiffOn ℝ ∞ (fun y => (ang y : Space)) s →
        (∀ j, ContDiffOn ℝ ∞ (fun y => e y j) s) →
        1 ≤ B → |J⁻¹| ≤ B → |L| ≤ B → |δ| ≤ B →
        |α| ≤ (16 * (2 * (2 : ℝ) ^ (2 * n) * B ^ 3) ^ 4)⁻¹ →
        (∀ y ∈ s, B⁻¹ ≤ inwardPhysicalRadialWithin lo G (p y)) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
          (fun w => inwardPhysicalDifferentialWithin lo J G (p w)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
          (fun w => inwardPhysicalSecondDifferentialWithin lo J G (p w)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun w => (ang w : Space)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun w => e w j) s y‖ ≤ B) →
        (∀ y ∈ s, withAlpha α (q y) ∈ nondegenerateDomain) ∧
          ‖iteratedFDerivWithin ℝ n (rhsDifference α ∘ q) s x‖ ≤ C * B ^ N * |α| := by
  obtain ⟨C, N, hC, hTransfer⟩ :=
    exists_norm_iteratedFDerivWithin_acoustic_rhsDifference_le n
  let A : ℝ := 2 * (2 : ℝ) ^ (2 * n)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨C * A ^ N, 3 * N, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA), ?_⟩
  intro E _ _ s x lo α L δ B G a κ ang e J p q hs hx hlo hdense hG ha hκ hang he hB hJ hL hδ
    hα hR hg₁ hg₂ hκB hangB heB
  let M := A * B ^ 3
  let t := {y ∈ s | lo < κ y}
  have ht : t ⊆ s := fun _ hy => hy.1
  have hBM : B ≤ M := by
    have hpB : B ≤ B ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ (3 : ℕ) by decide)
    exact hpB.trans (le_mul_of_one_le_left (by positivity) hA)
  have hM : 1 ≤ M := hB.trans hBM
  have hα' : |α| ≤ (16 * M ^ 4)⁻¹ := hα
  have hαM : |α| ≤ M := hα'.trans (by
    have h16 : 1 ≤ 16 * M ^ 4 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM)
    exact (inv_le_one_of_one_le₀ h16).trans hM)
  have hq : ContDiffOn ℝ ∞ q s := contDiffOn_inwardAcousticParametersWithin hG ha hκ hang he hlo
  have hqB (y : E) (hy : y ∈ t) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i q s y‖ ≤ M := by
    refine (norm_iteratedFDerivWithin_inwardAcousticParametersWithin_le_of_lt hs hy.1 hy.2
      hG ha hκ hang he hB hJ hL hδ
      (fun j hj => hg₁ y hy.1 j (hj.trans hi)) (fun j hj => hg₂ y hy.1 j (hj.trans hi))
      (fun j hj => hκB y hy.1 j (hj.trans hi)) (fun j hj => hangB y hy.1 j (hj.trans hi))
      (fun k j hj => heB y hy.1 k j (hj.trans hi))).trans ?_
    dsimp only [M, A]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hi))
        (by norm_num)) (by positivity)
  have hq0 (y : E) (hy : y ∈ s) : ‖q y‖ ≤ M :=
    le_on_closure_of_continuousOn hq.continuousOn.norm ht
      (fun w hw => by simpa only [norm_iteratedFDerivWithin_zero] using hqB w hw 0 (Nat.zero_le n))
      hy (hdense hy)
  have hsize (y : E) (hy : y ∈ s) : ‖withAlpha α (q y)‖ ≤ M := by
    have hp := (show ‖(q y).1‖ ≤ M from (le_max_left _ _).trans (hq0 y hy))
    have hκ0 := hκB y hy 0 (Nat.zero_le n)
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hκ0
    apply (norm_le_iff_coordinate_bounds (zero_le_one.trans hM)).2
    exact ⟨fun j => (Real.norm_eq_abs ((q y).1 j)) ▸ (norm_le_pi_norm (q y).1 j).trans hp,
      hL.trans hBM, hκ0.trans hBM, hδ.trans hBM, hαM⟩
  have hRb (y : E) (hy : y ∈ s) : M⁻¹ ≤ |(q y).1 0| :=
    ((inv_le_inv₀ (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hB)).2 hBM).trans
      ((hR y hy).trans (le_abs_self _))
  have hdomain (y : E) (hy : y ∈ s) : withAlpha α (q y) ∈ nondegenerateDomain :=
    (reciprocal_denominator_bounds hM (hsize y hy) (hRb y hy) hα').1
  have hqα := (contDiff_withAlpha α).comp_contDiffOn hq
  have hres : ContDiffOn ℝ ∞ (rhsDifference α ∘ q) s :=
    (contDiffOn_scaledRhs.sub contDiffOn_modelRhs).comp hqα hdomain
  have hlim := le_on_closure_of_continuousOn
    (hres.continuousOn_iteratedFDerivWithin (by simp : (n : ℕ∞ω) ≤ ∞) hs).norm ht
    (fun y (hy : y ∈ t) => hTransfer hs hy.1 hq hdomain hM (hsize y hy.1) (hRb y hy.1)
      hα' (fun i _ hi => hqB y hy i hi)) hx (hdense hx)
  refine ⟨hdomain, hlim.trans_eq ?_⟩
  dsimp only [M]
  rw [mul_pow, pow_mul]
  ring

/-- The strict radial part of the physical parameter slab is dense up to both
endpoints, independently of the angular chart set. -/
theorem inward_scaled_slab_subset_closure_strict_radius {lo hi : ℝ} (h : lo < hi)
    {U : Set (ℝ × ℝ)} :
    let s := (univ : Set ℝ) ×ˢ (Icc lo hi ×ˢ U)
    s ⊆ closure {y ∈ s | lo < y.2.1} := by
  intro s
  have hsub : (univ : Set ℝ) ×ˢ (Ioc lo hi ×ˢ U) ⊆ {y ∈ s | lo < y.2.1} :=
    fun y hy => ⟨⟨hy.1, ⟨hy.2.1.1.le, hy.2.1.2⟩, hy.2.2⟩, hy.2.1.1⟩
  refine subset_trans ?_ (closure_mono hsub)
  rw [closure_prod_eq, closure_prod_eq, closure_univ, closure_Ioc h.ne]
  exact prod_mono Subset.rfl (prod_mono Subset.rfl subset_closure)


private theorem inwardAngularDirection_eq (J : ℝ) (z : ℝ × ℝ × Space) :
    inwardAngularDirection J z = (z.1, z.2.1, J⁻¹ • z.2.2) := rfl

/-- The physical time-angle evaluation sends the radial half-space to the
physical profile domain and is smooth there after the radius dilation. -/
theorem contDiffOn_inwardPhysicalPhaseGraphWithin {lo J ε : ℝ} {Ω : ℝ × ℝ}
    {H : InwardSpherePoint → ℝ} (hH : ContDiffOn ℝ ∞ H (inwardSphereDomain lo)) :
    ContDiffOn ℝ ∞ ((H ∘ inwardPhysicalPhaseMap Ω ε) ∘ inwardAngularDirection J⁻¹)
      (inwardPhysicalHalfSpace lo) := by
  have hphase : MapsTo (inwardPhysicalPhaseMap Ω ε) (inwardPhysicalHalfSpace lo)
      (inwardSphereDomain lo) := by
    intro z hz
    rw [inwardPhysicalPhaseMap_apply]
    exact ⟨hz.2.1, mem_univ _⟩
  have hdilation : MapsTo (inwardAngularDirection J⁻¹) (inwardPhysicalHalfSpace lo)
      (inwardPhysicalHalfSpace lo) := by
    intro z hz
    rw [inwardAngularDirection_eq]
    exact ⟨mem_univ _, hz.2.1, mem_univ _⟩
  exact (hH.comp (inwardPhysicalPhaseMap Ω ε).contDiff.contDiffOn hphase).comp
    (inwardAngularDirection J⁻¹).contDiff.contDiffOn hdilation

/-- The within radial velocity of the phase-evaluated, dilated graph is the
actual physical profile velocity, including at the starting radius. -/
theorem inwardPhysicalRadialWithin_phase_dilation {lo J ε : ℝ} (Ω : ℝ × ℝ)
    {H : InwardSpherePoint → ℝ} (hH : ContDiffOn ℝ ∞ H (inwardSphereDomain lo))
    {z : ℝ × ℝ × Space} (hz : lo ≤ z.2.1) :
    inwardPhysicalRadialWithin lo
        ((H ∘ inwardPhysicalPhaseMap Ω ε) ∘ inwardAngularDirection J⁻¹) z =
      inwardGraphRadial lo H (z.2.1, J • z.2.2, (z.1 / ε) • Ω) := by
  let T := (inwardPhysicalPhaseMap Ω ε).comp (inwardAngularDirection J⁻¹)
  have hT (w : ℝ × ℝ × Space) : T w = (w.2.1, J • w.2.2, (w.1 / ε) • Ω) := by
    change inwardPhysicalPhaseMap Ω ε (inwardAngularDirection J⁻¹ w) = _
    rw [inwardAngularDirection_eq, inwardPhysicalPhaseMap_apply, inv_inv]
  have hpre : T ⁻¹' inwardSphereDomain lo = inwardPhysicalHalfSpace lo := by
    ext w
    rw [mem_preimage, hT]
    change (lo ≤ w.2.1 ∧ _ ∈ univ) ↔ w.1 ∈ univ ∧ lo ≤ w.2.1 ∧ w.2.2 ∈ univ
    simp only [mem_univ, and_true, true_and]
  have hs := uniqueDiffOn_inwardPhysicalHalfSpace lo
  have hu := uniqueDiffOn_inwardSphereDomain lo
  have hzt : T z ∈ inwardSphereDomain lo := by rw [hT]; exact ⟨hz, mem_univ _⟩
  have hzs : z ∈ inwardPhysicalHalfSpace lo := ⟨mem_univ _, hz, mem_univ _⟩
  have hd := T.iteratedFDerivWithin_comp_right hH hu (hpre.symm ▸ hs) hzt
    (i := 1) (by simp)
  rw [hpre] at hd
  have happ := DFunLike.congr_fun hd (fun _ : Fin 1 => ((0, 1, 0) : ℝ × ℝ × Space))
  have hrad : T (0, 1, 0) = (1, 0) := by rw [hT]; simp only [smul_zero, zero_div, zero_smul]; rfl
  rw [iteratedFDerivWithin_one_apply (hs z hzs),
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at happ
  rw [iteratedFDerivWithin_one_apply (hu (T z) hzt), hrad, hT z] at happ
  exact congrArg (2 * ·) happ

/-- The physical first and second graph differentials after dilation are the
within differentials in physical position, including the starting radius. -/
theorem inward_physical_differentialsWithin_of_dilation {lo J : ℝ} (hJ : J ≠ 0)
    {H : ℝ × ℝ × Space → ℝ} (hH : ContDiffOn ℝ ∞ H (inwardPhysicalHalfSpace lo))
    {z : ℝ × ℝ × Space} (hz : lo ≤ z.2.1) :
    let F := H ∘ inwardAngularDirection J⁻¹
    let p := (z.1, z.2.1, J • z.2.2)
    let s := inwardPhysicalHalfSpace lo
    inwardPhysicalDifferentialWithin lo J F z = fderivWithin ℝ H s p ∧
      inwardPhysicalSecondDifferentialWithin lo J F z =
        fderivWithin ℝ (fderivWithin ℝ H s) s p := by
  intro F p s
  let S := inwardAngularDirection J
  let T := inwardAngularDirection J⁻¹
  have hT (w : ℝ × ℝ × Space) : T w = (w.1, w.2.1, J • w.2.2) := by
    rw [inwardAngularDirection_eq, inv_inv]
  have hpre : T ⁻¹' s = s := by
    ext w
    rw [mem_preimage, hT]
    change (w.1 ∈ univ ∧ lo ≤ w.2.1 ∧ J • w.2.2 ∈ univ) ↔
      w.1 ∈ univ ∧ lo ≤ w.2.1 ∧ w.2.2 ∈ univ
    simp only [mem_univ]
  have hinv (v : ℝ × ℝ × Space) : T (S v) = v := by
    rw [hT, show S v = _ from inwardAngularDirection_eq J v]
    simp only [smul_smul, mul_inv_cancel₀ hJ, one_smul, Prod.mk.eta]
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_inwardPhysicalHalfSpace lo
  have hzs : z ∈ s := ⟨mem_univ _, hz, mem_univ _⟩
  have hzt : T z ∈ s := by rw [hT]; exact ⟨mem_univ _, hz, mem_univ _⟩
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have hd := T.iteratedFDerivWithin_comp_right hH hs (hpre.symm ▸ hs) hzt
      (i := 1) (by simp)
    rw [hpre] at hd
    have happ := DFunLike.congr_fun hd (fun _ => S v)
    rw [iteratedFDerivWithin_one_apply (hs z hzs),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDerivWithin_one_apply (hs (T z) hzt), hinv, hT z] at happ
    exact happ
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hd := T.iteratedFDerivWithin_comp_right hH hs (hpre.symm ▸ hs) hzt
      (i := 2) (by simp)
    rw [hpre] at hd
    have happ := DFunLike.congr_fun hd ![S u, S v]
    rw [iteratedFDerivWithin_two_apply _ hs hzs,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDerivWithin_two_apply _ hs hzt] at happ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hinv, hT z] at happ
    change fderivWithin ℝ (fderivWithin ℝ (H ∘ T) s) s z (S u) (S v) =
      fderivWithin ℝ (fderivWithin ℝ H s) s p u v
    exact happ


/-- The scaled transfer estimate on the closed physical time-radius-chart
slab. The model and exact terms use the same within graph jet. -/
theorem exists_norm_iteratedFDerivWithin_inward_scaled_transfer_closed_slab (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ {lo hi α L δ B : ℝ} {U : Set (ℝ × ℝ)} {x : ℝ × ℝ × (ℝ × ℝ)}
        {G : ℝ × ℝ × Space → ℝ} {ang : ℝ × ℝ × (ℝ × ℝ) → UnitSphere}
        {e : ℝ × ℝ × (ℝ × ℝ) → OrthonormalBasis (Fin 3) ℝ Space},
        let s := (univ : Set ℝ) ×ˢ (Icc lo hi ×ˢ U)
        let κ : ℝ × ℝ × (ℝ × ℝ) → ℝ := fun y => y.2.1
        let J := nullSphereRadius (α * L)
        let p := fun y : ℝ × ℝ × (ℝ × ℝ) => (y.1, κ y, (ang y : Space))
        let q := inwardAcousticParametersWithin lo J L δ G Prod.fst κ ang e
        lo < hi → UniqueDiffOn ℝ U → x ∈ s →
        ContDiffOn ℝ ∞ G (inwardPhysicalHalfSpace lo) →
        ContDiffOn ℝ ∞ (fun y => (ang y : Space)) s →
        (∀ j, ContDiffOn ℝ ∞ (fun y => e y j) s) →
        1 ≤ B → |J⁻¹| ≤ B → |L| ≤ B → |δ| ≤ B →
        |α| ≤ (16 * (2 * (2 : ℝ) ^ (2 * n) * B ^ 3) ^ 4)⁻¹ →
        (∀ y ∈ s, B⁻¹ ≤ inwardPhysicalRadialWithin lo G (p y)) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
          (fun w => inwardPhysicalDifferentialWithin lo J G (p w)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
          (fun w => inwardPhysicalSecondDifferentialWithin lo J G (p w)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun w => (ang w : Space)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun w => e w j) s y‖ ≤ B) →
        (∀ y ∈ s, withAlpha α (q y) ∈ nondegenerateDomain) ∧
          ‖iteratedFDerivWithin ℝ n (rhsDifference α ∘ q) s x‖ ≤ C * B ^ N * |α| := by
  obtain ⟨C, N, hC, h⟩ := exists_norm_iteratedFDerivWithin_inward_scaled_transfer_within n
  refine ⟨C, N, hC, ?_⟩
  intro lo hi α L δ B U x G ang e s κ J p q hlt hU hx hG hang he hB hJ hL hδ hα
    hR hg₁ hg₂ hκB hangB heB
  exact h (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hlt).prod hU)) hx
    (fun _ hy => hy.2.1.1) (inward_scaled_slab_subset_closure_strict_radius hlt)
    hG contDiff_fst.contDiffOn (contDiff_fst.comp contDiff_snd).contDiffOn
    hang he hB hJ hL hδ hα hR hg₁ hg₂ hκB hangB heB


/-- The physical history potential supplies the closed-slab velocity used in
the transfer through the same phase evaluation and dilation as its graph. -/
theorem InwardSequenceStage.inwardPhysicalRadialWithin_eq_physicalVelocity
    {N Λ : ℕ} {lo aStar J D d ε K τ t : ℝ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage lo (fun _ : Unit => P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici lo))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile lo univ (S.fast () k j).representative)
    (ht : lo ≤ t) (x : UnitSphere) (Ω : ℝ × ℝ) :
    inwardPhysicalRadialWithin lo
      (((S.physicalPotential P A r ε K Gb) ∘ inwardPhysicalPhaseMap Ω ε) ∘
        inwardAngularDirection J⁻¹) (τ, t, (x : Space)) =
      S.physicalVelocity P A r ε K Gb (t, J • (x : Space), (τ / ε) • Ω) :=
  inwardPhysicalRadialWithin_phase_dilation Ω (S.contDiffOn_physicalPotential P A r ε K hGb hF) ht

end NLW
