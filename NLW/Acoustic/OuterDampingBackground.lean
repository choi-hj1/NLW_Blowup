module

public import NLW.Acoustic.OuterDampingControl
public import NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.FinCases

/-! # The cap background as a reading of the comparison potential

Section 6.2, the finite system on the graphs. In the frame of one cap the entries of the cap
background which involve the comparison potential are linear in its first and second derivatives at
the moving section; the other entries are geometric and smooth. Hence a comparison potential of
class `C^(k+2)` gives a background of class `C^k`, for a smooth height with nonzero time derivative.
At the points of a compact set the backgrounds of two potentials differ, with derivatives through
order `k`, by at most a constant times the bound of the difference of the potentials through order
`k + 2`.
-/

public section

noncomputable section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "Back" => FiniteAcousticBackground

/-- The background of the cap about `p`, retracted by `ρ` to the cap, for a
height and a comparison potential on the lifted section. -/
def dampingBackground (ε J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ) (p : UnitSphere)
    (ρ : Space → UnitSphere) (f : P → ℝ) (q : P) : Back :=
  acousticCapBackground p (ρ q.2.2) (acousticPhysicalTensorBackground .outgoing ε J Ω height f
    (q.1, q.2.1, (ρ q.2.2 : Space)))

/-- The point at which the comparison potential is read. -/
def dampingFoot (height : P → ℝ) (ρ : Space → UnitSphere) (q : P) : P :=
  (height (q.1, q.2.1, (ρ q.2.2 : Space)), q.2.1, (ρ q.2.2 : Space))

variable {ε J : ℝ} {Ω : ℝ × ℝ} {height : P → ℝ} {p : UnitSphere} {ρ : Space → UnitSphere}

theorem contDiff_dampingRetract (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) :
    ContDiff ℝ ∞ (fun q : P ↦ ((q.1, q.2.1, (ρ q.2.2 : Space)) : P)) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd))

theorem contDiff_dampingFoot (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) : ContDiff ℝ ∞ (dampingFoot height ρ) :=
  (hh.comp (contDiff_dampingRetract hρ)).prodMk
    (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd))

/-- The physical directions of the cap at the retracted point. -/
private theorem contDiff_dampingDirections (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    {r : ℝ} (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (i : Fin 4) :
    ContDiff ℝ ∞ (fun q : P ↦ acousticCapPhysicalDirections p (ρ q.2.2 : Space) i) := by
  have hf (j : Fin 2) : ContDiff ℝ ∞ (fun q : P ↦ acousticCapFrame p (ρ q.2.2 : Space) j) :=
    (contDiffOn_acousticCapFrame p r j).comp_contDiff (hρ.comp contDiff_snd.snd)
      fun q ↦ hcap q.2.2
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
  · exact contDiff_const
  · exact contDiff_const
  · change ContDiff ℝ ∞ (fun q : P ↦ (((0, 0) : ℝ × ℝ), acousticCapFrame p (ρ q.2.2 : Space) k))
    exact contDiff_const.prodMk (hf k)

/-- Entry `i` of the first derivative of the potential in the cap frame. -/
private def dampingFirst (ε J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ) (p : UnitSphere)
    (ρ : Space → UnitSphere) (i : Fin 4) (f : P → ℝ) (q : P) : ℝ :=
  acousticPhysicalProfileDifferential ε J Ω f (dampingFoot height ρ q)
    (acousticCapPhysicalDirections p (ρ q.2.2 : Space) i)

/-- Entry `i, j` of the covariant second derivative of the potential in the
cap frame. -/
private def dampingSecond (ε J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ) (p : UnitSphere)
    (ρ : Space → UnitSphere) (i j : Fin 4) (f : P → ℝ) (q : P) : ℝ :=
  acousticPhysicalProfileHessian ε J Ω f (dampingFoot height ρ q)
    (acousticCapPhysicalDirections p (ρ q.2.2 : Space) i)
    (acousticCapPhysicalDirections p (ρ q.2.2 : Space) j)

private def dampingFirstVector : Fin 4 → Back :=
  ![((0, 0), (((2, 0, 0, 0), 0), 0)), ((0, 0), (((0, 1, 0, 0), 0), 0)),
    ((0, 0), (((0, 0, 1, 0), 0), 0)), ((0, 0), (((0, 0, 0, 1), 0), 0))]

private def dampingSecondIndex : Fin 10 → Fin 4 × Fin 4 :=
  ![(0, 0), (1, 0), (1, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

private def dampingSecondVector (k : Fin 10) : Back :=
  ((0, 0), ((0, Pi.single k (if k = 0 ∨ k = 1 then 2 else 1)), 0))

/-- The part of the background which depends on the comparison potential. -/
private def dampingReading (ε J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ) (p : UnitSphere)
    (ρ : Space → UnitSphere) (f : P → ℝ) (q : P) : Back :=
  (∑ i, dampingFirst ε J Ω height p ρ i f q • dampingFirstVector i) +
    ∑ k, dampingSecond ε J Ω height p ρ (dampingSecondIndex k).1 (dampingSecondIndex k).2 f q •
      dampingSecondVector k

private theorem dampingReading_eq (f : P → ℝ) (q : P) :
    dampingReading ε J Ω height p ρ f q =
      ((0, 0), ((acousticCapComparisonFirst p (ρ q.2.2)
        (acousticPhysicalProfileDifferential ε J Ω f (dampingFoot height ρ q)),
        acousticCapComparisonSecond p (ρ q.2.2)
          (acousticPhysicalProfileHessian ε J Ω f (dampingFoot height ρ q))), 0)) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp [dampingReading, dampingFirstVector, dampingSecondVector, Fin.sum_univ_four,
      Prod.fst_sum]
  · simp [dampingReading, dampingFirstVector, dampingSecondVector, Fin.sum_univ_four,
      acousticCapComparisonFirst, dampingFirst, mul_comm, Prod.fst_sum, Prod.snd_sum]
  · funext k
    simp only [dampingReading, dampingFirstVector, dampingSecondVector, Prod.snd_add,
      Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Fin.sum_univ_four,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    fin_cases k <;>
      simp [acousticCapComparisonSecond, acousticComparisonSecondEntries, dampingSecond,
        dampingSecondIndex, mul_comm]
  · simp [dampingReading, dampingFirstVector, dampingSecondVector, Fin.sum_univ_four,
      Prod.snd_sum]

/-- The background is a geometric part plus the reading of the potential. -/
private theorem dampingBackground_eq (f : P → ℝ) (q : P) :
    dampingBackground ε J Ω height p ρ f q =
      dampingBackground ε J Ω height p ρ (fun _ ↦ 0) q + dampingReading ε J Ω height p ρ f q := by
  have hz : (fun _ : P ↦ (0 : ℝ)) = 0 := rfl
  have h1 (x : P) : acousticPhysicalProfileDifferential ε J Ω (fun _ ↦ (0 : ℝ)) x = 0 := by
    simp [acousticPhysicalProfileDifferential]
  have h2 (x : P) : acousticPhysicalProfileHessian ε J Ω (fun _ ↦ (0 : ℝ)) x = 0 := by
    have hd : fderiv ℝ (fun _ : P ↦ (0 : ℝ)) = 0 := by
      funext y
      simp
    ext u v <;> simp [acousticPhysicalProfileHessian, hd]
  rw [dampingReading_eq]
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · change _ = _ + ((0, 0) : _ × _)
    rw [Prod.mk_zero_zero, add_zero]
    rfl
  · change acousticCapComparisonFirst p _ _ = acousticCapComparisonFirst p _
      (acousticPhysicalProfileDifferential ε J Ω (fun _ ↦ 0) _) + _
    rw [h1]
    simp only [acousticCapComparisonFirst, zero_apply, mul_zero]
    change _ = ((0, 0, 0, 0) : AcousticOuterFirstJet) + _
    rw [show ((0, 0, 0, 0) : AcousticOuterFirstJet) = 0 from rfl, zero_add]
    rfl
  · change acousticCapComparisonSecond p _ _ = acousticCapComparisonSecond p _
      (acousticPhysicalProfileHessian ε J Ω (fun _ ↦ 0) _) + _
    rw [h2]
    have h0 : acousticCapComparisonSecond p (ρ q.2.2 : Space) 0 = 0 := by
      funext k
      fin_cases k <;> simp [acousticCapComparisonSecond, acousticComparisonSecondEntries]
    rw [h0, zero_add]
    rfl
  · change _ = _ + (0 : ℝ)
    rw [add_zero]
    rfl

private theorem dampingControlled_first {k : ℕ} (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) {S : Set P} (hS : IsCompact S)
    (i : Fin 4) :
    DampingControlled k (dampingFoot height ρ) S (dampingFirst ε J Ω height p ρ i) :=
  (dampingControlled_fderiv (contDiff_dampingFoot hh hρ) hS).clm_apply hS
    ((acousticPhysicalProfileDirections ε J Ω).contDiff.comp (contDiff_dampingDirections hρ hcap i))

private theorem dampingControlled_second {k : ℕ} (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) {S : Set P} (hS : IsCompact S)
    (i j : Fin 4) :
    DampingControlled k (dampingFoot height ρ) S (dampingSecond ε J Ω height p ρ i j) := by
  have hζ := contDiff_dampingFoot hh hρ
  have hv (i : Fin 4) :=
    (acousticPhysicalProfileDirections ε J Ω).contDiff.comp (contDiff_dampingDirections hρ hcap i)
  have h₂ := ((dampingControlled_fderiv₂ (k := k) hζ hS).clm_apply hS (hv i)).clm_apply hS (hv j)
  have hn : ContDiff ℝ ∞ (fun q : P ↦ ((0, (0, 0), (ρ q.2.2 : Space)) : P)) :=
    contDiff_const.prodMk (contDiff_const.prodMk (hρ.comp contDiff_snd.snd))
  have hw : ContDiff ℝ ∞ (fun q : P ↦ -((ε * J)⁻¹ ^ 2 *
      ⟪(acousticCapPhysicalDirections p (ρ q.2.2 : Space) i).2,
        (acousticCapPhysicalDirections p (ρ q.2.2 : Space) j).2⟫_ℝ)) :=
    (contDiff_const.mul ((contDiff_dampingDirections hρ hcap i).snd.inner ℝ
      (contDiff_dampingDirections hρ hcap j).snd)).neg
  have h₁ := ((dampingControlled_fderiv (k := k) hζ hS).clm_apply hS hn).mul_smooth hS hw
  have h := h₂.add h₁
  convert h using 3 with f q
  simp only [dampingSecond, acousticPhysicalProfileHessian, dampingFoot, sub_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_apply, acousticPhysicalAngularMetric, smul_eq_mul,
    Function.comp_apply, innerSL_apply_apply]
  rw [sub_eq_add_neg]
  congr 1
  change -((ε * J)⁻¹ ^ 2 * _ * ⟪_, _⟫_ℝ) = _
  simp only [acousticPhysicalAngularProjection, ContinuousLinearMap.coe_snd']
  ring

private theorem dampingControlled_reading {k : ℕ} (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) {S : Set P} (hS : IsCompact S) :
    DampingControlled k (dampingFoot height ρ) S (dampingReading ε J Ω height p ρ) :=
  (DampingControlled.sum _ fun i _ ↦
    (dampingControlled_first hh hρ hcap hS i).smul_const (dampingFirstVector i)).add
  (DampingControlled.sum _ fun k _ ↦
    (dampingControlled_second hh hρ hcap hS _ _).smul_const (dampingSecondVector k))

private theorem dampingReading_sub {f g : P → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (q : P) : dampingReading ε J Ω height p ρ (fun x ↦ f x - g x) q =
      dampingReading ε J Ω height p ρ f q - dampingReading ε J Ω height p ρ g q := by
  have hd (x : P) : fderiv ℝ (fun x ↦ f x - g x) x = fderiv ℝ f x - fderiv ℝ g x :=
    fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  have hd' : fderiv ℝ (fun x ↦ f x - g x) = fun x ↦ fderiv ℝ f x - fderiv ℝ g x := funext hd
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hdg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have h₁ (i : Fin 4) : dampingFirst ε J Ω height p ρ i (fun x ↦ f x - g x) q =
      dampingFirst ε J Ω height p ρ i f q - dampingFirst ε J Ω height p ρ i g q := by
    simp only [dampingFirst, acousticPhysicalProfileDifferential, hd,
      ContinuousLinearMap.comp_apply, sub_apply]
  have h₂ (i j : Fin 4) : dampingSecond ε J Ω height p ρ i j (fun x ↦ f x - g x) q =
      dampingSecond ε J Ω height p ρ i j f q - dampingSecond ε J Ω height p ρ i j g q := by
    simp only [dampingSecond, acousticPhysicalProfileHessian, hd', fderiv_fun_sub (hdf _) (hdg _),
      sub_apply, ContinuousLinearMap.bilinearComp_apply, smul_apply, smul_eq_mul]
    ring
  simp only [dampingReading, h₁, h₂, sub_smul, Finset.sum_sub_distrib]
  abel

/-- The geometric part of the background is smooth. -/
private theorem contDiff_dampingBackground_zero (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) :
    ContDiff ℝ ∞ (dampingBackground ε J Ω height p ρ (fun _ ↦ 0)) := by
  let mode : FiniteGraphNormalization := .outgoing
  let d := acousticPhysicalHeightSpeed mode ε height
  let b := fun x ↦ mode.b ε (d x)
  let shear := acousticPhysicalSectionGradient J Ω height
  have hd : ContDiff ℝ ∞ d := contDiff_acousticPhysicalHeightSpeed mode ε hh
  have hs : ContDiff ℝ ∞ shear := contDiff_acousticPhysicalSectionGradient J Ω hh
  have hb : ContDiff ℝ ∞ b := by
    simp only [b, mode, FiniteGraphNormalization.b]
    fun_prop
  have hg := contDiff_acousticPhysicalSectionGradient J Ω hb
  have ht := (hb.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiff_const (c := ((1, (0, 0), 0) : P)))
  have hq : ContDiff ℝ ∞ (fun x : P ↦ (height x, x.2)) := hh.prodMk contDiff_snd
  have h0 : ContDiff ℝ ∞ (fun _ : P ↦ (0 : ℝ)) := contDiff_const
  have hD := (contDiff_acousticPhysicalProfileDifferential ε J Ω h0).comp hq
  have hH := (contDiff_acousticPhysicalProfileHessian ε J Ω h0).comp hq
  have hΓ (j : Fin 5) : ContDiff ℝ ∞
      (fun x ↦ acousticPhysicalConnection mode ε J Ω d shear x j) := by
    apply contDiffOn_univ.mp
    apply contDiffOn_acousticPhysicalConnection mode ε J Ω isOpen_univ hd.contDiffOn hs.contDiffOn
    intro x _
    exact (heightRate_acousticPhysicalHeightSpeed mode hε height x).trans_ne (hrate x)
  exact (contDiffOn_acousticCapBackground p r
    (acousticPhysicalTensorBackground mode ε J Ω height (fun _ ↦ 0)) hd hh hs hg ht contDiff_const
    hD hH hΓ).comp_contDiff (contDiff_dampingRetract hρ) fun q ↦ hcap q.2.2

/-- A comparison potential of class `C^(k+2)` gives a background of class
`C^k`, if `ε ≠ 0`, the height is smooth with nonzero time derivative and the
retraction is smooth with values in the cap. -/
theorem contDiff_dampingBackground (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) {k : ℕ} {f : P → ℝ}
    (hf : ContDiff ℝ (k + 2 : ℕ) f) : ContDiff ℝ k (dampingBackground ε J Ω height p ρ f) := by
  rw [show dampingBackground ε J Ω height p ρ f = fun q ↦
    dampingBackground ε J Ω height p ρ (fun _ ↦ 0) q + dampingReading ε J Ω height p ρ f q from
      funext (dampingBackground_eq f)]
  exact ((contDiff_dampingBackground_zero hε hh hrate hρ hcap).of_le (by simp)).add
    ((dampingControlled_reading hh hρ hcap isCompact_empty).smooth f hf)

/-- A smooth comparison potential gives a smooth background. -/
theorem contDiff_dampingBackground_infty (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dampingBackground ε J Ω height p ρ f) :=
  contDiff_infty.mpr fun _ ↦
    contDiff_dampingBackground hε hh hrate hρ hcap (hf.of_le (by simp))

/-- Section 6.2, the finite system: at the points of a compact set the derivatives through order `k`
of the difference of the backgrounds of two comparison potentials are bounded by the derivatives
through order `k + 2` of the difference of the potentials at the moving section. -/
theorem exists_dampingBackground_sub_le (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (k : ℕ) {S : Set P}
    (hS : IsCompact S) :
    ∃ C ≥ (0 : ℝ), ∀ f g : P → ℝ, ContDiff ℝ (k + 2 : ℕ) f → ContDiff ℝ (k + 2 : ℕ) g →
      ∀ q ∈ S, ∀ B ≥ (0 : ℝ),
      (∀ i ≤ k + 2, ‖iteratedFDeriv ℝ i (fun x ↦ f x - g x) (dampingFoot height ρ q)‖ ≤ B) →
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun q ↦ dampingBackground ε J Ω height p ρ f q -
        dampingBackground ε J Ω height p ρ g q) q‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := (dampingControlled_reading (ε := ε) (J := J) (Ω := Ω) (k := k) hh hρ hcap
    hS).bound
  refine ⟨C, hC, fun f g hf hg q hq B hB hfg i hi ↦ ?_⟩
  have h2 : (2 : ℕ∞ω) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k
  have he : (fun q ↦ dampingBackground ε J Ω height p ρ f q -
      dampingBackground ε J Ω height p ρ g q) =
      dampingReading ε J Ω height p ρ (fun x ↦ f x - g x) := by
    funext q
    rw [dampingBackground_eq f, dampingBackground_eq g,
      dampingReading_sub (hf.of_le h2) (hg.of_le h2)]
    abel
  rw [he]
  exact h _ (hf.sub hg) q hq B hB hfg i hi

/-- The background is periodic in the angles. -/
theorem dampingPeriodic_dampingBackground (hh : AcousticPhysicalPeriodic height) {f : P → ℝ}
    (hf : AcousticPhysicalPeriodic f) :
    DampingPeriodic (dampingBackground ε J Ω height p ρ f) := by
  have hper := acousticPhysicalTensorBackground_periodic .outgoing ε J Ω hh hf
  intro t θ y
  have h₁ := acousticPhysicalPeriodic_firstAngle hper t θ.2 (ρ y : Space) θ.1
  have h₂ := acousticPhysicalPeriodic_secondAngle hper t θ.1 (ρ y : Space) θ.2
  exact ⟨congrArg (acousticCapBackground p (ρ y)) h₁, congrArg (acousticCapBackground p (ρ y)) h₂⟩

/-- At a point of the cap where the retraction is the identity the background
is the one read in the frame of the cap. -/
theorem dampingBackground_of_retract_eq {f : P → ℝ} (t : ℝ) (θ : ℝ × ℝ) {y : UnitSphere}
    (hy : ρ y = y) : dampingBackground ε J Ω height p ρ f (t, (θ, (y : Space))) =
      acousticCapBackground p y
        (acousticPhysicalTensorBackground .outgoing ε J Ω height f (t, θ, y)) := by
  simp only [dampingBackground, hy]

end NLW
