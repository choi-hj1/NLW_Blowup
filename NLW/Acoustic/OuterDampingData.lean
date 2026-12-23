module

public import NLW.Acoustic.OuterDampingControl
public import NLW.Acoustic.OuterDampingPullback
public import NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.BaseFamilyOuterPrefixSmall
import NLW.Acoustic.OutwardFoliationWords
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingControl
import all NLW.Acoustic.OuterDampingPullback
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The initial array of a graph near the comparison potential

Section 6.3, the initial differences, and the limit `δ → 0` in Corollary 6.4, convergence of the
traces. On a graph of the foliation the array of the finite system is linear in the difference `w`
of the graph and the comparison potential and reads its first derivatives. In the clamped
coordinates of a cap its tangential words are bounded by the derivatives of `w` at the points of the
initial graph.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingData : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The point of the section over the retracted direction. -/
def dampingStart (ρ : Space → UnitSphere) (q : P) : P := (q.1, q.2.1, (ρ q.2.2 : Space))

/-- The foot of the section at which the difference is read. -/
def dampingStartFoot (height : P → ℝ) (ρ : Space → UnitSphere) (q : P) : P :=
  (height (dampingStart ρ q), q.2.1, (ρ q.2.2 : Space))

/-- The array in the clamped coordinates of a cap, as a function of the
difference `w` of the graph and the comparison potential. -/
def dampingInitial (ε J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ) (ρ : Space → UnitSphere) (w : P → ℝ)
    (q : P) : Vec := dampingArray ε J Ω height w 0 (dampingStart ρ q)

/-- The array depends only on the difference of the two graphs. -/
theorem dampingArray_sub (ε J : ℝ) (Ω : ℝ × ℝ) (height U f : P → ℝ) :
    dampingArray ε J Ω height U f = dampingArray ε J Ω height (fun x ↦ U x - f x) 0 := by
  have h : (fun x ↦ U x - f x) - (0 : P → ℝ) = U - f := sub_zero _
  have h₁ : dampingPotential ε height U f = dampingPotential ε height (fun x ↦ U x - f x) 0 := by
    unfold dampingPotential
    rw [h]
  have h₂ : dampingRadial ε height U f = dampingRadial ε height (fun x ↦ U x - f x) 0 := by
    unfold dampingRadial
    rw [h]
  unfold dampingArray
  rw [h₁, h₂]

/-- The array in terms of the potential, its gradient and the velocity. -/
private theorem dampingArray_eq_readings (ε J : ℝ) (Ω : ℝ × ℝ) (height U f : P → ℝ) (x : P) :
    dampingArray ε J Ω height U f x = Fin.cases (dampingPotential ε height U f x)
      (Fin.cases (dampingRadial ε height U f x + FiniteGraphNormalization.outgoing.eta ε *
        acousticPhysicalSectionGradient J Ω (dampingPotential ε height U f) x 0)
        fun i ↦ finiteGraphWeight ε i *
          acousticPhysicalSectionGradient J Ω (dampingPotential ε height U f) x i) := by
  rfl

variable {ε J a : ℝ} {Ω : ℝ × ℝ} {height : P → ℝ} {ρ : Space → UnitSphere}

private theorem contDiff_dampingStart (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) :
    ContDiff ℝ ∞ (dampingStart ρ) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd))

private theorem contDiff_dampingStartFoot (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) :
    ContDiff ℝ ∞ (dampingStartFoot height ρ) :=
  (hh.comp (contDiff_dampingStart hρ)).prodMk
    (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd))

/-- The vector along which the difference is differentiated for the entry `i`
of the gradient. -/
private def dampingStartVector (J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ) (ρ : Space → UnitSphere)
    (i : Fin 4) (q : P) : P :=
  let v := acousticPhysicalSectionGenerators J Ω (ρ q.2.2 : Space) i.succ
  (fderiv ℝ height (dampingStart ρ q) v, v.2)

private theorem contDiff_dampingStartVector (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (i : Fin 4) :
    ContDiff ℝ ∞ (dampingStartVector J Ω height ρ i) := by
  have hs : ContDiff ℝ ∞ (dampingStart ρ) := contDiff_dampingStart hρ
  have hv : ContDiff ℝ ∞ (fun q : P ↦
      acousticPhysicalSectionGenerators J Ω (ρ q.2.2 : Space) i.succ) := by
    have h := (contDiff_acousticPhysicalSectionGenerators J Ω i.succ).comp hs
    exact h
  have hd : ContDiff ℝ ∞ (fderiv ℝ height) := hh.fderiv_right (by simp)
  have hd' : ContDiff ℝ ∞ (fun q : P ↦ fderiv ℝ height (dampingStart ρ q)) := hd.comp hs
  exact (hd'.clm_apply hv).prodMk hv.snd

/-- The entries of the initial array as readings of the difference. -/
private theorem dampingInitial_eq (hh : ContDiff ℝ ∞ height) {w : P → ℝ} (hw : ContDiff ℝ 2 w)
    (q : P) :
    let σ := FiniteGraphNormalization.outgoing.potentialVariationScale ε
    let D := fderiv ℝ w (dampingStartFoot height ρ q)
    dampingInitial ε J Ω height ρ w q = Fin.cases (σ⁻¹ * w (dampingStartFoot height ρ q))
      (Fin.cases ((FiniteGraphNormalization.outgoing.velocityVariationScale ε)⁻¹ *
          (2 * D (1, (0, 0), 0)) + FiniteGraphNormalization.outgoing.eta ε *
            (σ⁻¹ * D (dampingStartVector J Ω height ρ 0 q)))
        fun i ↦ finiteGraphWeight ε i * (σ⁻¹ * D (dampingStartVector J Ω height ρ i q))) := by
  intro σ D
  have hpot : dampingPotential ε height w 0 = fun s : P ↦ σ⁻¹ * w (height s, s.2) := by
    funext s
    simp only [dampingPotential, sub_zero]
    rfl
  have hgrad (i : Fin 4) : acousticPhysicalSectionGradient J Ω (dampingPotential ε height w 0)
      (dampingStart ρ q) i = σ⁻¹ * D (dampingStartVector J Ω height ρ i q) := by
    let x := dampingStart ρ q
    have hΨ : HasFDerivAt (fun s : P ↦ (height s, s.2))
        ((fderiv ℝ height x).prod (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × Space))) x :=
      (hh.differentiable (by simp) x).hasFDerivAt.prodMk hasFDerivAt_snd
    have hd := (((hw.differentiable (by simp) (height x, x.2)).hasFDerivAt.comp x hΨ).const_mul
      σ⁻¹).fderiv
    simp only [acousticPhysicalSectionGradient, hpot]
    change fderiv ℝ (fun s : P ↦ σ⁻¹ * (w ∘ fun s : P ↦ (height s, s.2)) s) x _ = _
    rw [hd]
    rfl
  have hrad : dampingRadial ε height w 0 (dampingStart ρ q) =
      (FiniteGraphNormalization.outgoing.velocityVariationScale ε)⁻¹ *
        (2 * D (1, (0, 0), 0)) := by
    simp only [dampingRadial, sub_zero]
    rfl
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · change dampingPotential ε height w 0 (dampingStart ρ q) = _
    rw [hpot]
    rfl
  · change dampingRadial ε height w 0 (dampingStart ρ q) +
      FiniteGraphNormalization.outgoing.eta ε * acousticPhysicalSectionGradient J Ω
        (dampingPotential ε height w 0) (dampingStart ρ q) 0 = _
    rw [hgrad, hrad]
    rfl
  · change finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω
      (dampingPotential ε height w 0) (dampingStart ρ q) i = _
    rw [hgrad]
    rfl

/-- The value of the field at the image points. -/
private theorem dampingControlled_eval {k : ℕ} {ζ : P → P} (hζ : ContDiff ℝ ∞ ζ) {S : Set P}
    (hS : IsCompact S) : DampingControlled k ζ S (fun f q ↦ f (ζ q)) := by
  obtain ⟨C, hC, h⟩ := exists_comp_bound (Y := ℝ) (k := k) hζ hS
  exact ⟨fun f hf ↦ (hf.of_le (by exact_mod_cast Nat.le_add_right k 2)).comp (hζ.of_le (by simp)),
    C, hC, fun f hf q hq B hB hf' ↦ h f (hf.of_le (by exact_mod_cast Nat.le_add_right k 2)) q hq B
      hB fun i hi ↦ hf' i (by omega)⟩

/-- The unit vectors of the array. -/
private def dampingUnit (i : Fin 6) : Vec := Pi.single i 1

private theorem dampingControlled_initial (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {k : ℕ} {S : Set P} (hS : IsCompact S) :
    DampingControlled k (dampingStartFoot height ρ) S (dampingInitial ε J Ω height ρ) := by
  have hζ : ContDiff ℝ ∞ (dampingStartFoot height ρ) := contDiff_dampingStartFoot hh hρ
  let σ := FiniteGraphNormalization.outgoing.potentialVariationScale ε
  let ν := FiniteGraphNormalization.outgoing.velocityVariationScale ε
  let η := FiniteGraphNormalization.outgoing.eta ε
  have h₀ := (dampingControlled_eval (k := k) hζ hS).smul_const (σ⁻¹ • dampingUnit 0)
  have h₁ := ((dampingControlled_fderiv (k := k) hζ hS).clm_apply hS
    (contDiff_const (c := ((1, (0, 0), 0) : P)))).smul_const ((ν⁻¹ * 2) • dampingUnit 1)
  have hg (i : Fin 4) := (dampingControlled_fderiv (k := k) hζ hS).clm_apply hS
    (contDiff_dampingStartVector (J := J) (Ω := Ω) hh hρ i)
  have h₂ := (hg 0).smul_const ((η * σ⁻¹) • dampingUnit 1)
  have h₃ := DampingControlled.sum Finset.univ fun i _ ↦
    (hg i).smul_const ((finiteGraphWeight ε i * σ⁻¹) • dampingUnit i.succ.succ)
  have h := (h₀.add h₁).add (h₂.add h₃)
  let T : (P → ℝ) → P → Vec := fun w q ↦
    (w (dampingStartFoot height ρ q) • (σ⁻¹ • dampingUnit 0) +
      fderiv ℝ w (dampingStartFoot height ρ q) (1, (0, 0), 0) • ((ν⁻¹ * 2) • dampingUnit 1)) +
      (fderiv ℝ w (dampingStartFoot height ρ q) (dampingStartVector J Ω height ρ 0 q) •
        ((η * σ⁻¹) • dampingUnit 1) +
      ∑ i : Fin 4, fderiv ℝ w (dampingStartFoot height ρ q)
        (dampingStartVector J Ω height ρ i q) •
          ((finiteGraphWeight ε i * σ⁻¹) • dampingUnit i.succ.succ))
  have hT : DampingControlled k (dampingStartFoot height ρ) S T := h
  have he (w : P → ℝ) (hw : ContDiff ℝ (k + 2 : ℕ) w) :
      dampingInitial ε J Ω height ρ w = T w := by
    have hw₂ : ContDiff ℝ 2 w := hw.of_le (by exact_mod_cast Nat.le_add_left 2 k)
    funext q
    rw [dampingInitial_eq hh hw₂ q]
    let D := fderiv ℝ w (dampingStartFoot height ρ q)
    funext l
    refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun l ↦ ?_) l) l
    · change σ⁻¹ * w (dampingStartFoot height ρ q) = T w q 0
      simp [T, dampingUnit, Fin.sum_univ_four, Fin.ext_iff, mul_comm]
    · change ν⁻¹ * (2 * D (1, (0, 0), 0)) + η * (σ⁻¹ * D (dampingStartVector J Ω height ρ 0 q)) =
        T w q 1
      simp [T, dampingUnit, Fin.sum_univ_four, Fin.ext_iff]
      ring
    · change finiteGraphWeight ε l * (σ⁻¹ * D (dampingStartVector J Ω height ρ l q)) =
        T w q l.succ.succ
      fin_cases l <;> simp [T, dampingUnit, Fin.sum_univ_four, Fin.ext_iff, D] <;> ring
  refine ⟨fun w hw ↦ (he w hw) ▸ hT.smooth w hw, ?_⟩
  obtain ⟨C, hC, hb⟩ := hT.bound
  exact ⟨C, hC, fun w hw q hq B hB hw' ↦ (he w hw) ▸ hb w hw q hq B hB hw'⟩

theorem contDiff_dampingInitial (hh : ContDiff ℝ ∞ height)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {k : ℕ} {w : P → ℝ}
    (hw : ContDiff ℝ (k + 2 : ℕ) w) : ContDiff ℝ k (dampingInitial ε J Ω height ρ w) :=
  (dampingControlled_initial hh hρ isCompact_empty).smooth w hw

theorem dampingPeriodic_dampingInitial (hh : AcousticPhysicalPeriodic height) {w : P → ℝ}
    (hw : AcousticPhysicalPeriodic w) : DampingPeriodic (dampingInitial ε J Ω height ρ w) := by
  have hpot : AcousticPhysicalPeriodic (dampingPotential ε height w 0) := by
    intro i x
    have hs : (x + acousticPhysicalAnglePeriod i).2 = x.2 + (acousticPhysicalAnglePeriod i).2 := rfl
    have h := hw i (height x, x.2)
    have he : ((height x, x.2) : P) + acousticPhysicalAnglePeriod i =
        (height x, x.2 + (acousticPhysicalAnglePeriod i).2) :=
      Prod.ext (add_zero _) rfl
    rw [he] at h
    simp only [dampingPotential, sub_zero, hh i x, hs]
    exact congrArg _ h
  have hrad : AcousticPhysicalPeriodic (dampingRadial ε height w 0) := by
    intro i x
    have hs : (x + acousticPhysicalAnglePeriod i).2 = x.2 + (acousticPhysicalAnglePeriod i).2 := rfl
    have h := hw.fderiv i (height x, x.2)
    have he : ((height x, x.2) : P) + acousticPhysicalAnglePeriod i =
        (height x, x.2 + (acousticPhysicalAnglePeriod i).2) :=
      Prod.ext (add_zero _) rfl
    rw [he] at h
    simp only [dampingRadial, sub_zero, hh i x, hs]
    rw [h]
  have hgrad := acousticPhysicalSectionGradient_periodic J Ω hpot
  intro t θ y
  have key (e : ℝ × ℝ) (hp : ∀ x : P, dampingPotential ε height w 0 (x + (0, (e, 0))) =
      dampingPotential ε height w 0 x) (hr : ∀ x : P, dampingRadial ε height w 0 (x + (0, (e, 0))) =
      dampingRadial ε height w 0 x) (hg : ∀ x : P, acousticPhysicalSectionGradient J Ω
        (dampingPotential ε height w 0) (x + (0, (e, 0))) =
        acousticPhysicalSectionGradient J Ω (dampingPotential ε height w 0) x) :
      dampingInitial ε J Ω height ρ w (t, (θ + e, y)) =
        dampingInitial ε J Ω height ρ w (t, (θ, y)) := by
    have hx : dampingStart ρ (t, (θ + e, y)) = dampingStart ρ (t, (θ, y)) + (0, (e, 0)) :=
      Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)
    unfold dampingInitial
    rw [hx, dampingArray_eq_readings, dampingArray_eq_readings, hp, hr, hg]
  exact ⟨by
      have h := key (1, 0) (hpot 0) (hrad 0) (hgrad 0)
      rwa [show θ + (1, 0) = (θ.1 + 1, θ.2) by ext <;> simp] at h, by
      have h := key (0, 1) (hpot 1) (hrad 1) (hgrad 1)
      rwa [show θ + (0, 1) = (θ.1, θ.2 + 1) by ext <;> simp] at h⟩

/-- A pointwise derivative along every orbit gives the derivative of the
translates in the uniform norm. -/
private theorem hasDerivAt_translate_of_orbit {J : ℝ} {j : L} {u v : C(X, Vec)}
    (h : ∀ x, HasDerivAt (fun r ↦ u (finiteAcousticTangentialFlow J j r x)) (v x) 0) (s : ℝ) :
    HasDerivAt (fun r ↦ u.comp (finiteAcousticTangentialFlow J j r))
      (v.comp (finiteAcousticTangentialFlow J j s)) s := by
  have hc : Continuous fun s : ℝ ↦ v.comp (finiteAcousticTangentialFlow J j s) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (v.continuous.comp (continuous_finiteAcousticTangentialFlow J j))
  refine hasDerivAt_section_of_pointwise hc (fun s x ↦ ?_) s
  have h₀ := h (finiteAcousticTangentialFlow J j s x)
  have h₁ : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := (hasDerivAt_id s).sub_const s
  have h₂ := HasDerivAt.scomp_of_eq s h₀ h₁ (sub_self s).symm
  rw [one_smul] at h₂
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  change u (finiteAcousticTangentialFlow J j r x) =
    u (finiteAcousticTangentialFlow J j (r - s) (finiteAcousticTangentialFlow J j s x))
  rw [← finiteFlow_add, add_sub_cancel]

/-- The limit `δ → 0` in Corollary 6.4, the traces on the initial graph. The array of a periodic
difference of class `C^(N+2)` in the clamped coordinates of a cap has tangential words through order
`N`, continuous in the uniform norm. They are bounded by the derivatives of the difference through
order `N + 2` at the points of the initial graph, with one constant for all differences. -/
theorem exists_dampingInitial_words (J : ℝ) (hh : ContDiff ℝ ∞ height)
    (hhp : AcousticPhysicalPeriodic height) (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ w : P → ℝ, ContDiff ℝ (N + 2 : ℕ) w → AcousticPhysicalPeriodic w →
      ∃ g : List L → C(X, Vec),
        (∀ (θ : ℝ × ℝ) (y : UnitSphere),
          g [] (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
            dampingArray ε J Ω height w 0 (a, (θ, (ρ y : Space)))) ∧
        (∀ q : List L, q.length < N → ∀ (j : L) (u : ℝ),
          HasDerivAt (fun r ↦ (g q).comp (finiteAcousticTangentialFlow J j r))
            ((g (j :: q)).comp (finiteAcousticTangentialFlow J j u)) u) ∧
        ∀ B ≥ (0 : ℝ), (∀ (θ : ℝ × ℝ) (y : UnitSphere), ∀ i ≤ N + 2,
          ‖iteratedFDeriv ℝ i w (height (a, θ, (y : Space)), θ, (y : Space))‖ ≤ B) →
          ∀ q : List L, q.length ≤ N → ‖g q‖ ≤ C * B := by
  let S : Set P := Icc a a ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Metric.closedBall 0 1)
  have hS : IsCompact S := isCompact_Icc.prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  obtain ⟨C₁, hC₁, h₁⟩ := (dampingControlled_initial (ε := ε) (J := J) (Ω := Ω) (k := N)
    hh hρ hS).bound
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_dampingAmbientWord_le (W := Vec) J hS N
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun w hw hwp ↦ ?_⟩
  let F : P → Vec := dampingInitial ε J Ω height ρ w
  have hF : ContDiff ℝ N F := contDiff_dampingInitial hh hρ hw
  have hFp : DampingPeriodic F := dampingPeriodic_dampingInitial hhp hwp
  have hcont (q : List L) (hq : q.length ≤ N) :
      Continuous fun x : X ↦ dampingDescend (dampingAmbientWord J F (q.map some)) a x :=
    (continuous_dampingDescend_word J hF hFp (q.map some) (by simpa using hq)).comp
      (continuous_const.prodMk continuous_id)
  let g (q : List L) : C(X, Vec) :=
    if hq : q.length ≤ N then ⟨_, hcont q hq⟩ else 0
  have hg (q : List L) (hq : q.length ≤ N) (x : X) :
      g q x = dampingDescend (dampingAmbientWord J F (q.map some)) a x := by
    simp only [g, dite_eq_left hq]
    rfl
  refine ⟨g, fun θ y ↦ ?_, fun q hq j u ↦ ?_, fun B hB hwB q hq ↦ ?_⟩
  · rw [hg [] (Nat.zero_le _)]
    exact hFp.descend_eq a θ y
  · refine hasDerivAt_translate_of_orbit (fun x ↦ ?_) u
    have h := hasMixedJets_dampingDescend J (a - 1) (a + 1) hF hFp (q.map some)
      (by simpa using hq) (some j) a ⟨by linarith, by linarith⟩ x
    rw [hg (j :: q) hq]
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    exact hg q hq.le _
  · refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hC₂ hC₁) hB)).mpr fun x ↦ ?_
    rw [hg q hq]
    have hrep (z : UnitAddCircle) : ∃ s ∈ Icc (0 : ℝ) 1, (s : UnitAddCircle) = z := by
      obtain ⟨s, hs, he⟩ := AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) (a := 0) ▸ mem_univ z
      exact ⟨s, ⟨hs.1, by simpa using hs.2.le⟩, he⟩
    obtain ⟨⟨z₁, z₂⟩, y⟩ := x
    obtain ⟨s₁, hs₁, rfl⟩ := hrep z₁
    obtain ⟨s₂, hs₂, rfl⟩ := hrep z₂
    have he := (hFp.word (J := J) (q.map some)).descend_eq a (s₁, s₂) y
    rw [he, mul_assoc]
    have hmem : ((a, ((s₁, s₂), (y : Space))) : P) ∈ S := ⟨⟨le_rfl, le_rfl⟩, ⟨hs₁, hs₂⟩, by
      rw [mem_closedBall_zero_iff]
      exact (mem_sphere_zero_iff_norm.mp y.property).le⟩
    refine h₂ hF _ hmem (mul_nonneg hC₁ hB) (fun i hi ↦ ?_) (q.map some) (by simpa using hq)
    exact h₁ w hw _ hmem B hB (fun i hi ↦ hwB (s₁, s₂) (ρ y) i hi) i hi

end NLW
