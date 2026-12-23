module

public import NLW.Acoustic.OuterDampingUndamped
public import NLW.Acoustic.FiniteNonlinearLocalSolution
import NLW.Acoustic.OuterDampingAgreement
import NLW.Acoustic.OuterDampingData
import NLW.Acoustic.OuterDampingReadback
import NLW.Acoustic.OuterDampingReference
import NLW.Acoustic.OuterDampingComposition
import NLW.Acoustic.OutwardFoliationWords
import NLW.Acoustic.BaseFamilyInteriorDamping
import NLW.Acoustic.FinitePhysicalExtension
import NLW.Acoustic.BaseFamilyOuterPrincipal
import all NLW.Acoustic.OuterDampingData
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingBackground
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Agreement with the interior phase near the initial graph

Section 6.3, the uniqueness near the initial surface, and the limit `δ → 0` in Corollary 6.4. The
initial graph lies in the region where the interior phase is exact at every damping. There the array
of the interior phase satisfies the finite system, so the evolution on a cap which starts from its
trace coincides with it for a short time.

The results summarized here hold under the hypotheses of
`OuterDampingInterior.eq_base_near_start`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingStart : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A periodic field of class `C^N`, `N ≥ 1`, on the lifted slab is a path of
sections with continuous derivatives in the time and along the flows. -/
theorem exists_dampingPath (J : ℝ) {F : P → Vec} {N : ℕ} (hN : 1 ≤ N) (hF : ContDiff ℝ N F)
    (hp : DampingPeriodic F) :
    ∃ (v vt : ℝ → C(X, Vec)) (vx : L → ℝ → C(X, Vec)),
      (∀ t (θ : ℝ × ℝ) (y : UnitSphere),
        v t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, (y : Space)))) ∧
      Continuous v ∧ Continuous vt ∧ (∀ j, Continuous (vx j)) ∧ (∀ t, HasDerivAt v (vt t) t) ∧
      ∀ t j, HasDerivAt (fun r ↦ (v t).comp (finiteAcousticTangentialFlow J j r)) (vx j t) 0 := by
  have hj := fun (a D : ℝ) ↦ hasMixedJets_dampingDescend J a D hF hp
  have hc (w : List AcousticMixedLetter) (hw : w.length ≤ N) :=
    continuous_dampingDescend_word J hF hp w hw
  let v (t : ℝ) : C(X, Vec) := ⟨fun x ↦ dampingDescend (dampingAmbientWord J F []) t x,
    (hc [] (Nat.zero_le _)).comp (continuous_const.prodMk continuous_id)⟩
  let vt (t : ℝ) : C(X, Vec) := ⟨fun x ↦ dampingDescend (dampingAmbientWord J F [none]) t x,
    (hc [none] hN).comp (continuous_const.prodMk continuous_id)⟩
  let vx (j : L) (t : ℝ) : C(X, Vec) :=
    ⟨fun x ↦ dampingDescend (dampingAmbientWord J F [some j]) t x,
      (hc [some j] hN).comp (continuous_const.prodMk continuous_id)⟩
  have hvc : Continuous v :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hc [] (Nat.zero_le _))
  have hvtc : Continuous vt := ContinuousMap.continuous_of_continuous_uncurry _ (hc [none] hN)
  refine ⟨v, vt, vx, fun t θ y ↦ hp.descend_eq t θ y, hvc, hvtc,
    fun j ↦ ContinuousMap.continuous_of_continuous_uncurry _ (hc [some j] hN), fun t ↦ ?_,
    fun t j ↦ ?_⟩
  · refine hasDerivAt_section_of_pointwise hvtc (fun t x ↦ ?_) t
    have h := hj (t - 1) (t + 1) [] (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) none t
      ⟨by linarith, by linarith⟩ x
    have h₁ : HasDerivAt (fun r : ℝ ↦ r - t) 1 t := (hasDerivAt_id t).sub_const t
    have h₂ := HasDerivAt.scomp_of_eq t h h₁ (sub_self t).symm
    rw [one_smul] at h₂
    refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    change v r x = dampingDescend (dampingAmbientWord J F []) (t + 1 * (r - t)) x
    rw [one_mul, add_sub_cancel]
    rfl
  · have h := hasDerivAt_translate_of_orbit (J := J) (j := j) (u := v t) (v := vx j t)
      (fun x ↦ hj (t - 1) (t + 1) [] (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) (some j) t
        ⟨by linarith, by linarith⟩ x) 0
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using h

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ} {low high cap : ℝ} {base : ℝ → P → ℝ}

/-- Every point of the section is the image of angles and a direction. -/
theorem exists_section_lift (x : X) : ∃ (θ : ℝ × ℝ) (y : UnitSphere),
    x = (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
  exact ⟨p.1, p.2, rfl⟩

/-- A property which holds near every point of the initial section holds on the
whole section for a short time. -/
private theorem exists_time_of_eventually {Q : ℝ × X → Prop} {a D : ℝ} (haD : a < D)
    (h : ∀ x, ∀ᶠ z in 𝓝 (a, x), Q z) : ∃ t₁ ∈ Ioc a D, ∀ t ∈ Icc a t₁, ∀ x, Q (t, x) := by
  obtain ⟨η, hη, hopen⟩ : ∃ η > (0 : ℝ), ∀ q ∈ ({a} : Set ℝ) ×ˢ (univ : Set X), ∀ z,
      dist z q ≤ η → Q z := by
    refine exists_dist_le_of_eventually_nhds (isCompact_singleton.prod isCompact_univ) ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    have hta : t = a := ht
    exact hta ▸ h x
  refine ⟨min D (a + η), ⟨lt_min haD (by linarith only [hη]), min_le_left _ _⟩,
    fun t ht x ↦ hopen (a, x) ⟨rfl, mem_univ _⟩ (t, x) ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have := ht.2.trans (min_le_right _ _)
  linarith only [this]

/-- Conditions at the points of the initial section which are open there hold
for a short time. -/
private theorem exists_start_time {hgt : P → ℝ} (hhc : Continuous hgt) (hhp : DampingPeriodic hgt)
    {low high a D ε α ℓ δ c : ℝ} (hε : ε ≠ 0) (hc : 0 < c) (haD : a < D)
    {B : ℝ → C(X, FiniteAcousticBackground)} {v : ℝ → C(X, Vec)} (hB : Continuous B)
    (hv : Continuous v) (hlow : ∀ (θ : ℝ × ℝ) (y : UnitSphere), low < hgt (a, θ, (y : Space)))
    (hhigh : ∀ (θ : ℝ × ℝ) (y : UnitSphere), hgt (a, θ, (y : Space)) < high)
    (hdom : ∀ x, (B a x, v a x) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0)
    (hmass : ∀ x, ∀ s : Vec, c * (∑ i, s i ^ 2) ≤ s ⬝ᵥ (Matrix.of
      (finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 (B a x, v a x)).1 *ᵥ s)) :
    ∃ t₁ ∈ Ioc a D, ∀ t ∈ Icc a t₁, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      hgt (t, θ, (y : Space)) ∈ Ioo low high ∧
      (B t x, v t x) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 ∧
      ∀ s : Vec, c / 2 * (∑ i, s i ^ 2) ≤ s ⬝ᵥ (Matrix.of
        (finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 (B t x, v t x)).1 *ᵥ s) := by
  have hhd := hhp.continuous_descend hhc
  have hpt : Continuous fun z : ℝ × X ↦ ((B z.1 z.2, v z.1 z.2) : FiniteAcousticPoint) :=
    (ContinuousEval.continuous_eval.comp (hB.prodMap continuous_id)).prodMk
      (ContinuousEval.continuous_eval.comp (hv.prodMap continuous_id))
  have h₁ (x : X) : ∀ᶠ z : ℝ × X in 𝓝 (a, x), dampingDescend hgt z.1 z.2 ∈ Ioo low high := by
    refine hhd.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
    obtain ⟨θ, y, hx⟩ := exists_section_lift x
    have hht : dampingDescend hgt a x = hgt (a, θ, (y : Space)) := by
      rw [hx]
      exact hhp.descend_eq a θ y
    change dampingDescend hgt a x ∈ Ioo low high
    rw [hht]
    exact ⟨hlow θ y, hhigh θ y⟩
  have h₂ (x : X) : ∀ᶠ z : ℝ × X in 𝓝 (a, x),
      (B z.1 z.2, v z.1 z.2) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 :=
    hpt.continuousAt.eventually
      ((isOpen_finiteAcousticPointDomain .outgoing hε α ℓ 0).mem_nhds (hdom x))
  have h₃ (x : X) : ∀ᶠ z : ℝ × X in 𝓝 (a, x), ∀ s : Vec, c / 2 * (∑ i, s i ^ 2) ≤ s ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0
        (B z.1 z.2, v z.1 z.2)).1 *ᵥ s) := by
    have hm₀ : ∀ s : Vec, c * (∑ i, s i ^ 2) ≤ s ⬝ᵥ (Matrix.of
        (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 (B a x, v a x)).1 *ᵥ s) := by
      intro s
      rw [← (finiteAcousticPointCoefficients_damping .outgoing δ (hdom x)).1]
      exact hmass x s
    have he := eventually_finiteAcoustic_mass_half hε hc (hdom x) hm₀
    have ht : Tendsto (fun z : ℝ × X ↦ ((B z.1 z.2, v z.1 z.2) : FiniteAcousticPoint))
        (𝓝 (a, x)) (𝓝 (B a x, v a x)) := hpt.continuousAt
    exact ht.eventually he
  obtain ⟨t₁, ht₁, h⟩ := exists_time_of_eventually haD fun x ↦ (h₁ x).and ((h₂ x).and (h₃ x))
  refine ⟨t₁, ht₁, fun t ht θ y ↦ ?_⟩
  intro x
  obtain ⟨g₁, g₂, g₃⟩ := h t ht x
  have hht : dampingDescend hgt t x = hgt (t, θ, (y : Space)) := hhp.descend_eq t θ y
  refine ⟨?_, g₂, fun s ↦ ?_⟩
  · rw [← hht]
    exact g₁
  · rw [(finiteAcousticPointCoefficients_damping .outgoing δ g₂).1]
    exact g₃ s

/-- The array of a graph `U` which solves the scaled equation at damping `δ`,
as a path of sections, satisfies the point equations of the cap. -/
private theorem damping_path_equation {height U f : P → ℝ} (hh : ContDiff ℝ ∞ height)
    (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (hU : ContDiff ℝ 2 U)
    (hf : ContDiff ℝ 2 f) {δ : ℝ} (hε : ε ≠ 0) (hJ : J ≠ 0)
    (hR : nullSphereRadius (α * ℓ) = ε * J) (pole : UnitSphere) {ρ : Space → UnitSphere}
    (hρe : ∀ y : UnitSphere, (y : Space) ∈ acousticSphericalCap pole (1 / 4) → ρ y = y)
    {v vt : ℝ → C(X, Vec)} {vx : L → ℝ → C(X, Vec)}
    (hv : ∀ t (θ : ℝ × ℝ) (y : UnitSphere),
      v t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        dampingArray ε J Ω height U f (t, (θ, (ρ y : Space))))
    (hvt : ∀ t, HasDerivAt v (vt t) t)
    (hvx : ∀ t j, HasDerivAt (fun r ↦ (v t).comp (finiteAcousticTangentialFlow J j r)) (vx j t) 0)
    {s : ℝ} (θ : ℝ × ℝ) (y : UnitSphere) (hy : (y : Space) ∈ acousticSphericalCap pole (1 / 4))
    (heq : scaledAcousticGraphRhs α ℓ δ (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
      (height (s, θ, (y : Space))) y = 0) {c : ℝ} (hc : 0 < c)
    (B : FiniteAcousticBackground) (hB : B = acousticCapBackground pole y
      (acousticPhysicalTensorBackground .outgoing ε J Ω height f (s, θ, y))) :
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    (B, v s x) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 →
    (∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 (B, v s x)).1 *ᵥ z)) →
    let C := finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 (B, v s x)
    Matrix.of C.1 *ᵥ vt s x + (∑ j, Matrix.of (C.2.1 j) *ᵥ
      finiteAcousticClockDirections Ω (fun i ↦ vx i s x) j) =
      Matrix.of C.2.2.1 *ᵥ v s x + C.2.2.2 := by
  intro x hdom hmass
  let A : P → Vec := dampingArray ε J Ω height U f
  have hρy : ρ y = y := hρe y hy
  have hvA (s' : ℝ) : v s' x = A (s', (θ, (y : Space))) := by
    rw [hv, hρy]
  have hA : DifferentiableAt ℝ A (s, θ, (y : Space)) :=
    (hasFDerivAt_dampingArray (J := J) (Ω := Ω) (x := (s, θ, (y : Space))) hh
      hU.contDiffAt hf.contDiffAt).1
  have htime : vt s x = fderiv ℝ A (s, θ, (y : Space)) (1, (0, 0), 0) :=
    section_time_eq_fderiv (a := s - 1) (b := s + 1) (by linarith only)
      ⟨by linarith only, by linarith only⟩ (hvt s).hasDerivWithinAt hA
      (Eventually.of_forall fun s' ↦ (hvA s').symm)
  have hspace (i : Fin 4) : finiteAcousticClockDirections Ω (fun j ↦ vx j s x) i =
      fderiv ℝ A (s, θ, (y : Space)) (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ) := by
    refine finiteAcousticClockDirections_eq_fderiv hJ Ω (hvx s) hA ?_ i
    have hop := (isOpen_acousticSphericalCap pole (1 / 4)).mem_nhds hy
    filter_upwards [(continuous_snd.continuousAt : ContinuousAt (fun z : E ↦ z.2)
      (θ, (y : Space))).eventually hop] with z hz hzn
    have hz' : ρ z.2 = ⟨z.2, mem_sphere_zero_iff_norm.mpr hzn⟩ :=
      hρe ⟨z.2, mem_sphere_zero_iff_norm.mpr hzn⟩ hz
    rw [hv s z.1 ⟨z.2, mem_sphere_zero_iff_norm.mpr hzn⟩]
    simp only [hz']
    rfl
  dsimp only
  rw [htime, Finset.sum_congr rfl fun i _ ↦ by rw [hspace i]]
  rw [hvA s, hB] at hdom hmass ⊢
  have hm' : ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPhysicalPointCoefficients .outgoing ε α ℓ δ 0 (acousticCapBackground pole y
        (acousticPhysicalTensorBackground .outgoing ε J Ω height f (s, θ, y)),
          A (s, (θ, (y : Space)))) y).1 *ᵥ z) := by
    intro z
    rw [← finiteAcousticPointCoefficients_cap_physical]
    exact hmass z
  rw [finiteAcousticPointCoefficients_cap_physical]
  exact (damping_system_iff_scaledAcousticGraphRhs (J := J) (Ω := Ω) (δ := δ) hh hnz pole
    hU.contDiffAt hf.contDiffAt hε hR hy hc hdom hm').mpr heq

/-- Section 6.3, uniqueness near the initial graph, on one cap. The evolution in the clamped
coordinates of the cap which starts from the trace of the interior phase at damping `δ`, `0 ≤ δ ≤
cap`, is the array of this phase for a short time, on the ball of radius `1/16` about the pole. The
angular fluxes of the evolution are assumed to be at most twice the flux of `u`. -/
theorem OuterDampingInterior.eq_base_near_start {u : OuterDampingUndamped k ε α ℓ J a D Ω}
    (I : OuterDampingInterior u low high cap base) (hk : 4 ≤ k) {f : P → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfp : AcousticPhysicalPeriodic f) {δ : ℝ} (hδ : δ ∈ Icc 0 cap) (pole : UnitSphere)
    {ρ : Space → UnitSphere} (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole (1 / 2))
    (hρe : ∀ y : UnitSphere, (y : Space) ∈ acousticSphericalCap pole (1 / 4) → ρ y = y)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        dampingBackground ε J Ω u.height pole ρ f (t, (θ, (y : Space))))
    {n : ℕ} (hn : 1 ≤ n) {g : C(X, Vec)} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hG : FiniteAcousticLocalEvolution .outgoing u.eps_pos.ne' α ℓ δ 0 J Ω B a D (u.mass / 2)
      n g G V)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        dampingArray ε J Ω u.height (base δ) f (a, (θ, (ρ y : Space))))
    (hflux : ∀ t ∈ Icc a D, ∀ x : X, ∀ (i : Fin 3) (l l' : Fin 6),
      |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0
        (B t x, G [] t x)).2.1 i.succ l l'| ≤ 2 * u.flux) :
    ∃ t₁ ∈ Ioc a D, ∀ t ∈ Icc a t₁, ∀ (θ : ℝ × ℝ) (y : UnitSphere), dist y pole < 1 / 16 →
      G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        dampingArray ε J Ω u.height (base δ) f (t, (θ, (y : Space))) := by
  have hε := u.eps_pos.ne'
  have hJ : 0 < J := by linarith only [u.radius_large]
  have hrate (x : P) := (u.height_rate x).ne
  have hk₂ : (2 : ℕ∞ω) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hU : ContDiff ℝ 2 (base δ) := (I.smooth δ hδ).of_le hk₂
  let Bf : P → FiniteAcousticBackground := dampingBackground ε J Ω u.height pole ρ f
  have hBf : ContDiff ℝ ∞ Bf := contDiff_dampingBackground_infty hε u.height_smooth hrate hρ hcap hf
  have hBc : Continuous B := (finiteAcousticBackground_regular_of_ambient J B Bf hBf hB).1.continuous
  -- The array of the interior phase as a path of sections.
  let w : P → ℝ := fun x ↦ base δ x - f x
  have hw : ContDiff ℝ (2 + 2 : ℕ) w :=
    ((I.smooth δ hδ).of_le (by exact_mod_cast hk)).sub (hf.of_le (by simp))
  have hwp : AcousticPhysicalPeriodic w := fun i x ↦ by
    simp only [w, I.periodic δ hδ i x, hfp i x]
  let F : P → Vec := dampingInitial ε J Ω u.height ρ w
  have hF : ContDiff ℝ (2 : ℕ) F := contDiff_dampingInitial u.height_smooth hρ hw
  have hFp : DampingPeriodic F := dampingPeriodic_dampingInitial u.height_periodic hwp
  obtain ⟨v, vt, vx, hv, hvc, hvtc, hvxc, hvt, hvx⟩ :=
    exists_dampingPath J (by norm_num) hF hFp
  have hvA (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) :
      v t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        dampingArray ε J Ω u.height (base δ) f (t, (θ, (ρ y : Space))) :=
    (hv t θ y).trans (congrFun (dampingArray_sub ε J Ω u.height (base δ) f) _).symm
  have hga (x : X) : g x = v a x := by
    obtain ⟨θ, y, rfl⟩ := exists_section_lift x
    rw [hg, hvA]
  have haI : a ∈ Icc a D := ⟨le_rfl, u.start_lt.le⟩
  have hGa (x : X) : G [] a x = v a x := by rw [hG.1, hga]
  have hhp : DampingPeriodic u.height := fun t θ y ↦
    ⟨acousticPhysicalPeriodic_firstAngle u.height_periodic t θ.2 y θ.1,
      acousticPhysicalPeriodic_secondAngle u.height_periodic t θ.1 y θ.2⟩
  have hc : 0 < u.mass / 2 := half_pos u.mass_pos
  obtain ⟨t₁, ⟨hat₁, ht₁D⟩, hopen⟩ := exists_start_time (α := α) (ℓ := ℓ) (δ := δ)
    u.height_smooth.continuous hhp hε hc u.start_lt hBc hvc I.low_lt I.lt_high
    (fun x ↦ hGa x ▸ ((hG.2.2.2.2 a haI).2 x).1) (fun x s ↦ hGa x ▸ hG.pointMass haI x s)
  refine ⟨t₁, ⟨hat₁, ht₁D⟩, ?_⟩
  have hsub : Icc a t₁ ⊆ Icc a D := Icc_subset_Icc_right ht₁D
  intro t ht θ y₀ hy₀
  have hnear {x : X} (hx : acousticChordSq y₀ x < 1 / 256) :
      (x.2 : Space) ∈ acousticSphericalCap pole (1 / 4) := by
    refine mem_cap_quarter_of_dist ?_
    have h₁ : dist x.2 y₀ < 1 / 16 := by
      have h : ‖(x.2 : Space) - (y₀ : Space)‖ ^ 2 < 1 / 256 := hx
      rw [Subtype.dist_eq, dist_eq_norm]
      nlinarith only [h, norm_nonneg ((x.2 : Space) - (y₀ : Space))]
    have h₂ := dist_triangle x.2 y₀ pole
    linarith only [h₁, h₂, hy₀]
  have hsol : ∀ s ∈ Icc a t₁, ∀ x : X, acousticChordSq y₀ x < 1 / 256 →
      (B s x, v s x) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 ∧
        let C := finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 (B s x, v s x)
        Matrix.of C.1 *ᵥ vt s x + (∑ j, Matrix.of (C.2.1 j) *ᵥ
          finiteAcousticClockDirections Ω (fun i ↦ vx i s x) j) =
          Matrix.of C.2.2.1 *ᵥ v s x + C.2.2.2 := by
    intro s hs x hx
    have hxc := hnear hx
    obtain ⟨θ', y, rfl⟩ := exists_section_lift x
    obtain ⟨hin, hdom, hmass⟩ := hopen s hs θ' y
    exact ⟨hdom, damping_path_equation u.height_smooth hrate hU (hf.of_le (by simp)) hε hJ.ne'
      u.radius_eq pole hρe hvA hvt hvx θ' y hxc (I.equation δ hδ θ' _ hin y) (half_pos hc) _
      ((hB s θ' y).trans (dampingBackground_of_retract_eq s θ' (hρe y hxc))) hdom hmass⟩
  let x₀ : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y₀)
  have hz : acousticChordSq y₀ x₀ = 0 := by
    change ‖(y₀ : Space) - (y₀ : Space)‖ ^ 2 = 0
    rw [sub_self, norm_zero, zero_pow two_ne_zero]
  have hreach : acousticChordSq y₀ x₀ + 72 * (2 * u.flux) / (J * (u.mass / 2)) * (t - a) <
      1 / 512 := by
    rw [hz, zero_add]
    have hr := u.reach
    have hta : t - a ≤ D - a := by linarith only [ht.2, ht₁D]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hJ hc)]
    have h₁ : u.flux * (t - a) ≤ u.flux * (D - a) := mul_le_mul_of_nonneg_left hta u.flux_pos.le
    have h₂ : 0 < u.mass * J := mul_pos u.mass_pos hJ
    nlinarith only [hr, h₁, h₂]
  have huniq := (hG.shorten ht₁D).eq_on_shrinking_cap_of_section hat₁.le hc hJ
    (S₀ := 2 * u.flux) (R := 1 / 512) (R₀ := 1 / 256) (by linarith only [u.flux_pos]) (by norm_num)
    y₀ hn Bf hBf hB hvtc.continuousOn (fun j ↦ (hvxc j).continuousOn)
    (fun s _ ↦ (hvt s).hasDerivWithinAt) (fun s _ j ↦ hvx s j) hsol
    (fun s hs x _ i l l' ↦ hflux s (hsub hs) x i l l') (fun x _ ↦ hga x) t ht x₀ hreach
  rw [huniq, hvA, hρe y₀ (mem_cap_quarter_of_dist (by linarith only [hy₀]))]

end NLW
