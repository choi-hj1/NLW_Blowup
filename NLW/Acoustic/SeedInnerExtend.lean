module

public import NLW.Acoustic.SeedInnerRead
import NLW.Acoustic.OuterExactModelClose
import NLW.Acoustic.OuterExactOutgoing
import NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions on the section with values in the layer algebra

Section 4.2. A family of the algebra which comes from functions on the sphere defines, for each
value of the parameters, a smooth function on the section with angles of period one. A function
whose values over the sphere are read from a family has all its words over the sphere read from the
families of the words, because the letters are tangent to the sphere. The words are therefore
bounded by a power of the weight `1 + hi - r`, with constants independent of `ε` and of the radius.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The values over the sphere of the function `f` on the section, for the evolution parameters in
`I`, are those of the family `F`, in all charts of the parameters `i`. -/
@[expose] def SeedInnerReads (i : ι) (I : Set ℝ) (F : K → Lift → ℝ) (f : Phys → ℝ) : Prop :=
  ∀ k, A.base k = i → ∀ z ∈ A.seedInnerDom k I, ‖z.2.2‖ = 1 → f z = F k (A.seedInnerChart k z)

variable {A} {F : K → Lift → ℝ} {i : ι} {I : Set ℝ} {f : Phys → ℝ}

/-- Every point over the sphere belongs to a chart. -/
theorem exists_mem_seedInnerDom (i : ι) {r : ℝ} (hr : r ∈ I) (θ : Angles) {x : Space} (hx : x ≠ 0) :
    ∃ k, A.base k = i ∧ ((r, (θ, x)) : Phys) ∈ A.seedInnerDom k I := by
  obtain ⟨k, hk, h₁, h₂⟩ := A.cover i (sphereNormalize x)
  subst hk
  exact ⟨k, rfl, hr, hx, h₁, h₂⟩

private theorem cut_eq_zero {c : ℝ} (hc : c ≤ 0) : Real.smoothTransition c = 0 :=
  Real.smoothTransition.zero_of_nonpos hc

/-- For each value of the parameters a family of the algebra defines a smooth function on the
section with unit periods, which is read from the family for `left + 1 < r < hi - 1` and directions
of length at least `3 / 4`. -/
theorem exists_seedInner_function (hF : A.Good F) (i : ι) :
    ∃ f : Phys → ℝ, ContDiff ℝ ∞ f ∧ AcousticPhysicalPeriodic f ∧ ∀ k, A.base k = i →
      EqOn f (F k ∘ A.seedInnerChart k)
        (A.seedInnerDom k (Ioo (A.left i + 1) (A.hi - 1)) ∩ {z | 3 / 4 < ‖z.2.2‖}) := by
  obtain ⟨g, hg⟩ := hF.2
  let χ : Space → ℝ := fun x ↦ Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)
  let η : ℝ → ℝ := fun r ↦ Real.smoothTransition (2 * (r - A.left i) - 1) *
    Real.smoothTransition (2 * (A.hi - r) - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  have hη : ContDiff ℝ ∞ η := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  let f : Phys → ℝ := fun z ↦ η z.1 * χ z.2.2 * g i z.1 ((2 * Real.pi) • z.2.1) (sphereNormalize z.2.2)
  -- The value in a chart.
  have hval (k : K) (hk : A.base k = i) {z : Phys} (hz : z ∈ A.seedInnerDom k (Ioo (A.left i) A.hi)) :
      g i z.1 ((2 * Real.pi) • z.2.1) (sphereNormalize z.2.2) = F k (A.seedInnerChart k z) := by
    subst hk
    have hd : A.seedInnerChart k z ∈ A.dom k := seedInnerChart_mem (by rw [A.lo_eq]) hz
    rw [hg k hd]
    change _ = g (A.base k) z.1 ((2 * Real.pi) • z.2.1 + (A.shear / A.eps (A.base k)) •
      A.coverPosition k z.2.2 - (A.shear / A.eps (A.base k)) • A.coverPosition k z.2.2)
        (A.point k (A.seedInnerChart k z).1.2)
    rw [add_sub_cancel_right, point_seedInnerChart hz]
  have hzero {z : Phys} {c : Phys → ℝ} (hc : ContinuousAt c z) (hcz : c z < 0)
      (hf : ∀ x, c x ≤ 0 → f x = 0) : ContDiffAt ℝ ∞ f z :=
    contDiffAt_const.congr_of_eventuallyEq ((hc.eventually (gt_mem_nhds hcz)).mono fun x hx ↦ hf x (le_of_lt hx))
  refine ⟨f, contDiff_iff_contDiffAt.mpr fun z ↦ ?_, fun j z ↦ ?_, fun k hk z hz ↦ ?_⟩
  · by_cases h₁ : 2 * (z.1 - A.left i) - 1 < 0
    · refine hzero (c := fun x ↦ 2 * (x.1 - A.left i) - 1) (by fun_prop) h₁ fun x hx ↦ ?_
      change Real.smoothTransition _ * _ * _ * _ = 0
      rw [cut_eq_zero hx, zero_mul, zero_mul, zero_mul]
    by_cases h₂ : 2 * (A.hi - z.1) - 1 < 0
    · refine hzero (c := fun x ↦ 2 * (A.hi - x.1) - 1) (by fun_prop) h₂ fun x hx ↦ ?_
      change _ * Real.smoothTransition _ * _ * _ = 0
      rw [cut_eq_zero hx, mul_zero, zero_mul, zero_mul]
    by_cases hz : z.2.2 = 0
    · refine hzero (c := fun x ↦ 4 * ‖x.2.2‖ ^ 2 - 1) (by fun_prop) (by rw [hz, norm_zero]; norm_num) fun x hx ↦ ?_
      change _ * Real.smoothTransition _ * _ = 0
      rw [cut_eq_zero hx, mul_zero, zero_mul]
    have hr : z.1 ∈ Ioo (A.left i) A.hi := ⟨by linarith only [h₁], by linarith only [h₂]⟩
    obtain ⟨k, hk, hzk⟩ := exists_mem_seedInnerDom (A := A) i hr z.2.1 hz
    have he : f =ᶠ[𝓝 z] fun x ↦ η x.1 * χ x.2.2 * F k (A.seedInnerChart k x) := by
      filter_upwards [(isOpen_seedInnerDom isOpen_Ioo).mem_nhds hzk] with x hx
      change _ * _ * _ = _
      rw [hval k hk hx]
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    have hd : A.seedInnerChart k z ∈ A.dom k := seedInnerChart_mem (by rw [A.lo_eq, hk]) hzk
    exact ((hη.contDiffAt.comp z contDiffAt_fst).mul (hχ.contDiffAt.comp z contDiffAt_snd.snd)).mul
      ((hF.reg.contDiffAt hd).comp z (contDiffAt_seedInnerChart hz))
  · have hz₁ : (z + acousticPhysicalAnglePeriod j).1 = z.1 := add_zero _
    have hz₂ : (z + acousticPhysicalAnglePeriod j).2.2 = z.2.2 := add_zero _
    change η _ * χ _ * g i _ _ (sphereNormalize (z + acousticPhysicalAnglePeriod j).2.2) = η _ * χ _ * _
    rw [hz₁, hz₂]
    by_cases h₁ : 2 * (z.1 - A.left i) - 1 ≤ 0
    · change Real.smoothTransition _ * _ * _ * _ = Real.smoothTransition _ * _ * _ * _
      rw [cut_eq_zero h₁, zero_mul, zero_mul, zero_mul, zero_mul]
    by_cases h₂ : 2 * (A.hi - z.1) - 1 ≤ 0
    · change _ * Real.smoothTransition _ * _ * _ = _ * Real.smoothTransition _ * _ * _
      rw [cut_eq_zero h₂, mul_zero, zero_mul, zero_mul, zero_mul]
    by_cases hz : z.2.2 = 0
    · change _ * Real.smoothTransition _ * _ = _ * Real.smoothTransition _ * _
      rw [cut_eq_zero (by rw [hz, norm_zero]; norm_num), mul_zero, zero_mul, zero_mul]
    refine congrArg (fun t : ℝ ↦ η z.1 * χ z.2.2 * t) ?_
    have hr : z.1 ∈ Ioo (A.left i) A.hi := ⟨by linarith only [h₁], by linarith only [h₂]⟩
    obtain ⟨k, hk, hzk⟩ := exists_mem_seedInnerDom (A := A) i hr z.2.1 hz
    have hzk' : ((z.1, (z + acousticPhysicalAnglePeriod j).2.1, z.2.2) : Phys) ∈
        A.seedInnerDom k (Ioo (A.left i) A.hi) := hzk
    have hd : A.seedInnerChart k z ∈ A.dom k := seedInnerChart_mem (by rw [A.lo_eq, hk]) hzk
    refine (hval k hk hzk').trans (Eq.trans ?_ (hval k hk hzk).symm)
    have p₁ := hF.reg.per₁ k _ hd.1 (A.seedInnerChart k z).2.2 (A.seedInnerChart k z).2.1
    have p₂ := hF.reg.per₂ k _ hd.1 (A.seedInnerChart k z).2.1 (A.seedInnerChart k z).2.2
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · refine Eq.trans (congrArg (fun β ↦ F k ((A.seedInnerChart k z).1, β)) (Prod.ext ?_ ?_)) p₁
      · change 2 * Real.pi * (z.2.1.1 + 1) + _ = 2 * Real.pi * z.2.1.1 + _ + 2 * Real.pi
        ring
      · change 2 * Real.pi * (z.2.1.2 + 0) + _ = 2 * Real.pi * z.2.1.2 + _
        rw [add_zero]
    · refine Eq.trans (congrArg (fun β ↦ F k ((A.seedInnerChart k z).1, β)) (Prod.ext ?_ ?_)) p₂
      · change 2 * Real.pi * (z.2.1.1 + 0) + _ = 2 * Real.pi * z.2.1.1 + _
        rw [add_zero]
      · change 2 * Real.pi * (z.2.1.2 + 1) + _ = 2 * Real.pi * z.2.1.2 + _ + 2 * Real.pi
        ring
  · obtain ⟨hz, hn⟩ := hz
    have h₁ : η z.1 = 1 := by
      change Real.smoothTransition _ * Real.smoothTransition _ = 1
      rw [Real.smoothTransition.one_of_one_le (by linarith only [hz.1.1]),
        Real.smoothTransition.one_of_one_le (by linarith only [hz.1.2]), one_mul]
    have h₂ : χ z.2.2 = 1 := Real.smoothTransition.one_of_one_le (by
      have h₃ : (3 / 4 : ℝ) ^ 2 < ‖z.2.2‖ ^ 2 := pow_lt_pow_left₀ hn (by norm_num) two_ne_zero
      linarith only [h₃])
    change η z.1 * χ z.2.2 * _ = _
    rw [h₁, h₂, one_mul, one_mul]
    exact hval k hk ⟨⟨by linarith only [hz.1.1], by linarith only [hz.1.2]⟩, hz.2⟩

/-- The words over the sphere of a smooth function with unit periods whose values over the sphere
are read from a family of the algebra. -/
theorem SeedInnerReads.word (h : A.SeedInnerReads i I F f) (hs : ContDiff ℝ ∞ f)
    (hp : AcousticPhysicalPeriodic f) (hF : A.Good F) (hI : IsOpen I)
    (hIs : I ⊆ Ioo (A.left i + 1) (A.hi - 1)) {J : ℝ} (hJ : A.eps i * J = A.radius i) (w : List MixedLetter) :
    A.SeedInnerReads i I (A.seedInnerWord F w) (dampingAmbientWord J f w) := by
  intro k hk z hz hz₁
  obtain ⟨f₀, hs₀, hp₀, hf₀⟩ := exists_seedInner_function hF i
  have hsub : I ⊆ Ioo (A.lo k) A.hi := fun r hr ↦ by
    rw [A.lo_eq, hk]
    exact ⟨by linarith only [(hIs hr).1], by linarith only [(hIs hr).2]⟩
  let U : Set Phys := A.seedInnerDom k I ∩ {z | 3 / 4 < ‖z.2.2‖}
  have hU : IsOpen U := (isOpen_seedInnerDom hI).inter
    (isOpen_lt continuous_const (continuous_norm.comp continuous_snd.snd))
  have hfU : EqOn f₀ (F k ∘ A.seedInnerChart k) U := fun x hx ↦
    hf₀ k hk ⟨⟨hIs hx.1.1, hx.1.2⟩, hx.2⟩
  have hw₀ := seedInner_word_eq hF hU inter_subset_left hsub hfU (hk ▸ hJ) w
  have hzU : z ∈ U := ⟨hz, by change 3 / 4 < ‖z.2.2‖; rw [hz₁]; norm_num⟩
  let v : UnitSphere := ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz₁⟩
  let u : Phys → ℝ := fun x ↦ f x - f₀ x
  have hn {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ w.length g := hg.of_le (by exact_mod_cast le_top)
  have hup : DampingPeriodic u := outerExact_dampingPeriodic fun j x ↦ by
    change f _ - f₀ _ = f _ - f₀ _
    rw [hp j x, hp₀ j x]
  have hev : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (z.1, v), ∀ θ : Angles, u (p.1, (θ, (p.2 : Space))) = 0 := by
    have hc : ContinuousAt (fun p : ℝ × UnitSphere ↦ ((p.1, (z.2.1, (p.2 : Space))) : Phys)) (z.1, v) := by fun_prop
    filter_upwards [hc.eventually (hU.mem_nhds hzU)] with p hp θ
    have hpU : ((p.1, (θ, (p.2 : Space))) : Phys) ∈ U := hp
    exact sub_eq_zero.mpr ((h k hk _ hpU.1 (mem_sphere_zero_iff_norm.mp p.2.2)).trans (hfU hpU).symm)
  have h₁ := (outerExactWord_eq_zero_of_sphere (J := J) (hn (hs.sub hs₀)) hup hev w le_rfl).self_of_nhds z.2.1
  have h₂ := congrFun (dampingAmbientWord_sub J (hn hs) (hn hs₀) w le_rfl) z
  exact (sub_eq_zero.mp (h₂.symm.trans h₁)).trans (hw₀ hzU)

/-- The words over the sphere of a smooth function `f` with unit periods whose values over the
sphere, for the first variable in an open set `I`, are those of a family `F` in the chart `k`, at
the points where `F` is smooth. The family need not belong to the algebra. -/
theorem seedInner_word_of_sphere {k : K} (hs : ContDiff ℝ ∞ f) (hp : AcousticPhysicalPeriodic f) (hI : IsOpen I)
    (hF : ∀ z ∈ A.seedInnerDom k I, ContDiffAt ℝ ∞ (F k) (A.seedInnerChart k z))
    (hf : ∀ z ∈ A.seedInnerDom k I, ‖z.2.2‖ = 1 → f z = F k (A.seedInnerChart k z)) {J : ℝ}
    (hJ : A.eps (A.base k) * J = A.radius (A.base k)) (w : List MixedLetter) :
    ∀ z ∈ A.seedInnerDom k I, ‖z.2.2‖ = 1 → dampingAmbientWord J f w z = A.seedInnerWord F w k (A.seedInnerChart k z) := by
  intro z hz hz₁
  let χ : Space → ℝ := fun x ↦ Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  -- The function which is constant along the rays near the sphere.
  let f₀ : Phys → ℝ := fun x ↦ χ x.2.2 * f (x.1, (x.2.1, (sphereNormalize x.2.2 : Space)))
  have hs₀ : ContDiff ℝ ∞ f₀ := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x.2.2 = 0
    · have hc : ContinuousAt (fun x : Phys ↦ 4 * ‖x.2.2‖ ^ 2 - 1) x := by fun_prop
      have h₀ : 4 * ‖x.2.2‖ ^ 2 - 1 < 0 := by
        rw [hx, norm_zero]
        norm_num
      refine contDiffAt_const.congr_of_eventuallyEq ((hc.eventually (gt_mem_nhds h₀)).mono fun x' hx' ↦
        (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (le_of_lt hx')) _ : f₀ x' = 0))
    · have hn : ContDiffAt ℝ ∞ (fun x : Phys ↦ (sphereNormalize x.2.2 : Space)) x := by
        have h : ContDiffAt ℝ ∞ (fun x : Space ↦ ‖x‖⁻¹ • x) x.2.2 :=
          ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
        have h' : ContDiffAt ℝ ∞ (fun x : Space ↦ (sphereNormalize x : Space)) x.2.2 := by
          refine h.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ne.mem_nhds hx] with y hy
          exact coe_sphereNormalize_of_ne_zero hy
        exact ContDiffAt.comp (g := fun x : Space ↦ (sphereNormalize x : Space)) (f := fun x : Phys ↦ x.2.2) x h'
          contDiffAt_snd.snd
      exact (hχ.contDiffAt.comp x contDiffAt_snd.snd).mul
        (hs.contDiffAt.comp x (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hn)))
  have hp₀ : AcousticPhysicalPeriodic f₀ := fun j x ↦ by
    have h₁ : (x + acousticPhysicalAnglePeriod j).1 = x.1 := add_zero _
    have h₂ : (x + acousticPhysicalAnglePeriod j).2.2 = x.2.2 := add_zero _
    change χ (x + acousticPhysicalAnglePeriod j).2.2 * f ((x + acousticPhysicalAnglePeriod j).1,
      ((x + acousticPhysicalAnglePeriod j).2.1, (sphereNormalize (x + acousticPhysicalAnglePeriod j).2.2 : Space))) = _
    rw [h₁, h₂]
    refine congrArg (fun t : ℝ ↦ χ x.2.2 * t) ?_
    have h₃ := hp j (x.1, (x.2.1, (sphereNormalize x.2.2 : Space)))
    refine Eq.trans (congrArg f ?_) h₃
    exact Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)
  let U : Set Phys := A.seedInnerDom k I ∩ {z | 3 / 4 < ‖z.2.2‖}
  have hU : IsOpen U := (isOpen_seedInnerDom hI).inter
    (isOpen_lt continuous_const (continuous_norm.comp continuous_snd.snd))
  have hfU : EqOn f₀ (F k ∘ A.seedInnerChart k) U := fun x hx ↦ by
    have hx₀ : x.2.2 ≠ 0 := hx.1.2.1
    have h₂ : χ x.2.2 = 1 := Real.smoothTransition.one_of_one_le (by
      have h₃ : (3 / 4 : ℝ) ^ 2 < ‖x.2.2‖ ^ 2 := pow_lt_pow_left₀ hx.2 (by norm_num) two_ne_zero
      linarith only [h₃])
    have hv := mem_sphere_zero_iff_norm.mp (sphereNormalize x.2.2).2
    have h₄ : sphereNormalize (sphereNormalize x.2.2 : Space) = sphereNormalize x.2.2 := sphereNormalize_coe _
    have h₅ : A.seedInnerChart k (x.1, (x.2.1, (sphereNormalize x.2.2 : Space))) = A.seedInnerChart k x := by
      simp only [seedInnerChart, coverPosition, h₄]
    have h₆ : ((x.1, (x.2.1, (sphereNormalize x.2.2 : Space))) : Phys) ∈ A.seedInnerDom k I := by
      refine ⟨hx.1.1, norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero), ?_, ?_⟩
      · change _ • (sphereNormalize (sphereNormalize x.2.2 : Space) : Space) ∈ _
        rw [h₄]
        exact hx.1.2.2.1
      · change A.coverPosition k (sphereNormalize x.2.2 : Space) ∈ _
        have h₇ : A.coverPosition k (sphereNormalize x.2.2 : Space) = A.coverPosition k x.2.2 := by
          simp only [coverPosition, h₄]
        rw [h₇]
        exact hx.1.2.2.2
    change χ x.2.2 * f _ = _
    rw [h₂, one_mul, hf _ h₆ hv, h₅]
    rfl
  have hw₀ := seedInner_word_eq_of_smooth hU inter_subset_left (fun x hx ↦ hF x hx.1) hfU hJ w
  have hzU : z ∈ U := ⟨hz, by change 3 / 4 < ‖z.2.2‖; rw [hz₁]; norm_num⟩
  let v : UnitSphere := ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz₁⟩
  let u : Phys → ℝ := fun x ↦ f x - f₀ x
  have hn {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ w.length g := hg.of_le (by exact_mod_cast le_top)
  have hup : DampingPeriodic u := outerExact_dampingPeriodic fun j x ↦ by
    change f _ - f₀ _ = f _ - f₀ _
    rw [hp j x, hp₀ j x]
  have hev : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (z.1, v), ∀ θ : Angles, u (p.1, (θ, (p.2 : Space))) = 0 := by
    have hc : ContinuousAt (fun p : ℝ × UnitSphere ↦ ((p.1, (z.2.1, (p.2 : Space))) : Phys)) (z.1, v) := by fun_prop
    filter_upwards [hc.eventually (hU.mem_nhds hzU)] with p hp θ
    have hpU : ((p.1, (θ, (p.2 : Space))) : Phys) ∈ U := hp
    exact sub_eq_zero.mpr ((hf _ hpU.1 (mem_sphere_zero_iff_norm.mp p.2.2)).trans (hfU hpU).symm)
  have h₁ := (outerExactWord_eq_zero_of_sphere (J := J) (hn (hs.sub hs₀)) hup hev w le_rfl).self_of_nhds z.2.1
  have h₂ := congrFun (dampingAmbientWord_sub J (hn hs) (hn hs₀) w le_rfl) z
  exact (sub_eq_zero.mp (h₂.symm.trans h₁)).trans (hw₀ hzU)

/-- The words of a function which is read from a family of the algebra are bounded by a power of the
weight, uniformly in all parameters. -/
theorem Good.exists_seedInner_word_le (hF : A.Good F) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ (i : ι) (I : Set ℝ) (f : Phys → ℝ) (J : ℝ), A.SeedInnerReads i I F f →
      ContDiff ℝ ∞ f → AcousticPhysicalPeriodic f → IsOpen I → I ⊆ Ioo (A.left i + 1) (A.hi - 1) →
        A.eps i * J = A.radius i → ∀ w : List MixedLetter, w.length ≤ n → ∀ r ∈ I, ∀ (θ : Angles) (v : UnitSphere),
          |dampingAmbientWord J f w (r, (θ, (v : Space)))| ≤ C * (1 + A.hi - r) ^ b := by
  have h (w : List MixedLetter) := ((hF.seedInner_word w).1 0).exists_abs_le
  choose C hC b hb using h
  have hfin : {w : List MixedLetter | w.length ≤ n}.Finite := List.finite_length_le MixedLetter n
  let s := hfin.toFinset
  refine ⟨∑ w ∈ s, C w, Finset.sum_nonneg fun w _ ↦ hC w, ∑ w ∈ s, b w, ?_⟩
  intro i I f J hr hs hp hI hIs hJ w hw r hrI θ v
  have hv : (v : Space) ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp v.2).trans_ne one_ne_zero)
  obtain ⟨k, hk, hz⟩ := exists_mem_seedInnerDom (A := A) i hrI θ hv
  have hsub : I ⊆ Ioo (A.lo k) A.hi := fun r hr ↦ by
    rw [A.lo_eq, hk]
    exact ⟨by linarith only [(hIs hr).1], by linarith only [(hIs hr).2]⟩
  rw [hr.word hs hp hF hI hIs hJ w k hk _ hz (mem_sphere_zero_iff_norm.mp v.2)]
  have hd := seedInnerChart_mem hsub hz
  have h₁ : (1 : ℝ) ≤ 1 + A.hi - r := A.one_le_wt hd
  have hws : w ∈ s := hfin.mem_toFinset.mpr hw
  refine (hb w k _ hd).trans ?_
  change C w * (1 + A.hi - r) ^ b w ≤ _
  exact mul_le_mul (Finset.single_le_sum (fun w _ ↦ hC w) hws)
    (pow_le_pow_right₀ h₁ (Finset.single_le_sum (fun w _ ↦ Nat.zero_le (b w)) hws)) (by positivity)
      (Finset.sum_nonneg fun w _ ↦ hC w)

end SeedTaperAtlas

end NLW
