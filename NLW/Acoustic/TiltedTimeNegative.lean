module

public import NLW.Acoustic.TiltedTimeOrientation
public import NLW.Acoustic.TiltedTimeBase
public import NLW.Acoustic.TiltedTimeExists
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.OutwardFoliationSymbol
import all NLW.Acoustic.OutwardFoliationRadial
import all NLW.Acoustic.TiltedTimeForm
import all NLW.Acoustic.TiltedTimeOrientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The time function is spacelike for a fixed base

Section 4.1, (4.8), Section 6.2, (6.6), and Lemma 6.5. Let the base be the outer similarity graph of
a profile `G` inside the light cone below the initial graph, with time coefficient `A' = 𝒜(R)`
positive on the tilted graphs, and let it satisfy the strict graph condition up to a radius `r > 1`.
Then the principal form is negative on the differential of the time function `τ` at every point
above the initial level: on the tilted graphs by the sign identity, on the spheres near and outside
the light cone by the radial form, and in the shell between them by the common time orientation.

The statement for `τ` further assumes that the principal form is negative on
the radial covector for `σ₀ ≤ ‖y‖ ≤ r`, so that the chosen shell lies in the
spacelike radial collar, and the comparison `hout`: for `σ₀ ≤ ‖y‖` the null
height of the point lies below the graph with parameter `t₁`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "rad" => (outwardFoliationRadius (E := ℝ × ℝ))

variable {α δ : ℝ} {rate : Angles} {base : Slow → ℝ}

/-- The principal form on the radial covector is negative in the collar and
outside the light cone. -/
theorem tiltedCovectorForm_radius_neg {s e l₁ : ℝ} {z : Slow} (hα : 0 < α) (hs : 0 < s)
    (he : 0 < e) (h1 : 1 ≤ l₁)
    (hcone : OutwardFoliationCone ((fderiv ℝ base z).comp
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
        (ContinuousLinearMap.snd ℝ ℝ Space))) z.2 s e)
    (hl₁ : 1 - fderiv ℝ base z (0, z.2) ≤ l₁)
    (hz : 1 - outwardFoliationCollar α l₁ ≤ ‖z.2‖ ^ 2) :
    tiltedCovectorForm α z.2 (outwardFoliationGradient rate base z)
      (outwardFoliationGradient rate rad z) < 0 := by
  obtain ⟨hs', hm'⟩ : 1 + outwardFoliationGradient rate base z 0 ≠ 0 ∧
      outwardFoliationMass z.2 (outwardFoliationGradient rate base z) ≠ 0 :=
    ⟨(hcone.mem_admissible hs he).1.ne', (hcone.mem_admissible hs he).2.ne'⟩
  set ℓ : ST →L[ℝ] ℝ := (fderiv ℝ base z).comp
    (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
      (ContinuousLinearMap.snd ℝ ℝ Space)) with hℓ
  have hl : ℓ (0, z.2) = fderiv ℝ base z (0, z.2) := by simp [hℓ]
  have hp (i : Fin 4) : outwardFoliationGradient rate base z i =
      ℓ (spacetimeBasisDirection i) := rfl
  have hξ : outwardFoliationGradient rate rad z = Fin.cons 0 (fun k ↦ 2 * z.2 k) :=
    outwardFoliation_radius_covector z rate
  rw [hξ]
  generalize outwardFoliationGradient rate base z = P at hs' hm' hp ⊢
  have hform : fderiv ℝ (graphTrialAcousticJetMap α 0 (0, z.2)) (0, P, 0) (0, 0, fun i j ↦
      (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) i *
        (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) j) =
      tiltedCovectorForm α z.2 P (Fin.cons 0 (fun k ↦ 2 * z.2 k)) :=
    fderiv_graphTrialAcousticJetMap_covector α 0 (0, z.2) (0, P, 0) _ hs' hm'
  have h := outwardFoliation_radial_covector_le (δ := 0) hα hs he h1 ((0, z.2) : ST)
    (0, P, 0) ℓ hp hcone (hl.symm ▸ hl₁) hz
  refine lt_of_le_of_lt (hform.symm.trans_le h) (neg_neg_of_pos ?_)
  have : 0 < l₁ := zero_lt_one.trans_le h1
  positivity

/-- The symbol, the paired form and the form in the first differentials agree. -/
theorem tiltedPolarForm_eq_form {g : Slow → ℝ} {z : Slow}
    (hz : z ∈ outwardFoliationAdmissible rate base) (hbase : ContDiffAt ℝ 2 base z)
    (hg : ContDiffAt ℝ 2 g z) :
    tiltedPolarForm α δ rate base z (outwardFoliationGradient rate g z)
      (outwardFoliationGradient rate g z) = tiltedCovectorForm α z.2
        (outwardFoliationGradient rate base z) (outwardFoliationGradient rate g z) := by
  rw [← shiftedCloseGraphSymbol_eq_form (δ := δ) hz (hbase.differentiableAt (by simp))
    (hg.differentiableAt (by simp)), shiftedCloseGraphSymbol_eq_principal hz hbase hg]
  rfl

/-- The relation between the base graph and the profile inside the light cone,
below the initial graph of the slab. The profile is twice differentiable at
the points of the sphere. -/
structure TiltedTimeBaseGraph (α L s₁ : ℝ) (height : Phys → ℝ) (G : Cover → ℝ)
    (base : Slow → ℝ) : Prop where
  regular : ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), 0 < κ → κ < height (s₁, θ, (y : Space)) →
    ContDiffAt ℝ 2 G (θ, κ, (y : Space))
  graph : ∀ z : Slow, z.2 ≠ 0 → ‖z.2‖ < 1 →
    tiltedNullHeight (α * L) z.2 < height (s₁, z.1, (sphereNormalize z.2 : Space)) →
      base z = α * G (z.1, tiltedNullHeight (α * L) z.2, (sphereNormalize z.2 : Space)) +
        Real.log (1 + ‖z.2‖)

variable {height : Phys → ℝ} {G : Cover → ℝ} {ε L J s₁ μ : ℝ} {Ω : Angles}

private theorem mem_own_cap (y : UnitSphere) :
    (y : Space) ∈ acousticSphericalCap y (1 / 4) := by
  have hy : ⟪(y : Space), (y : Space)⟫_ℝ = 1 := by simp
  have ht : acousticCapTangent y (y : Space) = 0 := by
    change (y : Space) - ⟪(y : Space), (y : Space)⟫_ℝ • (y : Space) = 0
    rw [hy, one_smul, sub_self]
  refine ⟨?_, ?_⟩
  · rw [hy]
    exact one_pos
  · rw [ht, norm_zero]
    norm_num

/-- Section 4.1, (4.1), and Section 6.2: the tilted graphs are spacelike inside the light cone. The
positive lower bound `μ` of the time coefficient is the one recorded in `SeedTiltedTime`. -/
theorem SeedTiltedTime.form_neg (H : SeedTiltedTime ε α L J s₁ μ Ω height G) (hμ : 0 < μ)
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1)
    (hJ : nullSphereRadius (α * L) = ε * J) (hs₁ : s₁ ≤ 3 / 2)
    (hgr : TiltedTimeBaseGraph α L s₁ height G base) (hbase : Differentiable ℝ base) {z : Slow}
    (hz : z ∈ tiltedLevelDomain height (α * L) s₁) (hz₁ : ‖z.2‖ < 1)
    (hadm : z ∈ outwardFoliationAdmissible (ε⁻¹ • Ω) base) :
    tiltedCovectorForm α z.2 (outwardFoliationGradient (ε⁻¹ • Ω) base z)
      (outwardFoliationGradient (ε⁻¹ • Ω) (tiltedLevel height (α * L) s₁) z) < 0 := by
  have hl : 0 < α * L := mul_pos hα hL
  have hpos := tiltedNullHeight_pos hl hz₁
  have hgerm : base =ᶠ[𝓝 z] fun x ↦ α * G (x.1, tiltedNullHeight (α * L) x.2,
      (sphereNormalize x.2 : Space)) + Real.log (1 + ‖x.2‖) := by
    filter_upwards [(isOpen_tiltedLevelDomain (s₁ := s₁) H.height_smooth hl).mem_nhds hz,
      (continuous_snd.norm).continuousAt.eventually_lt continuousAt_const hz₁] with x hx hx₁
    exact hgr.graph x hx.1 hx₁ hx.2.2
  have hcap := mem_own_cap (sphereNormalize z.2)
  obtain ⟨c, hc, hsym⟩ := exists_shiftedCloseGraphSymbol_eq_neg_time (δ := 0) hε hα hL hlam hJ
    H.height_smooth H.speed hs₁ hz hgerm (hgr.regular z.1 _ _ hpos hz.2.2) hadm
      (sphereNormalize z.2) hcap
  obtain ⟨ht, he⟩ := tiltedLevel_spec H.height_smooth hs₁ hz
  have hlow := H.time_lower _ (Ioo_subset_Icc_self ht) z.1 (sphereNormalize z.2)
    (sphereNormalize z.2) hcap (by rw [he]; linarith)
  have hs := (contDiffAt_tiltedLevel H.height_smooth H.speed hl hs₁ hz).1
  rw [← shiftedCloseGraphSymbol_eq_form (δ := 0) hadm (hbase z)
    (hs.differentiableAt (by simp)), hsym]
  exact neg_neg_of_pos (mul_pos hc (hμ.trans_le hlow))

/-- Lemma 6.5: the levels of the time function above the initial level are spacelike for the fixed
base, up to the radius `r`. It is assumed that the radial form is negative for `σ₀ ≤ ‖y‖ ≤ r`
(`hrad`), so that the gluing shell lies in the collar where the spheres are spacelike, and that for
`σ₀ ≤ ‖y‖` the null height lies below the graph with parameter `t₁` (`hout`). -/
theorem SeedTiltedTime.time_form_neg (H : SeedTiltedTime ε α L J s₁ μ Ω height G) (hμ : 0 < μ)
    (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1)
    (hJ : nullSphereRadius (α * L) = ε * J)
    (hgr : TiltedTimeBaseGraph α L s₁ height G base) (hbase : ContDiff ℝ 2 base) {r : ℝ}
    (hadm : ∀ z : Slow, ‖z.2‖ ≤ r → z ∈ outwardFoliationAdmissible (ε⁻¹ • Ω) base)
    {t₀ t₀' t₁ σ₀ σ : ℝ} (h : TiltedTimeSetup height (α * L) s₁ t₀ t₀' t₁ σ₀ σ)
    (hrad : ∀ z : Slow, σ₀ ≤ ‖z.2‖ → ‖z.2‖ ≤ r → tiltedCovectorForm α z.2
      (outwardFoliationGradient (ε⁻¹ • Ω) base z) (outwardFoliationGradient (ε⁻¹ • Ω) rad z) < 0)
    (hout : ∀ z : Slow, σ₀ ≤ ‖z.2‖ →
      tiltedNullHeight (α * L) z.2 < height (t₁, z.1, (sphereNormalize z.2 : Space)))
    {z : Slow} (hz : ‖z.2‖ ≤ r)
    (ha : σ₀ ^ 2 / 2 ≤ tiltedTime height (α * L) s₁ t₀ t₀' t₁ σ₀ σ z) :
    tiltedCovectorForm α z.2 (outwardFoliationGradient (ε⁻¹ • Ω) base z)
      (outwardFoliationGradient (ε⁻¹ • Ω)
        (tiltedTime height (α * L) s₁ t₀ t₀' t₁ σ₀ σ) z) < 0 := by
  set rate : Angles := ε⁻¹ • Ω with hrate
  set τ := tiltedTime height (α * L) s₁ t₀ t₀' t₁ σ₀ σ with hτ
  set lev := tiltedLevel height (α * L) s₁ with hlev
  have hl : 0 < α * L := mul_pos hα hL
  have hσ1 : σ₀ < 1 := h.σ₀_lt.trans h.σ_lt
  have ht₁ : t₁ ∈ Ioo s₁ (3 / 2) := ⟨by linarith [h.lt₀, h.lt₁, h.lt₂], h.lt₃⟩
  rcases lt_or_ge ‖z.2‖ 1 with hz₁ | hz₁
  swap
  · -- outside the light cone
    have he := h.time_eventuallyEq (h.σ_lt.trans_le hz₁)
    have hgrad : outwardFoliationGradient rate τ z = outwardFoliationGradient rate rad z := by
      unfold outwardFoliationGradient
      rw [he.fderiv_eq]
    rw [hgrad]
    exact hrad z (hσ1.le.trans hz₁) hz
  obtain ⟨hD, hts⟩ := h.mem_of_level_le hout hz₁ ha
  have hsneg := H.form_neg hμ hε hα hL hlam hJ h.start_le hgr (hbase.differentiable (by simp)) hD
    hz₁ (hadm z hz)
  obtain ⟨-, c₁, c₂, hc₁, hc₂, hc, -, -, hc0, hd⟩ := h.time_hasFDerivAt hz₁
  have hgrad : outwardFoliationGradient rate τ z =
      c₁ • outwardFoliationGradient rate lev z + c₂ • outwardFoliationGradient rate rad z :=
    funext fun i ↦ DFunLike.congr_fun hd _
  have hτ2 : ContDiffAt ℝ 2 τ z := h.contDiff_time.contDiffAt.of_le (by simp)
  have hq2 (x : Slow) : ContDiffAt ℝ 2 rad x := contDiff_outwardFoliationRadius.contDiffAt
  have hlev2 (x : Slow) (hx : x ∈ tiltedLevelDomain height (α * L) s₁) : ContDiffAt ℝ 2 lev x :=
    (contDiffAt_tiltedLevel H.height_smooth H.speed hl h.start_le hx).1.of_le (by simp)
  rw [← tiltedPolarForm_eq_form (δ := 0) (hadm z hz) hbase.contDiffAt hτ2, hgrad,
    tiltedPolarForm_combination]
  rw [← tiltedPolarForm_eq_form (δ := 0) (hadm z hz) hbase.contDiffAt (hlev2 z hD)] at hsneg
  rcases le_or_gt ‖z.2‖ σ₀ with hσ | hσ
  · -- on the tilted graphs
    have h₀ : c₂ = 0 := hc0 (h.lt₂.le.trans hts) hσ
    rw [h₀, add_zero] at hc
    rw [h₀]
    have := mul_neg_of_pos_of_neg (pow_pos hc 2) hsneg
    linarith
  · -- in the gluing shell
    have hsphere (x : Slow) (hx : ‖x.2‖ = ‖z.2‖) : x ∈ tiltedLevelDomain height (α * L) s₁ :=
      (h.mem_and_lt ht₁ (norm_pos_iff.1 (by rw [hx]; exact h.σ₀_pos.trans hσ)) (hx.trans_lt hz₁)
        (hout x (hσ.le.trans hx.ge))).1
    have hq (x : Slow) (hx : ‖x.2‖ = ‖z.2‖) : tiltedPolarForm α 0 rate base x
        (outwardFoliationGradient rate rad x) (outwardFoliationGradient rate rad x) < 0 := by
      rw [tiltedPolarForm_eq_form (hadm x (hx.trans_le hz)) hbase.contDiffAt (hq2 x)]
      exact hrad x (hσ.le.trans hx.ge) (hx.trans_le hz)
    have hp := tiltedLevel_periodic (l := α * L) (s₁ := s₁) H.height_periodic
    have horient := tiltedPolarForm_radius_neg (α := α) (δ := 0) (g := lev)
      (h.σ₀_pos.trans hσ) hbase (fun x hx ↦ hlev2 x (hsphere x hx)) hp.1 hp.2
      (fun x hx ↦ hadm x (hx.trans_le hz))
      (fun x hx ↦ fderiv_tiltedLevel_radial_pos H.height_smooth H.speed hl h.start_le
        (hsphere x hx))
      (fun x hx ↦ by
        rw [tiltedPolarForm_eq_form (hadm x (hx.trans_le hz)) hbase.contDiffAt
          (hlev2 x (hsphere x hx))]
        exact H.form_neg hμ hε hα hL hlam hJ h.start_le hgr (hbase.differentiable (by simp))
          (hsphere x hx) (hx.trans_lt hz₁) (hadm x (hx.trans_le hz))) hq (z := z) rfl
    have hqz := hq z rfl
    have e₁ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (sq_nonneg c₁)) hsneg.le
    have e₂ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (mul_nonneg two_pos.le
      (mul_nonneg hc₁ hc₂))) horient.le
    have e₃ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (sq_nonneg c₂)) hqz.le
    rcases hc₁.eq_or_lt with h₀ | h₀
    · have h₂ : 0 < c₂ := by linarith
      have := mul_neg_of_pos_of_neg (pow_pos h₂ 2) hqz
      linarith
    · have := mul_neg_of_pos_of_neg (pow_pos h₀ 2) hsneg
      linarith

end NLW
