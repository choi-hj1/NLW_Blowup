module

public import NLW.Acoustic.OutwardFoliationCoefficients
public import NLW.Acoustic.OutwardFoliationLorentz
public import NLW.Acoustic.OutwardFoliationRadial
public import NLW.Acoustic.OutwardFoliationScalar
public import NLW.Acoustic.ShiftedCloseGraphActual

import all NLW.Acoustic.OutwardFoliationConstraint
import all NLW.Acoustic.OutwardFoliationRadial
import all NLW.Acoustic.OutwardFoliationSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forward problem for the shifted operator at the actual base

Lemma 6.5 and Theorem 3(i), continuation across the light cone. The forward problem with zero data
on a sphere in the collar at the light cone is solved for the linearization at every base satisfying
the strict graph condition on the closed target ball. The coefficients are used on a slightly larger
annulus, found by compactness, so that the representative extends regularly past the target sphere;
the equation is asserted only through it. The shifted solves of Theorem 3(i) then need only the
interior solution on a ball reaching into the collar.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TemperedDistribution LineDeriv
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology SchwartzMap LineDeriv

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

section Open

/-- A periodic open set containing a closed shell contains a larger open
annulus. -/
private theorem exists_outwardFoliation_annulus {G : Set Slow} (hG : IsOpen G)
    (h₁ : Periodic (fun z ↦ z ∈ G) ((1, 0), 0)) (h₂ : Periodic (fun z ↦ z ∈ G) ((0, 1), 0))
    {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (hsub : ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ R → z ∈ G) :
    ∃ r R' : ℝ, 0 ≤ r ∧ r < s ∧ R < R' ∧ ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R' → z ∈ G := by
  obtain ⟨d, hd, hdG⟩ := (outwardFoliation_isCompact_shell s R).exists_thickening_subset_open hG
    fun z hz ↦ hsub z hz.2.1 hz.2.2
  refine ⟨max 0 (s - d), R + d, le_max_left _ _, max_lt hs (by linarith), by linarith,
    fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨w, hw, hwz, he⟩ := outwardFoliation_reduce z
  rw [he (fun z ↦ z ∈ G) h₁ h₂]
  have hz0 : 0 < ‖z.2‖ := (le_max_left _ _).trans_lt hz₁
  have hzs : s - d < ‖z.2‖ := (le_max_right _ _).trans_lt hz₁
  let l : ℝ := max s (min R ‖z.2‖)
  have hl₁ : s ≤ l := le_max_left _ _
  have hl₂ : l ≤ R := max_le hsR (min_le_left _ _)
  have hld : |‖z.2‖ - l| < d := by
    rw [abs_lt]
    rcases le_total R ‖z.2‖ with h | h
    · have : l = R := by simp only [l, min_eq_left h, max_eq_right hsR]
      constructor <;> linarith
    · rcases le_total s ‖z.2‖ with h' | h'
      · have : l = ‖z.2‖ := by simp only [l, min_eq_right h, max_eq_right h']
        constructor <;> linarith
      · have : l = s := by simp only [l, min_eq_right h, max_eq_left h']
        constructor <;> linarith
  refine hdG (mem_thickening_iff.mpr ⟨(w.1, (l * ‖z.2‖⁻¹) • z.2), ⟨hw.1, ?_⟩, ?_⟩)
  · have hn : ‖(l * ‖z.2‖⁻¹) • z.2‖ = l := by
      rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ hz0.ne', mul_one,
        Real.norm_of_nonneg (hs.le.trans hl₁)]
    change s ≤ ‖(l * ‖z.2‖⁻¹) • z.2‖ ∧ ‖(l * ‖z.2‖⁻¹) • z.2‖ ≤ R
    rw [hn]
    exact ⟨hl₁, hl₂⟩
  · have hv : w.2 - (l * ‖z.2‖⁻¹) • z.2 = ((‖z.2‖ - l) * ‖z.2‖⁻¹) • z.2 := by
      rw [hwz, sub_mul, mul_inv_cancel₀ hz0.ne', sub_smul, one_smul]
    rw [Prod.dist_eq, dist_self, max_lt_iff, dist_eq_norm]
    refine ⟨hd, ?_⟩
    change ‖w.2 - (l * ‖z.2‖⁻¹) • z.2‖ < d
    rwa [hv, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ hz0.ne',
      mul_one, Real.norm_eq_abs]

private theorem isOpen_outwardFoliationAdmissible {rate : Angles} {base : Slow → ℝ}
    (hbase : ContDiff ℝ 1 base) : IsOpen (outwardFoliationAdmissible rate base) := by
  have hp (i : Fin 4) : Continuous fun z ↦ outwardFoliationGradient rate base z i :=
    (hbase.continuous_fderiv (by simp)).clm_apply continuous_const
  have hy (j : Fin 3) : Continuous fun z : Slow ↦ z.2 j := by fun_prop
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  have hm : ContinuousAt (fun z : Slow ↦
      outwardFoliationMass z.2 (outwardFoliationGradient rate base z)) z := by
    simp only [outwardFoliationMass_eq]
    refine ContinuousAt.div (Continuous.continuousAt ?_) (Continuous.continuousAt ?_)
      (pow_ne_zero 2 hz.1.ne')
    · exact ((continuous_const.sub (continuous_finsetSum _ fun j _ ↦ (hy j).mul (hp _))).pow 2).sub
        (continuous_finsetSum _ fun j _ ↦ (hp _).pow 2)
    · exact (continuous_const.add (hp 0)).pow 2
  filter_upwards [(continuous_const.add (hp 0)).continuousAt.eventually_const_lt hz.1,
    hm.eventually_const_lt hz.2] with x h₁ h₂
  exact ⟨h₁, h₂⟩

end Open

/-- Lemma 6.5 and Theorem 3(i), continuation across the light cone. At a base of class `C^(k+2)`
with positive slope and timelike gradient on the closed target ball, the forward problem with zero
data on the sphere `‖y‖² = a` is solvable as soon as the spheres beyond it are spacelike. -/
theorem shiftedCloseGraphForwardSolve_outwardFoliationRadius {α δ γ : ℝ} {rate : Angles}
    {base : Slow → ℝ} {r₀ a R μ₀ : ℝ} {k m : ℕ} (hμ₀ : 0 < μ₀) (hr₀ : 0 ≤ r₀)
    (hr₀a : r₀ ^ 2 < a) (hR : 0 ≤ R) (haR : a ≤ R ^ 2) (hk : 7 ≤ k) (hmk : m + 5 ≤ k)
    (hbase : ContDiff ℝ (k + 2 : ℕ) base) (hbase₁ : Periodic base ((1, 0), 0))
    (hbase₂ : Periodic base ((0, 1), 0))
    (hadm : ∀ z : Slow, ‖z.2‖ ≤ R → z ∈ outwardFoliationAdmissible rate base) :
    ShiftedCloseGraphForwardSolve α δ γ rate base outwardFoliationRadius r₀ a R μ₀ k m := by
  intro hspace g hg hg₁ hg₂ hg0
  have ha0 : 0 < a := (sq_nonneg r₀).trans_lt hr₀a
  set t₀ : ℝ := √a with ht₀
  have ht₀a : t₀ ^ 2 = a := Real.sq_sqrt ha0.le
  have ht₀0 : 0 < t₀ := Real.sqrt_pos.mpr ha0
  have hr₀t : r₀ < t₀ := lt_of_pow_lt_pow_left₀ 2 ht₀0.le (by rwa [ht₀a])
  have ht₀R : t₀ ≤ R := le_of_sq_le_sq (by rwa [ht₀a]) hR
  have hbase2 : ContDiff ℝ 2 base := hbase.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  have hbase1 : ContDiff ℝ 1 base := hbase2.of_le (by norm_num)
  let A := outwardFoliationPrincipal α δ rate base
  let N (z : Slow) : ℝ := ∑ i, ∑ j, A i j z * outwardFoliationNormal z.2 i *
    outwardFoliationNormal z.2 j
  let Adm := outwardFoliationAdmissible rate base
  let G : Set Slow := {z | z ∈ Adm ∧ z.2 ≠ 0 ∧ N z < 0}
  have hAdm : IsOpen Adm := isOpen_outwardFoliationAdmissible hbase1
  have hcoeff {z : Slow} (hz : z ∈ Adm) := contDiffAt_outwardFoliation_coefficients (α := α)
    (δ := δ) (γ := γ) (k := k) hz hbase.contDiffAt
  have hNc {z : Slow} (hz : z ∈ Adm) (hz0 : z.2 ≠ 0) : ContinuousAt N z := by
    have hn (i : Fin 4) : ContinuousAt (fun z : Slow ↦ outwardFoliationNormal z.2 i) z := by
      have h : ContinuousAt (fun z : Slow ↦ ‖z.2‖⁻¹ • z.2) z :=
        (continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr hz0)).smul continuousAt_snd
      exact h.inner continuousAt_const
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((((hcoeff hz).1 i j).continuousAt).mul (hn i)).mul (hn j)
  have hG : IsOpen G := isOpen_iff_mem_nhds.mpr fun z hz ↦ by
    filter_upwards [hAdm.mem_nhds hz.1,
      (isOpen_ne.preimage continuous_snd).mem_nhds hz.2.1,
      (hNc hz.1 hz.2.1).eventually_lt_const hz.2.2] with x h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  have hGper {d : Angles} (hd : Periodic base (d, 0)) :
      Periodic (fun z ↦ z ∈ G) (d, 0) := fun z ↦ by
    have h₁ : (z + (d, 0) ∈ Adm) = (z ∈ Adm) := by
      simp only [Adm, outwardFoliationAdmissible, mem_ofPred_eq,
        periodic_outwardFoliationGradient hd z, Prod.snd_add, add_zero]
    have h₂ : N (z + (d, 0)) = N z := by
      simp only [N, A, (periodic_outwardFoliation_coefficients (γ := γ) hd).1 _ _ z, Prod.snd_add,
        add_zero]
    change (z + (d, 0) ∈ Adm ∧ (z + (d, 0)).2 ≠ 0 ∧ N (z + (d, 0)) < 0) =
      (z ∈ Adm ∧ z.2 ≠ 0 ∧ N z < 0)
    rw [h₁, h₂, Prod.snd_add, add_zero]
  have hGshell (z : Slow) (hz₁ : t₀ ≤ ‖z.2‖) (hz₂ : ‖z.2‖ ≤ R) : z ∈ G := by
    have hz0 : 0 < ‖z.2‖ := ht₀0.trans_le hz₁
    have hzA := hadm z hz₂
    refine ⟨hzA, norm_pos_iff.mp hz0, ?_⟩
    have hs := (hspace z (hr₀t.trans_le hz₁) hz₂ (by
      rw [← ht₀a]
      exact pow_le_pow_left₀ ht₀0.le hz₁ 2)).2
    rw [shiftedCloseGraphSymbol_eq_principal hzA hbase2.contDiffAt
      (contDiff_outwardFoliationRadius (n := 2)).contDiffAt] at hs
    have hgrad (i : Fin 4) : outwardFoliationGradient rate outwardFoliationRadius z i =
        2 * ‖z.2‖ * outwardFoliationNormal z.2 i := by
      rw [outwardFoliationGradient, fderiv_outwardFoliationRadius, outwardFoliationNormal,
        real_inner_smul_left]
      change 2 * ⟪z.2, (spacetimeBasisDirection i).2⟫_ℝ = _
      field_simp
    have he : ∑ i, ∑ j, outwardFoliationPrincipal α δ rate base i j z *
        outwardFoliationGradient rate outwardFoliationRadius z i *
          outwardFoliationGradient rate outwardFoliationRadius z j = (2 * ‖z.2‖) ^ 2 * N z := by
      simp only [hgrad, N, A, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [he] at hs
    by_contra h
    have : 0 ≤ (2 * ‖z.2‖) ^ 2 * N z := mul_nonneg (sq_nonneg _) (not_lt.mp h)
    linarith
  obtain ⟨r, R'', hr, hrt, hRR, hann⟩ := exists_outwardFoliation_annulus hG (hGper hbase₁)
    (hGper hbase₂) ht₀0 ht₀R hGshell
  obtain ⟨t₁, hRt, htR⟩ := exists_between hRR
  -- the source vanishes on the closed ball
  have hsource (z : Slow) (hz : ‖z.2‖ ≤ t₀) : g z = 0 := by
    have hlt (x : Slow) (hx : ‖x.2‖ < t₀) : g x = 0 := hg0 x (by
      rw [← ht₀a]
      exact pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero)
    have hc : Continuous fun s : ℝ ↦ g (z.1, s • z.2) := hg.continuous.comp (by fun_prop)
    have h₁ : Tendsto (fun s : ℝ ↦ g (z.1, s • z.2)) (𝓝[<] 1) (𝓝 (g z)) := by
      have h := hc.tendsto 1
      simp only [one_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq h₁ (tendsto_const_nhds (x := (0 : ℝ))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)]
      with s hs1 hs0
    have hs1' : s < 1 := hs1
    have hs0' : 0 < s := hs0
    refine hlt _ ?_
    change ‖s • z.2‖ < t₀
    rw [norm_smul, Real.norm_of_nonneg hs0'.le]
    nlinarith [norm_nonneg z.2]
  have hannA {z : Slow} (hz : z ∈ {z : Slow | r < ‖z.2‖ ∧ ‖z.2‖ < R''}) : z ∈ G :=
    hann z hz.1 hz.2
  obtain ⟨h, hreg, hzero, hper, heq⟩ := exists_outwardFoliation_scalar (rate := rate) (a := A)
    (b := outwardFoliationDrift α δ γ rate base) (c := outwardFoliationPotential α δ γ rate base)
    (g := g) (k := k) hk hr hrt (ht₀R.trans_lt hRt) htR
    (fun i j z hz ↦ ((hcoeff (hannA hz).1).1 i j).contDiffWithinAt)
    (fun i z hz ↦ ((hcoeff (hannA hz).1).2.1 i).contDiffWithinAt)
    (fun z hz ↦ (hcoeff (hannA hz).1).2.2.contDiffWithinAt) hg.contDiffOn
    (fun d hd ↦ by
      rcases hd with rfl | rfl
      · obtain ⟨p₁, p₂, p₃⟩ := periodic_outwardFoliation_coefficients (α := α) (δ := δ) (γ := γ)
          (rate := rate) hbase₁
        exact ⟨p₁, p₂, p₃, hg₁⟩
      · obtain ⟨p₁, p₂, p₃⟩ := periodic_outwardFoliation_coefficients (α := α) (δ := δ) (γ := γ)
          (rate := rate) hbase₂
        exact ⟨p₁, p₂, p₃, hg₂⟩)
    (fun z i j ↦ outwardFoliationPrincipal_symm i j z)
    (fun z hz₁ hz₂ ↦ (hann z hz₁ hz₂).2.2)
    (fun z hz₁ hz₂ w hw ↦ by
      have hzG := hann z hz₁ hz₂
      obtain ⟨K, hK⟩ := exists_outwardFoliationPrincipal_quadratic α δ rate base z
      exact outwardFoliation_energy_pos hzG.1.1 hzG.1.2
        (A := fun i j ↦ A i j z) (fun i j ↦ outwardFoliationPrincipal_symm i j z) hK hzG.2.2 hw)
    hsource
  have hin (z : Slow) (hz : outwardFoliationRadius z < a) : ‖z.2‖ < t₀ :=
    lt_of_pow_lt_pow_left₀ 2 ht₀0.le (by rwa [ht₀a])
  refine ⟨t₁, hRt, h, (hreg m hmk).mono fun z hz ↦ ⟨hr₀.trans_lt hz.1, hz.2⟩,
    hper _ (by simp), hper _ (by simp), fun z hz ↦ hzero z (hin z hz).le, fun z hz₁ hz₂ ↦ ?_⟩
  rcases lt_or_ge ‖z.2‖ t₀ with hz | hz
  · rw [hsource z hz.le]
    refine shiftedCloseGraphOperator_eq_zero ?_
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz] with x hx
    exact hzero x (le_of_lt hx)
  · have hzΩ : z ∈ {z : Slow | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁} := ⟨ht₀0.trans_le hz, hz₂.trans_lt hRt⟩
    have hopen : IsOpen {z : Slow | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁} :=
      (isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    have hh : ContDiffAt ℝ 2 h z := (hreg 2 (by omega)).contDiffAt (hopen.mem_nhds hzΩ)
    rw [shiftedCloseGraphOperator_eq_coefficients (hadm z hz₂) hbase2.contDiffAt hh]
    exact heq z hz (hz₂.trans_lt hRt)

/-- The strict graph condition of `GraphJoinBaseInputs` gives admissible jets
on the closed target ball. -/
theorem GraphJoinBaseInputs.mem_outwardFoliationAdmissible {p : ℕ} {rate : Angles}
    {L₁ L₂ δ R ε : ℝ} {base : Slow → ℝ} (h : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
    (z : Slow) (hz : ‖z.2‖ ≤ R) : z ∈ outwardFoliationAdmissible rate base := by
  have hc := h.outwardFoliationCone z hz
  have hr := hc.radicand_pos h.2.2.2.2.1
  set ℓ : ST →L[ℝ] ℝ := (fderiv ℝ base z).comp
    (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
      (ContinuousLinearMap.snd ℝ ℝ Space)) with hℓ
  have hp (i : Fin 4) : outwardFoliationGradient rate base z i =
      ℓ (spacetimeBasisDirection i) := rfl
  have hs : 0 < 1 + outwardFoliationGradient rate base z 0 := by
    rw [hp, spacetimeBasisDirection_zero]
    linarith [hc.1]
  refine ⟨hs, ?_⟩
  rw [outwardFoliationMass_eq]
  refine div_pos ?_ (pow_pos hs 2)
  simp only [hp, outwardFoliation_sum_apply]
  exact hr.2

/-- Section 6.5, Theorem 3(i): for the actual base the spheres `‖y‖² ≥ 1 - η` are uniformly
spacelike up to the target sphere, and the forward problem from each of them is solvable at every
shift. The width `η` depends on the base. -/
theorem GraphJoinBaseInputs.exists_shiftedCloseGraphForwardSolve {p : ℕ} (hp : 1 < p)
    {rate : Angles} {δ R ε : ℝ} {base : Slow → ℝ}
    (h : GraphJoinBaseInputs p rate 1 1 δ R ε base) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ μ₀ > (0 : ℝ), ∀ a r₀, 1 - η ≤ a → a ≤ R ^ 2 → 0 ≤ r₀ → r₀ ^ 2 < a →
      ShiftedCloseGraphSpacelike (2 / ((p : ℝ) - 1)) δ rate base outwardFoliationRadius
        r₀ a R μ₀ ∧
      ∀ (γ : ℝ) (k m : ℕ), 7 ≤ k → m + 5 ≤ k → k ≤ trialWaveBallOrder 2 + 1 →
        ShiftedCloseGraphForwardSolve (2 / ((p : ℝ) - 1)) δ γ rate base outwardFoliationRadius
          r₀ a R μ₀ k m := by
  obtain ⟨η, hη, μ₀, hμ₀, hs⟩ := h.exists_shiftedCloseGraphSpacelike hp
  refine ⟨η, hη, μ₀, hμ₀, fun a r₀ ha haR hr₀ hr₀a ↦ ⟨hs a ha r₀, fun γ k m hk hmk hkb ↦ ?_⟩⟩
  have hper := h.2.2.2.2.2.2.1
  exact shiftedCloseGraphForwardSolve_outwardFoliationRadius hμ₀ hr₀ hr₀a
    (zero_lt_one.trans h.one_lt_radius).le haR hk hmk
    (h.2.2.2.2.2.1.of_le (by exact_mod_cast (show k + 2 ≤ trialWaveBallOrder 2 + 3 by omega)))
    (hper _ (by simp)) (hper _ (by simp)) h.mem_outwardFoliationAdmissible

/-- Section 6.5, Theorem 3(i), with unit angle periods. Shifted solves for a base satisfying
`GraphJoinBaseInputs`, from the selected periodic solver `G` and its Sobolev words alone. It
suffices that the radius `ρ` of the hyperboloidal ball on which the solver is regular exceeds a
bound depending on the base, because then the initial sphere of the continuation lies in the collar
at the light cone where the spheres are spacelike. The periodic cell radius equals `ρ`, so the
cutoff is identically one on the solver cell. No continuation hypothesis remains. -/
theorem GraphJoinBaseInputs.exists_shiftedSolves_of_interior {p : ℕ}
    (hp : conditionalBlowupThreshold ≤ p) {R δ εb : ℝ} (rate : Angles) (base : Slow → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (hbase : GraphJoinBaseInputs p rate 1 1 δ R εb base) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ R₀ : ℝ, ρ₀ < ρ → ρ = R₀ →
    let g₀ := hyperboloidBaseGraph base
    let m := fun n : Order ↦ trialPhaseBallOrder (n.val - 1)
    let dirs := shiftedPeriodicEnergyDirection rate e
    let W : Set Slow := univ ×ˢ ball (0 : Space) ρ
    let U := conditionalBlowupSlowEquiv ⁻¹' W
    let periods : Set Slow := (fun t : Angles ↦ (t, (0 : Space))) '' {(1, 0), (0, 1)}
    let src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀) :=
      fun _ b ↦ shiftedCloseSource R₀ (shiftedOrderChartWeightedSource rate e g₀ b)
    let A : Order → PeriodicEnergyCoefficients Index R₀ :=
      fun n i j ↦ (hbase.memLp_shiftedCloseGraphArray e ρ R₀ n i j).toLp _
    ∀ (G : Order → Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ]
        (periodicDirichletEnergy dirs R₀ : Type _))
      (_hG : ∀ n s v, periodicEnergyForm dirs R₀ (A n) (G n s) v =
        periodicEnergySourceTest dirs R₀ s v)
      (_hwords : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ x ∈ U, ∃ (V : Set Coord) (v : Lp ℂ 2 volume)
          (basis : OrthonormalBasis (Fin 5) ℝ Coord)
          (D : Option (Fin 4) → Coord) (idx : Fin 5 → Option (Fin 4)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          v =ᵐ[volume.restrict V] (fun y ↦
            (((G n (src n b)).val none) (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ w, w.length ≤ m n + 11 →
            MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ)))),
      GraphJoinShiftedSolves p rate 1 1 δ R base := by
  have hp1 : 1 < p :=
    lt_of_lt_of_le (by decide : 1 < 7) (seven_le_conditionalBlowupThreshold.trans hp)
  obtain ⟨η, hη, μ₀, hμ₀, hfor⟩ := hbase.exists_shiftedCloseGraphForwardSolve hp1
  have hR1 : 1 < R := hbase.one_lt_radius
  set c : ℝ := √(1 - η) with hc
  have hc2 : c ^ 2 = 1 - η := Real.sq_sqrt (by linarith [hη.2])
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith [hη.2])
  have hc1 : c < 1 := by nlinarith [hη.1]
  obtain ⟨r₁, hr₁, hr₁1⟩ := exists_between hc1
  obtain ⟨S', hS', hS'1⟩ := exists_between hr₁1
  obtain ⟨S, hS, hS1⟩ := exists_between hS'1
  have hr₁0 : 0 < r₁ := hc0.trans hr₁
  have hS'0 : 0 < S' := hr₁0.trans hS'
  have hS0 : 0 < S := hS'0.trans hS
  obtain ⟨a, ha₁, ha₂⟩ := exists_between (pow_lt_pow_left₀ hS' hr₁0.le two_ne_zero)
  obtain ⟨a', haa, ha'⟩ := exists_between ha₂
  have hca : c ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ hr₁ hc0.le two_ne_zero
  have haR : a ≤ R ^ 2 := by nlinarith
  obtain ⟨hspace, hsolve⟩ := hfor a 0 (by linarith) haR le_rfl (by nlinarith)
  refine ⟨S / √(1 - S ^ 2), div_pos hS0 (Real.sqrt_pos.mpr (by nlinarith)), fun ρ R₀ hρ hρR₀ ↦ ?_⟩
  intro g₀ m dirs W U periods src A G hG hwords
  refine graphJoinShiftedSolves_of_baseInputs_graph hp rate base outwardFoliationRadius e hbase
    hr₁0 hr₁0 hS' hS hS1 hρ hρR₀.le haa contDiff_outwardFoliationRadius
    (periodic_outwardFoliationRadius _) (periodic_outwardFoliationRadius _)
    (fun z hz ↦ outwardFoliationRadius_lt ha₁ hz)
    (fun z hz ↦ lt_outwardFoliationRadius hS'0.le ha' hz) hspace G hG hwords fun n ↦ ?_
  have hn := n.property
  refine hsolve _ _ _ ?_ le_rfl ?_
  · change 7 ≤ trialPhaseBallOrder (n.val - 1) + 5
    unfold trialPhaseBallOrder trialWaveBallOrder
    omega
  · change trialPhaseBallOrder (n.val - 1) + 5 ≤ trialWaveBallOrder 2 + 1
    unfold trialPhaseBallOrder trialWaveBallOrder
    omega

end NLW
