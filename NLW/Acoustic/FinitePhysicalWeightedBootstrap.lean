module

public import NLW.Acoustic.FinitePhysicalDiskEnergy
public import NLW.Angular.OutgoingLowEnergy
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FinitePhysicalVelocityContinuity

/-! # Homogeneous bulk estimate at order zero for the finite physical evolution

On a compact admissible tube, a first spatial word bound suffices to bound
all coefficient derivatives in the undifferentiated energy. The comparison
residual enters separately as squared forcing, not as an energy allowance.
The constants are uniform in the terminal time at fixed physical parameters.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "μ" => outerTransverseMeasure
local notation "flow" => finiteAcousticTangentialFlow

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem exists_finite_velocity_bound {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    {F : FiniteAcousticPoint → GeneratorCoefficients} (hF : ContDiff ℝ 1 F)
    (L : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ U ≥ (0 : ℝ), ∀ p ∈ K, ∀ (d : Letter → Vec) (v : Vec),
      (∀ j, ‖d j‖ ≤ L) →
      (∀ z : Vec, c * (∑ i, z i ^ 2) ≤ finiteAcousticDiskDensity (F p).1 z) →
      Matrix.of (F p).1 *ᵥ v + (∑ j, Matrix.of ((F p).2.1 j) *ᵥ d j) =
        Matrix.of (F p).2.2.1 *ᵥ p.2 + (F p).2.2.2 → ‖v‖ ≤ U := by
  let R (q : FiniteAcousticPoint × (Letter → Vec)) := point_residual F (q.1, 0, q.2)
  have hR : Continuous R := (contDiff_point_residual hF).continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  obtain ⟨A, hA⟩ := (hK.prod (isCompact_closedBall (0 : Letter → Vec) L)).bddAbove_image hR.norm.continuousOn
  refine ⟨6 * max 0 A / c, by positivity, ?_⟩
  intro p hp d v hd hm he
  have hdb : d ∈ closedBall (0 : Letter → Vec) L := by
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg (d (Sum.inr 0))).trans (hd _))).mpr hd
  have hRv : Matrix.of (F p).1 *ᵥ v = R (p, d) := by
    simpa only [R, point_residual, Matrix.mulVec_zero, zero_add] using eq_sub_iff_add_eq.mpr he
  exact (norm_le_finiteAcoustic_mulVec_of_coercive hc hm hRv).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((hA (mem_image_of_mem _ (show (p,d) ∈ K ×ˢ closedBall 0 L from ⟨hp,hdb⟩))).trans
        (le_max_right _ _)) (by norm_num)) hc.le)

private theorem exists_finite_bulk_bound {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    {F : FiniteAcousticPoint → GeneratorCoefficients} (hF : ContDiff ℝ 1 F) (H : ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ p ∈ K, ∀ (dt : FiniteAcousticPoint) (dx : Letter → FiniteAcousticPoint),
      ‖dt‖ ≤ H → (∀ j, ‖dx j‖ ≤ H) → ∀ z : Vec,
      finiteAcousticDiskDensity (fderiv ℝ (fun q => (F q).1) p dt) z +
        (∑ j, finiteAcousticDiskDensity (fderiv ℝ (fun q => (F q).2.1 j) p (dx j)) z) +
        2 * finiteAcousticDiskDensity (F p).2.2.1 z ≤ M * ∑ i, z i ^ 2 := by
  let : NormedAddCommGroup FiniteAcousticPoint := inferInstance
  let : ProperSpace FiniteAcousticPoint := inferInstance
  let A (q : FiniteAcousticPoint × FiniteAcousticPoint) :=
    (fderiv ℝ (fun p => (F p).1) q.1 q.2,
      fun j : Letter => fderiv ℝ (fun p => (F p).2.1 j) q.1 q.2, (F q.1).2.2.1)
  have hA : Continuous A := by
    apply Continuous.prodMk
    · exact (hF.fst.continuous_fderiv one_ne_zero |>.comp continuous_fst).clm_apply continuous_snd
    apply Continuous.prodMk
    · exact continuous_pi fun j =>
        ((((contDiff_pi.mp hF.snd.fst j).continuous_fderiv one_ne_zero).comp
          continuous_fst).clm_apply continuous_snd)
    · exact hF.snd.snd.fst.continuous.comp continuous_fst
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall (0 : FiniteAcousticPoint) H)).bddAbove_image
    hA.norm.continuousOn
  refine ⟨288 * max 0 M, by positivity, ?_⟩
  intro p hp dt dx ht hx z
  have hnorm (d : FiniteAcousticPoint) (hd : ‖d‖ ≤ H) : ‖A (p,d)‖ ≤ max 0 M :=
    (hM (mem_image_of_mem _ (show (p,d) ∈ K ×ˢ closedBall 0 H from
      ⟨hp, by rwa [mem_closedBall, dist_zero_right]⟩))).trans (le_max_right _ _)
  let Q := ∑ i, z i ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (B : Mat) (hB : ‖B‖ ≤ max 0 M) : finiteAcousticDiskDensity B z ≤ 36 * max 0 M * Q :=
    (disk_density_le_norm B z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (by norm_num)) hQ)
  have h₁ := hb (A (p,dt)).1 ((norm_fst_le _).trans (hnorm dt ht))
  have h₂ := Finset.sum_le_sum (s := (Finset.univ : Finset Letter)) fun j _ =>
    hb ((A (p,dx j)).2.1 j) (((norm_le_pi_norm _ j).trans ((norm_fst_le _).trans (norm_snd_le _))).trans
      (hnorm (dx j) (hx j)))
  have h₃ := hb (A (p,dt)).2.2 (((norm_snd_le _).trans (norm_snd_le _)).trans (hnorm dt ht))
  have h₂' : _ ≤ 5 * (36 * max 0 M * Q) := h₂.trans_eq (by simp)
  change _ + _ + _ ≤ _ * Q
  dsimp only [A] at h₁ h₂' h₃
  linarith only [h₁, h₂', h₃]

/-- The finite physical source is the comparison residual; changing the
perturbation changes the principal and reaction coefficients but not the source. -/
theorem finiteAcousticPointCoefficients_source_eq_zero_state
    (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) :
    (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.2.2 =
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p.1, 0)).2.2.2 := by
  unfold finiteAcousticPointCoefficients
  dsimp only

private theorem dot_work_le (c : ℝ) (hc : 0 < c) (z f : Vec) :
    2 * (z ⬝ᵥ f) ≤ c * (∑ i, z i ^ 2) + (∑ i, f i ^ 2) / c := by
  rw [dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : 2 * (z i * f i) - c * z i ^ 2 ≤ f i ^ 2 / c := (le_div_iff₀ hc).2
    (by nlinarith only [sq_nonneg (c * z i - f i)])
  linarith only [h]

/-- Section 4.4, Domains: on every prefix of a fixed slab, the undifferentiated physical mass energy
with a moving cutoff has a homogeneous bulk bound. Only the squared comparison residual is
integrated as forcing. A sufficient inward speed and the rate are chosen before the terminal time
and the solution. Neither bound is asserted uniform as `ε` tends to zero. -/
theorem exists_finiteAcoustic_cutoff_zeroWord_energy_bound
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    (a D₀ L : ℝ) {c : ℝ} (hc : 0 < c) {K : Set FiniteAcousticPoint}
    (hK : IsCompact K) (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a D₀))
    (hBx : ∀ t ∈ Icc a D₀, ∀ j s x,
      HasDerivAt (fun r ↦ B t (flow J j r x)) (Bx j t (flow J j s x)) s)
    (height : C(X, ℝ)) (hx : Letter → C(X, ℝ))
    (hflow : ∀ j s x, HasDerivAt (fun r => height (flow J j r x)) (hx j (flow J j s x)) s) :
    ∃ speed ≥ (0 : ℝ), ∃ rate ≥ (0 : ℝ), ∀ {b : ℝ}, a ≤ b → b ≤ D₀ → ∀ {k : ℕ}, 1 ≤ k →
    ∀ {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)},
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V →
    (∀ t ∈ Icc a b, ∀ x, (B t x, G [] t x) ∈ K) →
    (∀ t ∈ Icc a b, ∀ j : Letter, ‖G [j] t‖ ≤ L) →
    ∀ {Hcut : ℝ → ℝ}, ContDiff ℝ 1 Hcut → (∀ t ∈ Ioo a b, speed ≤ deriv Hcut t) → ∀ n : ℕ,
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    let χ := finiteAcousticDiskCutoff n Hcut height
    let E (t : ℝ) := ∫ x, χ t x * finiteAcousticDiskDensity ((C t).1 x) (G [] t x) ∂μ
    let S (t : ℝ) := ∫ x, χ t x * ((∑ i,
      ((finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, 0)).2.2.2 i) ^ 2) / c) ∂μ
    ContinuousOn E (Icc a b) ∧ ContinuousOn S (Icc a b) ∧
    (∀ t ∈ Ioo a b, HasDerivAt E (deriv E t) t ∧ deriv E t ≤ rate * E t + S t) ∧
    ∀ t ∈ Icc a b, E t ≤ Real.exp (rate * (t - a)) * (E a + ∫ s in a..t, S s) := by
  obtain ⟨N, _, hKN, F₀, hF₀, hFN⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hK hKU
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF : ContDiff ℝ 1 F := (contDiff_expandAcousticPointCoefficients Ω).comp (hF₀.of_le (by simp))
  obtain ⟨U, _, hU⟩ := exists_finite_velocity_bound hK hF L hc
  obtain ⟨T, _, hT⟩ := continuousOn_norm_bounded hB.continuous_deriv_one.continuousOn
    (a := a) (b := D₀)
  choose D hD hD' using fun j => continuousOn_norm_bounded (hBxc j)
  let H := max (max T U) (max (∑ j, D j) L)
  have hDH (j : Letter) : D j ≤ H :=
    (Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨M, hM, hbulk⟩ := exists_finite_bulk_bound hK hF H
  obtain ⟨A, hA⟩ := hK.bddAbove_image hF.continuous.norm.continuousOn
  let R := max 0 A
  let speed := (∑ j, 36 * ‖hx j‖ * R) / c
  have hR : 0 ≤ R := le_max_left _ _
  refine ⟨speed, div_nonneg (Finset.sum_nonneg fun j _ => by positivity) hc.le,
    M / c + 1, by positivity, ?_⟩
  intro b hab hb k hk g G V hL hp hw Hcut hHcut hReach n C χ E S
  let P (t : ℝ) := (B t).prodMk (G [] t)
  let flux (j : Letter) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
  have hsub : Icc a b ⊆ Icc a D₀ := Icc_subset_Icc_right hb
  have hread (t : ℝ) (ht : t ∈ Icc a b) (x : X) :
      F (P t x) = ((C t).1 x, fun j => flux j t x, (C t).2.2.1 x, (C t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P t x)) = _
    have hh : P t x ∈ N := hKN (hp t ht x)
    rw [hFN hh, ← finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P t) (fun y => hKU (hp t ht y)) x]
    exact expandAcousticPointCoefficients_readback Ω (C t) x
  have hv (t : ℝ) (ht : t ∈ Icc a b) (x : X) : ‖V t x‖ ≤ U := by
    obtain ⟨_, hm, he⟩ := (hL.2.2.2.2 t ht).2 x
    rw [sum_physicalFlux_eq_generator] at he
    apply hU (P t x) (hp t ht x) (fun j => G [j] t x) (V t x)
      (fun j => ((G [j] t).norm_coe_le_norm x).trans (hw t ht j))
    · rw [hread t ht x]; exact hm
    · rw [hread t ht x]; exact he
  obtain ⟨At, Sx, _, _, hAc, hAtc, hAt, hSx, _⟩ := hL.exists_disk_coefficient_bounds
    hk hB (fun j => (hBxc j).mono hsub) (fun t ht => hBx t (hsub ht))
  have hbnd (t : ℝ) (ht : t ∈ Ioo a b) (x : X) (z : Vec) :
      finiteAcousticDiskDensity (At t x) z + (∑ j, finiteAcousticDiskDensity (Sx j t x) z) +
        2 * finiteAcousticDiskDensity ((C t).2.2.1 x) z ≤ M * ∑ i, z i ^ 2 := by
    have ht' := Ioo_subset_Icc_self ht
    let dt : FiniteAcousticPoint := (deriv B t x, V t x)
    let dx (j : Letter) : FiniteAcousticPoint := (Bx j t x, G [j] t x)
    have hdt : ‖dt‖ ≤ H := max_le
      (((deriv B t).norm_coe_le_norm x).trans ((hT t (hsub ht')).trans
        ((le_max_left _ _).trans (le_max_left _ _))))
      ((hv t ht' x).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hdx (j : Letter) : ‖dx j‖ ≤ H := max_le
      (((Bx j t).norm_coe_le_norm x).trans ((hD' j t (hsub ht')).trans (hDH j)))
      (((G [j] t).norm_coe_le_norm x).trans ((hw t ht' j).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    have he₀ : At t x = fderiv ℝ (fun p => (F p).1) (P t x) dt := by
      have h₁ := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t
        ((hB.differentiable one_ne_zero t).hasDerivAt)
      rw [← (hB.differentiable one_ne_zero t).hasDerivAt.deriv] at h₁
      have h₂ := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t
        ((hL.2.2.2.2 t ht').1.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      have h := (hF.fst.differentiable one_ne_zero (P t x)).hasFDerivAt.comp_hasDerivAt t (h₁.prodMk h₂)
      apply (hAt t ht x).unique
      apply h.congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      exact (congrArg Prod.fst (hread r hr x)).symm
    have heₓ (j : Letter) : Sx j t x = fderiv ℝ (fun p => (F p).2.1 j) (P t x) (dx j) := by
      have hG := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
        (hL.2.2.2.1 t ht' [] hk j 0)
      have h := ((contDiff_pi.mp hF.snd.fst j).differentiable one_ne_zero
        (P t (flow J j 0 x))).hasFDerivAt.comp_hasDerivAt 0 ((hBx t (hsub ht') j 0 x).prodMk hG)
      have hh := h.congr_of_eventuallyEq (Eventually.of_forall fun r =>
        (congrArg (fun q : GeneratorCoefficients => q.2.1 j) (hread t ht' (flow J j r x))).symm)
      simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.evalCLM_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_id, id_eq] using (hSx t ht j 0 x).unique hh
    simpa only [← he₀, ← heₓ, hread t ht' x] using hbulk (P t x) (hp t ht' x) dt dx hdt hdx z
  have hsrc (t : ℝ) (ht : t ∈ Icc a b) (x : X) : (C t).2.2.2 x =
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, 0)).2.2.2 := by
    rw [← finiteAcousticPointCoefficients_source_eq_zero_state mode ε α ℓ δ γ (B t x, G [] t x)]
    exact congrArg (fun q : Coefficients => q.2.2.2)
      (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (P t) (fun y => hKU (hp t ht y)) x)
  have hpc := disk_continuousOn_eval (section_pair_continuousOn hB.continuous.continuousOn
    (hL.2.2.1 [] (Nat.zero_le k)))
  have hfc : ContinuousOn (fun q : ℝ × X => (C q.1).2.2.2 q.2) (Icc a b ×ˢ univ) :=
    (hF.snd.snd.snd.continuous.comp_continuousOn hpc).congr (fun q hq =>
      (congrArg (fun v : GeneratorCoefficients => v.2.2.2) (hread q.1 hq.1 q.2)).symm)
  have hSc : ContinuousOn S (Icc a b) := by
    have hf : ContinuousOn (fun q : ℝ × X => (∑ i, ((C q.1).2.2.2 q.2 i) ^ 2) / c)
        (Icc a b ×ˢ univ) := (continuousOn_finsetSum _ (fun i _ =>
          ((continuous_apply i).comp_continuousOn hfc).pow 2)).div_const c
    refine (disk_cutoff_continuousOn (e := fun t x => (∑ i, ((C t).2.2.2 x i) ^ 2) / c)
      hHcut.continuous height.continuous hf n).congr ?_
    intro t ht
    simp only [S, χ, hsrc t ht]
  have hspeed (t : ℝ) (ht : t ∈ Ioo a b) (x : X) (z : Vec) :
      (∑ j, hx j x * finiteAcousticDiskDensity (flux j t x) z) ≤
      speed * finiteAcousticDiskDensity ((C t).1 x) z := by
    have ht' := Ioo_subset_Icc_self ht
    have hm := ((hL.2.2.2.2 t ht').2 x).2.1 z
    have hmass : 0 ≤ finiteAcousticDiskDensity ((C t).1 x) z :=
      (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => sq_nonneg (z i))).trans hm
    have hn : ‖F (P t x)‖ ≤ R :=
      (hA (mem_image_of_mem _ (hp t ht' x))).trans (le_max_right _ _)
    have hf (j : Letter) : ‖flux j t x‖ ≤ R := by
      rw [hread t ht' x] at hn
      exact ((norm_le_pi_norm _ j).trans ((norm_fst_le _).trans (norm_snd_le _))).trans hn
    apply (finiteAcousticDisk_normal_le_of_norm Ω (C t) x hc (fun j => hx j x) z hm).trans
    apply mul_le_mul_of_nonneg_right _ hmass
    apply div_le_div_of_nonneg_right _ hc.le
    exact Finset.sum_le_sum fun j _ => mul_le_mul
      (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using (hx j).norm_coe_le_norm x)
        (by norm_num)) (hf j) (norm_nonneg _) (by positivity)
  have hEc : ContinuousOn E (Icc a b) := by
    have hcont : Continuous (fun p : Mat × Vec => finiteAcousticDiskDensity p.1 p.2) := by
      simp only [finiteAcousticDiskDensity, dotProduct, Matrix.mulVec, Matrix.of_apply]
      fun_prop
    exact disk_cutoff_continuousOn (e := fun t x => finiteAcousticDiskDensity ((C t).1 x) (G [] t x))
      hHcut.continuous height.continuous
      (hcont.comp_continuousOn ((disk_continuousOn_eval hAc).prodMk
        (disk_continuousOn_eval (hL.2.2.1 [] (Nat.zero_le k))))) n
  have hdiff (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt E (deriv E t) t ∧ deriv E t ≤ (M / c + 1) * E t + S t := by
    have h := hL.disk_cutoff_energy hk hc hM (speed := fun _ => speed)
      hHcut hReach height.continuous (fun j => (hx j).continuous) hflow
      At Sx hAc hAtc hAt hSx hbnd (fun s hs x _ => hspeed s hs x) n t ht
    change HasDerivAt E (deriv E t) t ∧ deriv E t ≤ M / c * E t + _ at h
    refine ⟨h.1, h.2.trans ?_⟩
    have hwk : (∫ x, χ t x * (2 * (G [] t x ⬝ᵥ (C t).2.2.2 x)) ∂μ) ≤ E t + S t := by
      have ht' := Ioo_subset_Icc_self ht
      have hu := (G [] t).continuous
      have hmass := (C t).1.continuous
      have hf := (C t).2.2.2.continuous
      have hχ : Continuous (χ t) := Real.smoothTransition.continuous.comp
        (continuous_const.mul (height.continuous.sub continuous_const))
      have he₀ : Integrable (fun x => χ t x * finiteAcousticDiskDensity ((C t).1 x) (G [] t x)) μ := by
        apply disk_integrable
        simp only [finiteAcousticDiskDensity, dotProduct, Matrix.mulVec, Matrix.of_apply]
        fun_prop
      have hf₀ : Integrable (fun x => χ t x * ((∑ i, ((C t).2.2.2 x i) ^ 2) / c)) μ :=
        disk_integrable (by fun_prop)
      simp only [S, ← hsrc t ht']
      change _ ≤ (∫ x, χ t x * finiteAcousticDiskDensity ((C t).1 x) (G [] t x) ∂μ) + _
      rw [← integral_add he₀ hf₀]
      have hwork : Integrable (fun x => χ t x * (2 * (G [] t x ⬝ᵥ (C t).2.2.2 x))) μ := by
        apply disk_integrable
        simp only [dotProduct]
        fun_prop
      refine MeasureTheory.integral_mono hwork (he₀.add hf₀) (fun x => ?_)
      let e := finiteAcousticDiskDensity ((C t).1 x) (G [] t x)
      let f := (∑ i, (C t).2.2.2 x i ^ 2) / c
      have hmass₀ : c * (∑ i, G [] t x i ^ 2) ≤ e := ((hL.2.2.2.2 t ht').2 x).2.1 (G [] t x)
      have h : 2 * (G [] t x ⬝ᵥ (C t).2.2.2 x) ≤ e + f :=
        (dot_work_le c hc (G [] t x) ((C t).2.2.2 x)).trans (add_le_add_left hmass₀ f)
      change _ ≤ χ t x * e + χ t x * f
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h (show 0 ≤ χ t x from Real.smoothTransition.nonneg _)
    linarith only [hwk]
  refine ⟨hEc, hSc, hdiff, ?_⟩
  intro t ht
  have hst : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hg := le_exp_integral_mul_add_integral_of_hasDerivAt_le (k := fun _ => M / c + 1)
    ht.1 (hEc.mono hst) continuousOn_const
    (hSc.mono hst) (fun _ _ => by positivity)
    (fun s _ => integral_nonneg fun x => mul_nonneg (Real.smoothTransition.nonneg _ : 0 ≤ χ s x)
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc.le))
    (fun s hs => (hdiff s ⟨hs.1, hs.2.trans_le ht.2⟩).1)
    (fun s hs => (hdiff s ⟨hs.1, hs.2.trans_le ht.2⟩).2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a)] using hg

end NLW
