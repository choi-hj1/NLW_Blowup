module

public import NLW.Angular.ProfileJets
public import NLW.Angular.ConvolutionRing

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Compact-local Fourier jets on the slow half-space

Local representatives retain all frequency weights and use within-derivatives at the
initial time. This allows arbitrary smooth slow functions in the joint zero mode.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace NLW

/-- A profile has local rapid representatives on neighborhoods within the closed slow domain. -/
@[expose] def LocallyRapidProfile (a : ℝ) (f : ProfilePoint → WaveLattice → ℂ) : Prop :=
  ∀ z ∈ profileDomain a, ∃ F : ProfilePoint → WaveLattice → ℂ,
    RapidProfile a ∅ F ∧ f =ᶠ[𝓝[profileDomain a] z] F

/-- The slow derivative in a fixed direction, taken within the closed profile domain. -/
@[expose] noncomputable def profileDirectionalDerivative (a : ℝ) (v : ProfilePoint)
    (f : ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint) (q : WaveLattice) : ℂ :=
  fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z v

variable {a : ℝ} {f g : ProfilePoint → WaveLattice → ℂ}

/-- Agreement near a slow point within the domain determines all coefficient jets there. -/
theorem profile_jet_eq_of_eventuallyEq {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (h : f =ᶠ[𝓝[profileDomain a] z] g) (n : ℕ) (q : WaveLattice) :
    iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z =
      iteratedFDerivWithin ℝ n (fun y ↦ g y q) (profileDomain a) z := by
  have hq : (fun y ↦ f y q) =ᶠ[𝓝[profileDomain a] z] (fun y ↦ g y q) :=
    h.mono fun _ hy ↦ congrFun hy q
  exact hq.iteratedFDerivWithin_eq (hq.eq_of_nhdsWithin hz) n

/-- Agreement on the closed domain determines all coefficient jets at each of its points. -/
theorem profile_jet_eq_of_eqOn (h : EqOn f g (profileDomain a)) (n : ℕ)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (q : WaveLattice) :
    iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z =
      iteratedFDerivWithin ℝ n (fun y ↦ g y q) (profileDomain a) z :=
  iteratedFDerivWithin_congr (fun _ hy ↦ congrFun (h hy) q) hz n

/-- The slow directional derivative of a profile germ is again determined by that germ. -/
theorem profileDirectionalDerivative_eventuallyEq {z : ProfilePoint} (v : ProfilePoint)
    (h : f =ᶠ[𝓝[profileDomain a] z] g) :
    profileDirectionalDerivative a v f =ᶠ[𝓝[profileDomain a] z]
      profileDirectionalDerivative a v g := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr h, self_mem_nhdsWithin] with y hy hys
  funext q
  have hq : (fun w ↦ f w q) =ᶠ[𝓝[profileDomain a] y] (fun w ↦ g w q) :=
    hy.mono fun _ hw ↦ congrFun hw q
  exact congrArg (fun L : ProfilePoint →L[ℝ] ℂ ↦ L v) (hq.fderivWithin_eq_of_mem hys)

/-- Slow directional derivatives agree on the entire domain when their representatives do. -/
theorem profileDirectionalDerivative_eqOn (h : EqOn f g (profileDomain a)) (v : ProfilePoint) :
    EqOn (profileDirectionalDerivative a v f) (profileDirectionalDerivative a v g)
      (profileDomain a) :=
  fun _ hz ↦ (profileDirectionalDerivative_eventuallyEq v
    (h.eventuallyEq_of_mem self_mem_nhdsWithin)).eq_of_nhdsWithin hz

namespace LocallyRapidProfile

/-- Global rapidity relative to the empty reference support gives local rapidity. -/
theorem of_rapid (hf : RapidProfile a ∅ f) : LocallyRapidProfile a f :=
  fun _ _ ↦ ⟨f, hf, EventuallyEq.rfl⟩

/-- Local rapidity depends only on the profile values on the slow domain. -/
theorem congr (hf : LocallyRapidProfile a f) (h : EqOn g f (profileDomain a)) :
    LocallyRapidProfile a g := by
  intro z hz
  obtain ⟨F, hF, he⟩ := hf z hz
  exact ⟨F, hF, (h.eventuallyEq_of_mem self_mem_nhdsWithin).trans he⟩

/-- The slice at any slow point of the domain is rapid in the lattice variable. -/
theorem slice (hf : LocallyRapidProfile a f) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    RapidLattice (f z) := by
  obtain ⟨F, hF, he⟩ := hf z hz
  rw [he.eq_of_nhdsWithin hz]
  exact hF.slice hz

/-- Each coefficient is smooth within the slow domain. -/
theorem contDiffOn (hf : LocallyRapidProfile a f) (q : WaveLattice) :
    ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a) := by
  intro z hz
  obtain ⟨F, hF, he⟩ := hf z hz
  exact ((hF.1 q).contDiffWithinAt hz).congr_of_eventuallyEq_of_mem
    (he.mono fun _ hy ↦ congrFun hy q) hz

/-- Addition preserves local rapidity. -/
theorem add (hf : LocallyRapidProfile a f) (hg : LocallyRapidProfile a g) :
    LocallyRapidProfile a (fun z q ↦ f z q + g z q) := by
  intro z hz
  obtain ⟨F, hF, heF⟩ := hf z hz
  obtain ⟨G, hG, heG⟩ := hg z hz
  refine ⟨_, hF.add hG, ?_⟩
  filter_upwards [heF, heG] with y hyF hyG
  rw [hyF, hyG]

/-- A mode multiplier of polynomial growth preserves local rapidity. -/
theorem mul_multiplier (hf : LocallyRapidProfile a f) {m : WaveLattice → ℂ}
    {B : ℝ} {k : ℕ} (hB : ∀ q, ‖m q‖ ≤ B * latticeWeight q ^ k) :
    LocallyRapidProfile a (fun z q ↦ m q * f z q) := by
  intro z hz
  obtain ⟨F, hF, he⟩ := hf z hz
  exact ⟨_, hF.mul_multiplier hB, he.mono fun _ hy ↦ congrArg (fun u q ↦ m q * u q) hy⟩

/-- Slice-wise convolution preserves local rapidity. -/
theorem conv (hf : LocallyRapidProfile a f) (hg : LocallyRapidProfile a g) :
    LocallyRapidProfile a (fun z ↦ latticeConv (f z) (g z)) := by
  intro z hz
  obtain ⟨F, hF, heF⟩ := hf z hz
  obtain ⟨G, hG, heG⟩ := hg z hz
  refine ⟨_, rapid_profile_conv hF hG, ?_⟩
  filter_upwards [heF, heG] with y hyF hyG
  rw [hyF, hyG]

/-- A fixed slow directional derivative preserves local rapidity. -/
theorem directional_derivative (hf : LocallyRapidProfile a f) (v : ProfilePoint) :
    LocallyRapidProfile a (profileDirectionalDerivative a v f) := by
  intro z hz
  obtain ⟨F, hF, he⟩ := hf z hz
  exact ⟨_, hF.directional_derivative v, profileDirectionalDerivative_eventuallyEq v he⟩

/-- On each compact subset of the closed slow domain, every frequency-weighted jet
has a bound uniform in both the slow point and the mode. -/
theorem bounded_jet (hf : LocallyRapidProfile a f) {K : Set ProfilePoint}
    (hK : IsCompact K) (hKD : K ⊆ profileDomain a) (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ q,
      latticeWeight q ^ j *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ ≤ C := by
  classical
  have hlocal (z : ProfilePoint) (hz : z ∈ K) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝[profileDomain a] z, ∀ q,
        latticeWeight q ^ j *
          ‖iteratedFDerivWithin ℝ n (fun w ↦ f w q) (profileDomain a) y‖ ≤ C := by
    obtain ⟨F, hF, he⟩ := hf z (hKD hz)
    obtain ⟨C, hC⟩ := hF.2 n j 0 0
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [eventually_eventually_nhdsWithin.mpr he, self_mem_nhdsWithin] with y hy hys
    intro q
    rw [profile_jet_eq_of_eventuallyEq hys hy]
    exact (by simpa only [profileSlowWeight, pow_zero, one_mul, mul_one]
      using hC y hys q : _ ≤ C).trans (le_max_left _ _)
  choose C hC₀ hC using hlocal
  let U (z : ProfilePoint) (hz : z ∈ K) : Set ProfilePoint :=
    {y | ∀ q, latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ n (fun w ↦ f w q) (profileDomain a) y‖ ≤ C z hz}
  obtain ⟨I, hI⟩ := hK.elim_nhdsWithin_subcover' U
    (fun z hz ↦ nhdsWithin_mono z hKD (hC z hz))
  refine ⟨∑ z ∈ I, C z z.property, Finset.sum_nonneg (fun z _ ↦ hC₀ z z.property), ?_⟩
  intro z hz q
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hI hz)
  exact (hzw q).trans (Finset.single_le_sum (f := fun y : K ↦ C y y.property)
    (fun y _ ↦ hC₀ y y.property) hw)

end LocallyRapidProfile

/-- Every slow jet of a local convolution is the sum of the jets of its coefficient products. -/
theorem LocallyRapidProfile.iteratedFDerivWithin_conv
    (hf : LocallyRapidProfile a f) (hg : LocallyRapidProfile a g)
    (n : ℕ) (q : WaveLattice) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    iteratedFDerivWithin ℝ n (fun y ↦ latticeConv (f y) (g y) q) (profileDomain a) z =
      ∑' m, iteratedFDerivWithin ℝ n (fun y ↦ f y m * g y (q - m)) (profileDomain a) z := by
  obtain ⟨F, hF, heF⟩ := hf z hz
  obtain ⟨G, hG, heG⟩ := hg z hz
  have hconv : (fun y ↦ latticeConv (f y) (g y)) =ᶠ[𝓝[profileDomain a] z]
      (fun y ↦ latticeConv (F y) (G y)) := by
    filter_upwards [heF, heG] with y hyF hyG
    rw [hyF, hyG]
  rw [profile_jet_eq_of_eventuallyEq hz hconv]
  have hTaylor := hasFTaylorSeriesUpToOn_profile_conv hF hG q
  refine (hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp)
    (uniqueDiffOn_profile_domain a) hz (m := n)).symm.trans ?_
  apply tsum_congr
  intro m
  have h : (fun y ↦ F y m * G y (q - m)) =ᶠ[𝓝[profileDomain a] z]
      (fun y ↦ f y m * g y (q - m)) := by
    filter_upwards [heF, heG] with y hyF hyG
    rw [hyF, hyG]
  exact h.iteratedFDerivWithin_eq (h.eq_of_nhdsWithin hz) n

/-- The absolutely convergent coefficient-product jet series is a Taylor family
for the convolution on the closed slow domain. -/
theorem LocallyRapidProfile.hasFTaylorSeriesUpToOn_conv
    (hf : LocallyRapidProfile a f) (hg : LocallyRapidProfile a g) (q : WaveLattice) :
    HasFTaylorSeriesUpToOn ∞ (fun z ↦ latticeConv (f z) (g z) q)
      (fun z n ↦ ∑' m, iteratedFDerivWithin ℝ n
        (fun y ↦ f y m * g y (q - m)) (profileDomain a) z) (profileDomain a) := by
  refine (((hf.conv hg).contDiffOn q).ftaylorSeriesWithin
    (uniqueDiffOn_profile_domain a)).congr_series fun n _ z hz ↦ ?_
  exact hf.iteratedFDerivWithin_conv hg n q hz

/-- At fixed fast angles the slow within-derivative of the reconstruction is the
sum of the coefficient derivatives against the characters. -/
theorem LocallyRapidProfile.hasFDerivWithinAt_reconstruct
    (hf : LocallyRapidProfile a f) (d : ℕ) (θ : ℝ × ℝ) (x : ℝ)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    HasFDerivWithinAt (fun y ↦ latticeReconstruct d (f y) θ x)
      (∑' q, latticeChar d θ x q • fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z)
      (profileDomain a) z := by
  obtain ⟨F, hF, he⟩ := hf z hz
  have h : (fun y ↦ latticeReconstruct d (f y) θ x) =ᶠ[𝓝[profileDomain a] z]
      (fun y ↦ latticeReconstruct d (F y) θ x) :=
    he.mono fun _ hy ↦ congrArg (fun u ↦ latticeReconstruct d u θ x) hy
  convert (hasFDerivWithinAt_reconstruct_slow hF d θ x hz).congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin hz) using 1
  apply tsum_congr
  intro q
  have hq : (fun y ↦ f y q) =ᶠ[𝓝[profileDomain a] z] (fun y ↦ F y q) :=
    he.mono fun _ hy ↦ congrFun hy q
  rw [hq.fderivWithin_eq_of_mem hz]

private theorem isClosed_profileDomain (a : ℝ) : IsClosed (profileDomain a) :=
  isClosed_Ici.prod isClosed_univ

private theorem exists_profile_bump (z : ProfilePoint) :
    ∃ χ : ProfilePoint → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 z] 1 := by
  let e := toEuclidean (E := ProfilePoint)
  let β : ContDiffBump (e z) := ⟨1, 2, zero_lt_one, by norm_num⟩
  refine ⟨fun y ↦ (β (e y) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (β.contDiff.comp e.contDiff)
  · have h := β.hasCompactSupport.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
    exact h.comp_left Complex.ofReal_zero
  · exact ((e.continuous.tendsto z).eventually β.eventuallyEq_one).mono fun _ hy ↦ by
      change (β (e _) : ℂ) = 1
      rw [show β (e _) = 1 from hy, Complex.ofReal_one]

private theorem rapid_profile_mul_cutoff {χ : ProfilePoint → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hf : ∀ q, ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a))
    (hb : ∀ n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ tsupport χ ∩ profileDomain a, ∀ q,
      latticeWeight q ^ j *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ ≤ C) :
    RapidProfile a ∅ (fun z q ↦ χ z * f z q) := by
  let K := tsupport χ ∩ profileDomain a
  have hK : IsCompact K := hχc.isCompact.inter_right (isClosed_profileDomain a)
  have hKD : K ⊆ profileDomain a := inter_subset_right
  have hs := uniqueDiffOn_profile_domain a
  refine ⟨fun q ↦ hχ.contDiffOn.mul (hf q), ?_⟩
  intro n j b c
  let W := profileSlowWeight (∅ : Set (ℝ × ℝ)) b c
  have hW : Continuous W := by
    have h : Continuous (fun z : ProfilePoint ↦ (1 + |z.1|) ^ b) := by fun_prop
    simpa only [W, show profileSlowWeight (∅ : Set (ℝ × ℝ)) b c =
        (fun z ↦ (1 + |z.1|) ^ b) by
      funext z
      simp only [profileSlowWeight, Metric.infDist_empty, add_zero, one_pow, mul_one]] using h
  have hA (i : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K,
      W z * ‖iteratedFDerivWithin ℝ i χ (profileDomain a) z‖ ≤ A := by
    have hcont := (hχ.contDiffOn.continuousOn_iteratedFDerivWithin
      (show (i : ℕ∞ω) ≤ ∞ by simp) hs).norm
    obtain ⟨A, hA⟩ := hK.bddAbove_image ((hW.continuousOn.mul hcont).mono hKD)
    exact ⟨max A 0, le_max_right _ _, fun z hz ↦
      (hA (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩
  choose A hA₀ hA using hA
  choose B hB₀ hB using fun i ↦ hb i j
  let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A i * B (n - i))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA₀ i) (hB₀ (n - i)))
  refine ⟨C, fun z hz q ↦ ?_⟩
  by_cases hzk : z ∈ tsupport χ
  · have hzK : z ∈ K := ⟨hzk, hz⟩
    have hwq := pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) j
    have hwz := zero_le_one.trans (one_le_profile_slow_weight ∅ b c z)
    let X (i : ℕ) := ‖iteratedFDerivWithin ℝ i χ (profileDomain a) z‖
    let Y (i : ℕ) := ‖iteratedFDerivWithin ℝ i (fun y ↦ f y q) (profileDomain a) z‖
    change (latticeWeight q ^ j * W z) * _ ≤ C
    refine (mul_le_mul_of_nonneg_left
      (norm_iteratedFDerivWithin_mul_le hχ.contDiffOn (hf q) hs hz (by simp))
      (mul_nonneg hwq hwz)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change (latticeWeight q ^ j * W z) * ((n.choose i : ℝ) * X i * Y (n - i)) ≤ _
    calc
      _ = (n.choose i : ℝ) * ((W z * X i) * (latticeWeight q ^ j * Y (n - i))) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (hA i z hzK) (hB (n - i) z hzK q)
          (mul_nonneg hwq (norm_nonneg _)) (hA₀ i)) (Nat.cast_nonneg _)
  · have hnb : (tsupport χ)ᶜ ∈ 𝓝[profileDomain a] z :=
      nhdsWithin_le_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds hzk)
    have he : (fun y ↦ χ y * f y q) =ᶠ[𝓝[profileDomain a] z] (fun _ ↦ 0) :=
      mem_of_superset hnb fun y hy ↦ by
        change χ y * f y q = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin hz) n]
    simpa only [iteratedFDerivWithin_fun_zero, norm_zero, mul_zero] using hC

/-- A compactly supported smooth slow cutoff converts a locally rapid profile to a
rapid profile with empty reference support. -/
theorem LocallyRapidProfile.mul_cutoff (hf : LocallyRapidProfile a f) {χ : ProfilePoint → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    RapidProfile a ∅ (fun z q ↦ χ z * f z q) :=
  rapid_profile_mul_cutoff hχ hχc hf.contDiffOn
    (hf.bounded_jet (hχc.isCompact.inter_right (isClosed_profileDomain a)) inter_subset_right)

/-- Smooth coefficient functions with all compact-local weighted jet bounds
are locally rapid, by multiplication with a cutoff equal to one near each point. -/
theorem LocallyRapidProfile.of_compact_bounds
    (hf : ∀ q, ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a))
    (hb : ∀ K : Set ProfilePoint, IsCompact K → K ⊆ profileDomain a →
      ∀ n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ q,
        latticeWeight q ^ j *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ ≤ C) :
    LocallyRapidProfile a f := by
  intro z _
  obtain ⟨χ, hχ, hχc, he⟩ := exists_profile_bump z
  refine ⟨_, rapid_profile_mul_cutoff hχ hχc hf
    (hb _ (hχc.isCompact.inter_right (isClosed_profileDomain a)) inter_subset_right), ?_⟩
  filter_upwards [he.filter_mono (nhdsWithin_le_nhds (s := profileDomain a))] with y hy
  funext q
  rw [show χ y = 1 from hy, one_mul]

/-- Every smooth slow function is locally rapid as a profile supported in the joint zero mode. -/
theorem LocallyRapidProfile.zero_mode {h : ProfilePoint → ℂ}
    (hh : ContDiffOn ℝ ∞ h (profileDomain a)) :
    LocallyRapidProfile a (fun z q ↦ h z * latticeDelta q) := by
  classical
  refine LocallyRapidProfile.of_compact_bounds (fun q ↦ hh.mul contDiffOn_const) ?_
  intro K hK hKD n j
  have hcont := (hh.continuousOn_iteratedFDerivWithin
    (show (n : ℕ∞ω) ≤ ∞ by simp) (uniqueDiffOn_profile_domain a)).norm
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hcont.mono hKD)
  have hw := pow_nonneg (zero_le_one.trans (one_le_lattice_weight (0 : WaveLattice))) j
  refine ⟨latticeWeight 0 ^ j * max B 0, mul_nonneg hw (le_max_right _ _), ?_⟩
  intro z hz q
  by_cases hq : q = 0
  · subst q
    simp only [latticeDelta, ite_true, mul_one]
    exact mul_le_mul_of_nonneg_left ((hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)) hw
  · simp only [latticeDelta, ite_eq_right hq, mul_zero, iteratedFDerivWithin_fun_zero,
      norm_zero]
    exact mul_nonneg hw (le_max_right _ _)

/-- The convolution jet formula is absolutely summable in every derivative order. -/
theorem LocallyRapidProfile.summable_norm_conv_jet
    (hf : LocallyRapidProfile a f) (hg : LocallyRapidProfile a g)
    (n : ℕ) (q : WaveLattice) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    Summable (fun m ↦ ‖iteratedFDerivWithin ℝ n
      (fun y ↦ f y m * g y (q - m)) (profileDomain a) z‖) := by
  obtain ⟨F, hF, heF⟩ := hf z hz
  obtain ⟨G, hG, heG⟩ := hg z hz
  choose A hA₀ hA using fun i ↦ hF.exists_jet_majorant i 0 0 0
  choose B hB using fun i ↦ hG.2 i 0 0 0
  let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)
  refine (summable_inv_lattice_weight_pow_eight.mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
  have h₁ (i : ℕ) :
      ‖iteratedFDerivWithin ℝ i (fun y ↦ f y m) (profileDomain a) z‖ ≤
        A i * (latticeWeight m)⁻¹ ^ 8 := by
    rw [profile_jet_eq_of_eventuallyEq hz heF]
    simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hA i z hz m
  have h₂ (i : ℕ) :
      ‖iteratedFDerivWithin ℝ i (fun y ↦ g y (q - m)) (profileDomain a) z‖ ≤ B i := by
    rw [profile_jet_eq_of_eventuallyEq hz heG]
    simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hB i z hz (q - m)
  refine (norm_iteratedFDerivWithin_mul_le (hf.contDiffOn m) (hg.contDiffOn (q - m))
    (uniqueDiffOn_profile_domain a) hz (by simp)).trans ?_
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (n.choose i : ℝ) * (A i * (latticeWeight m)⁻¹ ^ 8) * B (n - i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i) (Nat.cast_nonneg _)) (h₂ (n - i))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (hA₀ i) (pow_nonneg
            (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight m))) _)))
    _ = _ := by ac_rfl

/-- Slow directional differentiation satisfies the Leibniz rule for convolution,
including at the initial time. -/
theorem LocallyRapidProfile.directional_derivative_conv
    (hf : LocallyRapidProfile a f) (hg : LocallyRapidProfile a g) (v : ProfilePoint)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    profileDirectionalDerivative a v (fun y ↦ latticeConv (f y) (g y)) z =
      latticeConv (profileDirectionalDerivative a v f z) (g z) +
        latticeConv (f z) (profileDirectionalDerivative a v g z) := by
  funext q
  let L := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 1 ↦ ProfilePoint) ℂ (fun _ ↦ v)
  have hs := uniqueDiffOn_profile_domain a z hz
  change fderivWithin ℝ (fun y ↦ latticeConv (f y) (g y) q) (profileDomain a) z v = _
  rw [← iteratedFDerivWithin_one_apply hs (fun _ ↦ v)]
  change L (iteratedFDerivWithin ℝ 1 (fun y ↦ latticeConv (f y) (g y) q)
    (profileDomain a) z) = _
  rw [hf.iteratedFDerivWithin_conv hg 1 q hz,
    L.map_tsum (hf.summable_norm_conv_jet hg 1 q hz).of_norm]
  have hf' := (hf.directional_derivative v).slice hz
  have hg' := (hg.directional_derivative v).slice hz
  have hleft := (summable_norm_lattice_conv_term (hf' 0) (hg.slice hz 0) q).of_norm
  have hright := (summable_norm_lattice_conv_term (hf.slice hz 0) (hg' 0) q).of_norm
  rw [Pi.add_apply, latticeConv, latticeConv, ← hleft.tsum_add hright]
  apply tsum_congr
  intro m
  simp only [L, ContinuousMultilinearMap.apply_apply, iteratedFDerivWithin_one_apply hs]
  rw [fderivWithin_fun_mul hs
    ((hf.contDiffOn m).differentiableOn (by simp) z hz)
    ((hg.contDiffOn (q - m)).differentiableOn (by simp) z hz)]
  change f z m * profileDirectionalDerivative a v g z (q - m) +
    g z (q - m) * profileDirectionalDerivative a v f z m = _
  ac_rfl

/-- Local rapidity is equivalent to coefficient smoothness and uniform weighted jet
bounds on every compact subset of the closed slow domain. -/
theorem locallyRapidProfile_iff_compact_bounds :
    LocallyRapidProfile a f ↔
      (∀ q, ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a)) ∧
        ∀ K : Set ProfilePoint, IsCompact K → K ⊆ profileDomain a →
        ∀ n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ q,
          latticeWeight q ^ j *
            ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ ≤ C :=
  ⟨fun hf ↦ ⟨hf.contDiffOn, fun _ ↦ hf.bounded_jet⟩,
    fun ⟨hf, hb⟩ ↦ LocallyRapidProfile.of_compact_bounds hf hb⟩

/-- Multiplication by any smooth slow scalar preserves local rapidity. -/
theorem LocallyRapidProfile.mul_slow (hf : LocallyRapidProfile a f) {h : ProfilePoint → ℂ}
    (hh : ContDiffOn ℝ ∞ h (profileDomain a)) :
    LocallyRapidProfile a (fun z q ↦ h z * f z q) := by
  refine ((LocallyRapidProfile.zero_mode hh).conv hf).congr fun z _ ↦ funext fun q ↦ ?_
  change h z * f z q = latticeConv ((h z) • latticeDelta) (f z) q
  rw [lattice_conv_smul_left, lattice_conv_delta_left, smul_eq_mul]

end NLW
