module

public import NLW.Angular.RadialPrimitive
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Positivity

/-! # Rapid Fourier profiles with slow parameters

The time and spatial coordinates are independent of the fast angles. The derivatives are
taken in the full real parameter space, within the closed time half-space. The spatial
weight measures distance from a fixed reference support.
-/

public section

open Set Filter
open scoped Topology
open scoped ContDiff

namespace NLW

/-- Slow time and the two spatial coordinates of a chart. -/
abbrev ProfilePoint := ℝ × (ℝ × ℝ)

/-- The closed slow-time half-space in the ambient parameter space. -/
@[expose] def profileDomain (a : ℝ) : Set ProfilePoint :=
  Ici a ×ˢ univ

/-- Derivatives within the slow half-space are unique, including at its boundary. -/
theorem uniqueDiffOn_profile_domain (a : ℝ) : UniqueDiffOn ℝ (profileDomain a) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

/-- Independent polynomial weights in time and in distance to the reference support. -/
@[expose] noncomputable def profileSlowWeight (S : Set (ℝ × ℝ)) (b c : ℕ)
    (z : ProfilePoint) : ℝ :=
  (1 + |z.1|) ^ b * (1 + Metric.infDist z.2 S) ^ c

/-- Every slow weight is at least one. -/
theorem one_le_profile_slow_weight (S : Set (ℝ × ℝ)) (b c : ℕ) (z : ProfilePoint) :
    1 ≤ profileSlowWeight S b c z :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
    (one_le_pow₀ (le_add_of_nonneg_right Metric.infDist_nonneg))

/-- A profile has smooth ambient coefficients on the slow half-space, and every
within-derivative decays uniformly with arbitrarily high powers of all three weights. -/
@[expose] def RapidProfile (a : ℝ) (S : Set (ℝ × ℝ))
    (f : ProfilePoint → WaveLattice → ℂ) : Prop :=
  (∀ q, ContDiffOn ℝ ∞ (fun z ↦ f z q) (profileDomain a)) ∧
    ∀ n j b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ q,
      (latticeWeight q ^ j * profileSlowWeight S b c z) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ ≤ C

namespace RapidProfile

variable {a : ℝ} {S : Set (ℝ × ℝ)} {f g : ProfilePoint → WaveLattice → ℂ}

private theorem weight_nonneg (q : WaveLattice) (j b c : ℕ) (z : ProfilePoint) :
    0 ≤ latticeWeight q ^ j * profileSlowWeight S b c z :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
    (zero_le_one.trans (one_le_profile_slow_weight S b c z))

/-- Evaluating at any slow point in the domain gives an ordinary rapid lattice family. -/
theorem slice (hf : RapidProfile a S f) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    RapidLattice (f z) := by
  apply rapid_lattice_iff_weighted_bounded.mpr
  intro j
  obtain ⟨C, hC⟩ := hf.2 0 j 0 0
  exact ⟨C, fun q ↦ by
    simpa only [profileSlowWeight, pow_zero, one_mul, mul_one, norm_iteratedFDerivWithin_zero]
      using hC z hz q⟩

/-- Adding two rapid profiles preserves all three decay estimates at every order. -/
theorem add (hf : RapidProfile a S f) (hg : RapidProfile a S g) :
    RapidProfile a S (fun z q ↦ f z q + g z q) := by
  refine ⟨fun q ↦ (hf.1 q).add (hg.1 q), ?_⟩
  intro n j b c
  obtain ⟨C, hC⟩ := hf.2 n j b c
  obtain ⟨D, hD⟩ := hg.2 n j b c
  refine ⟨C + D, fun z hz q ↦ ?_⟩
  change _ * ‖iteratedFDerivWithin ℝ n ((fun y ↦ f y q) + fun y ↦ g y q)
    (profileDomain a) z‖ ≤ _
  rw [iteratedFDerivWithin_add_apply ((hf.1 q).contDiffWithinAt hz |>.of_le (by simp))
    ((hg.1 q).contDiffWithinAt hz |>.of_le (by simp)) (uniqueDiffOn_profile_domain a) hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg q j b c z)).trans
    (by rw [mul_add]; exact add_le_add (hC z hz q) (hD z hz q))

/-- Polynomial growth of a slow-independent multiplier costs only frequency weights. -/
theorem mul_multiplier (hf : RapidProfile a S f) {m : WaveLattice → ℂ}
    {B : ℝ} {k : ℕ} (hB : ∀ q, ‖m q‖ ≤ B * latticeWeight q ^ k) :
    RapidProfile a S (fun z q ↦ m q * f z q) := by
  refine ⟨fun q ↦ (hf.1 q).const_smul (m q), ?_⟩
  have hB₀ : 0 ≤ B :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hB 0))
      (pow_pos (zero_lt_one.trans_le (one_le_lattice_weight 0)) _)
  intro n j b c
  obtain ⟨C, hC⟩ := hf.2 n (j + k) b c
  refine ⟨B * C, fun z hz q ↦ ?_⟩
  change _ * ‖iteratedFDerivWithin ℝ n (m q • fun y ↦ f y q) (profileDomain a) z‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply
    ((hf.1 q).contDiffWithinAt hz |>.of_le (by simp)) (uniqueDiffOn_profile_domain a) hz,
    norm_smul]
  calc
    _ ≤ (latticeWeight q ^ j * profileSlowWeight S b c z) *
        ((B * latticeWeight q ^ k) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB q) (norm_nonneg _))
        (weight_nonneg q j b c z)
    _ = B * ((latticeWeight q ^ (j + k) * profileSlowWeight S b c z) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) := by
      rw [pow_add]
      ac_rfl
    _ ≤ B * C := mul_le_mul_of_nonneg_left (hC z hz q) hB₀

/-- Multiplication by a constant complex scalar preserves rapid profiles. -/
theorem smul (hf : RapidProfile a S f) (c : ℂ) :
    RapidProfile a S (fun z q ↦ c * f z q) :=
  hf.mul_multiplier (m := fun _ ↦ c) (B := ‖c‖) (k := 0)
    (fun _ ↦ by rw [pow_zero, mul_one])

/-- Subtracting rapid profiles preserves the class. -/
theorem sub (hf : RapidProfile a S f) (hg : RapidProfile a S g) :
    RapidProfile a S (fun z q ↦ f z q - g z q) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- Any slow-independent mode restriction preserves a rapid profile. -/
theorem mask (hf : RapidProfile a S f) (T : Set WaveLattice) [DecidablePred (· ∈ T)] :
    RapidProfile a S (fun z q ↦ if q ∈ T then f z q else 0) := by
  have h := hf.mul_multiplier (m := fun q ↦ if q ∈ T then 1 else 0) (B := 1) (k := 0)
    (fun q ↦ by split <;> simp)
  simpa only [ite_mul, one_mul, zero_mul] using h

/-- Real mode division with a polynomial bound for the reciprocal preserves rapid profiles.
Division takes the value zero on the kernel of the multiplier. -/
theorem div_real_multiplier (hf : RapidProfile a S f) {m : WaveLattice → ℝ}
    {B : ℝ} {k : ℕ} (hB : ∀ q, |(m q)⁻¹| ≤ B * latticeWeight q ^ k) :
    RapidProfile a S (fun z q ↦ f z q / (m q : ℂ)) := by
  simp only [div_eq_inv_mul]
  exact hf.mul_multiplier (fun q ↦ by
    simpa only [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs] using hB q)

private theorem left_height_le_weight (q : WaveLattice) :
    quadHeight q.1 ≤ latticeWeight q :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))))

private theorem right_height_le_weight (q : WaveLattice) :
    quadHeight q.2 ≤ latticeWeight q :=
  le_add_of_nonneg_left
    (add_nonneg zero_le_one (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))))

/-- The inverse temporal-frequency multiplier preserves rapid profiles. -/
theorem div_temporal_frequency (hf : RapidProfile a S f) (P : ℕ) :
    RapidProfile a S (fun z q ↦ f z q / ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ)) := by
  apply hf.div_real_multiplier (B := (P : ℝ)) (k := 1)
  intro q
  rw [pow_one]
  exact (abs_inv_quadratic_temporal_frequency_le q.1 P).trans
    (mul_le_mul_of_nonneg_left (left_height_le_weight q) (Nat.cast_nonneg P))

/-- The inverse radial-label multiplier preserves rapid profiles. -/
theorem div_radial_label (hf : RapidProfile a S f) (d : ℕ) :
    RapidProfile a S (fun z q ↦ f z q / ((quadValue q.2 / (d : ℝ) : ℝ) : ℂ)) := by
  apply hf.div_real_multiplier (B := (d : ℝ)) (k := 1)
  intro q
  rw [pow_one]
  exact (abs_inv_quadratic_radial_label_le q.2 d).trans
    (mul_le_mul_of_nonneg_left (right_height_le_weight q) (Nat.cast_nonneg d))

/-- Taking the normalized radial primitive preserves rapid profiles. -/
theorem radial_primitive (hf : RapidProfile a S f) (d : ℕ) :
    RapidProfile a S (fun z ↦ latticeRadialPrimitive d (f z)) := by
  change RapidProfile a S (fun z q ↦ latticeRadialPrimitive d (f z) q)
  simpa only [latticeRadialPrimitive, div_mul_eq_div_div_swap,
    div_eq_inv_mul _ (-(2 : ℂ) * Complex.I)] using
    (hf.div_radial_label d).smul (-(2 : ℂ) * Complex.I)⁻¹

/-- Division on the nonresonant modes of the inward symbol preserves rapid profiles. -/
theorem div_inward_symbol (hf : RapidProfile a S f) (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d) :
    RapidProfile a S (fun z q ↦ f z q / (latticeInwardSymbol P d Λ q : ℂ)) :=
  hf.div_real_multiplier (k := 2)
    (fun q ↦ abs_inv_quadratic_symbol_le q.1 q.2 P d Λ hP hd)

end RapidProfile

/-- On a convex domain an absolutely convergent series can be differentiated within
the domain when its within-derivatives have a uniform summable majorant. -/
theorem hasFDerivWithinAt_tsum_of_convex
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : Convex ℝ s) {u : ι → ℝ} (hu : Summable u)
    {f : ι → E → F} {D : ι → E → E →L[ℝ] F}
    (hf : ∀ i x, x ∈ s → HasFDerivWithinAt (f i) (D i x) s x)
    (hD : ∀ i x, x ∈ s → ‖D i x‖ ≤ u i)
    (habs : ∀ x ∈ s, Summable (fun i ↦ ‖f i x‖)) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y ↦ ∑' i, f i y) (∑' i, D i x) s x := by
  let R (y : E) (i : ι) : F := ‖y - x‖⁻¹ • (f i y - f i x - D i x (y - x))
  have hR (i : ι) : Tendsto (fun y ↦ R y i) (𝓝[s] x) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [R, norm_smul, norm_inv, norm_norm] using
      hasFDerivWithinAt_iff_tendsto.mp (hf i x hx)
  have hbound : ∀ᶠ y in 𝓝[s] x, ∀ i, ‖R y i‖ ≤ u i + u i := by
    filter_upwards [self_mem_nhdsWithin] with y hy i
    have hdiff := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hf i) (hD i) hx hy
    dsimp only [R]
    rw [norm_smul, norm_inv, norm_norm]
    calc
      _ ≤ ‖y - x‖⁻¹ * (‖f i y - f i x‖ + ‖D i x (y - x)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ ‖y - x‖⁻¹ * ((u i + u i) * ‖y - x‖) := by
        rw [add_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add hdiff
          ((D i x).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hD i x hx) (norm_nonneg _))))
          (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ u i + u i := by
        by_cases h : ‖y - x‖ = 0
        · simp only [h, inv_zero, mul_zero]
          exact add_nonneg ((norm_nonneg _).trans (hD i x hx)) ((norm_nonneg _).trans (hD i x hx))
        · rw [mul_comm (u i + u i), ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  have hlim : Tendsto (fun y ↦ ∑' i, R y i) (𝓝[s] x) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (hu.add hu) hR hbound
  have hDs : Summable (fun i ↦ D i x) := hu.of_norm_bounded fun i ↦ hD i x hx
  rw [hasFDerivWithinAt_iff_tendsto]
  apply (tendsto_zero_iff_norm_tendsto_zero.mp hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have heval := (ContinuousLinearMap.apply ℝ F (y - x)).map_tsum hDs
  have hev : Summable (fun i ↦ D i x (y - x)) :=
    (ContinuousLinearMap.apply ℝ F (y - x)).summable hDs
  simp only [ContinuousLinearMap.apply_apply] at heval
  rw [show (∑' i, R y i) = ‖y - x‖⁻¹ •
      ((∑' i, f i y) - (∑' i, f i x) - (∑' i, D i x) (y - x)) by
    simp only [R, tsum_const_smul'', ((habs y hy).of_norm.sub (habs x hx).of_norm).tsum_sub hev,
      (habs y hy).of_norm.tsum_sub (habs x hx).of_norm, heval]]
  rw [norm_smul, norm_inv, norm_norm]

private theorem convex_profile_domain (a : ℝ) : Convex ℝ (profileDomain a) :=
  (convex_Ici a).prod convex_univ

/-- A summable envelope for the jets can be obtained while retaining any prescribed
frequency, time and spatial weights. -/
theorem RapidProfile.exists_jet_majorant {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (n j b c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ profileDomain a, ∀ q,
      (latticeWeight q ^ j * profileSlowWeight S b c z) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖ ≤
          C * (latticeWeight q)⁻¹ ^ 8 := by
  obtain ⟨C, hC⟩ := hf.2 n (j + 8) b c
  refine ⟨max C 0, le_max_right _ _, fun z hz q ↦ ?_⟩
  have hw : 0 < latticeWeight q := zero_lt_one.trans_le (one_le_lattice_weight q)
  calc
    _ = (latticeWeight q)⁻¹ ^ 8 *
        ((latticeWeight q ^ (j + 8) * profileSlowWeight S b c z) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) := by
      have hcancel : (latticeWeight q)⁻¹ ^ 8 * latticeWeight q ^ 8 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hw.ne', one_pow]
      rw [pow_add]
      calc
        _ = ((latticeWeight q)⁻¹ ^ 8 * latticeWeight q ^ 8) *
            ((latticeWeight q ^ j * profileSlowWeight S b c z) *
              ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) := by
          rw [hcancel, one_mul]
        _ = _ := by ac_rfl
    _ ≤ (latticeWeight q)⁻¹ ^ 8 * max C 0 :=
      mul_le_mul_of_nonneg_left ((hC z hz q).trans (le_max_left _ _)) (by positivity)
    _ = _ := mul_comm _ _

private theorem hasFTaylorSeriesUpToOn_tsum_profile
    {ι : Type*} {a : ℝ} {f : ι → ProfilePoint → ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (profileDomain a))
    {U : ℕ → ι → ℝ} (hU : ∀ n, Summable (U n))
    (hb : ∀ n i z, z ∈ profileDomain a →
      ‖iteratedFDerivWithin ℝ n (f i) (profileDomain a) z‖ ≤ U n i) :
    HasFTaylorSeriesUpToOn ∞ (fun z ↦ ∑' i, f i z)
      (fun z n ↦ ∑' i, iteratedFDerivWithin ℝ n (f i) (profileDomain a) z)
      (profileDomain a) := by
  let s := profileDomain a
  let p (i : ι) := ftaylorSeriesWithin ℝ (f i) s
  have hp (i : ι) : HasFTaylorSeriesUpToOn ∞ (f i) (p i) s :=
    (hf i).ftaylorSeriesWithin (uniqueDiffOn_profile_domain a)
  have hsum (n : ℕ) (z : ProfilePoint) (hz : z ∈ s) :
      Summable (fun i ↦ ‖p i z n‖) :=
    (hU n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hb n i z hz)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change ((∑' i, p i x 0)).curry0 = _
    let L := (continuousMultilinearCurryFin0 ℝ ProfilePoint ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    change L (∑' i, p i x 0) = _
    rw [L.map_tsum (hsum 0 x hx).of_norm]
    exact tsum_congr fun i ↦ (hp i).zero_eq x hx
  · intro n hn x hx
    change HasFDerivWithinAt (fun z ↦ ∑' i, p i z n) ((∑' i, p i x (n + 1))).curryLeft s x
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ProfilePoint) ℂ
    let L' := L.toContinuousLinearEquiv.toContinuousLinearMap
    change HasFDerivWithinAt (fun z ↦ ∑' i, p i z n) (L' (∑' i, p i x (n + 1))) s x
    rw [L'.map_tsum (hsum (n + 1) x hx).of_norm]
    exact hasFDerivWithinAt_tsum_of_convex (convex_profile_domain a) (hU (n + 1))
      (fun i z hz ↦ (hp i).fderivWithin n hn z hz)
      (fun i z hz ↦ (L.norm_map _).trans_le (hb (n + 1) i z hz)) (hsum n) hx
  · intro n hn
    exact continuousOn_tsum (fun i ↦ (hp i).cont n hn) (hU n) (hb n)

/-- The within-derivative of a reconstruction at fixed fast angles is the sum of the
coefficient derivatives multiplied by their characters. This holds at the initial time. -/
theorem hasFDerivWithinAt_reconstruct_slow {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    HasFDerivWithinAt (fun y ↦ latticeReconstruct d (f y) θ x)
      (∑' q, latticeChar d θ x q • fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z)
      (profileDomain a) z := by
  obtain ⟨C, _, hC⟩ := hf.exists_jet_majorant 1 0 0 0
  have hD (q : WaveLattice) (y : ProfilePoint) (hy : y ∈ profileDomain a) :
      HasFDerivWithinAt (fun w ↦ f w q) (fderivWithin ℝ (fun w ↦ f w q) (profileDomain a) y)
        (profileDomain a) y :=
    ((hf.1 q).differentiableOn (by simp) y hy).hasFDerivWithinAt
  change HasFDerivWithinAt (fun y ↦ ∑' q, f y q * latticeChar d θ x q) _ _ _
  refine hasFDerivWithinAt_tsum_of_convex (convex_profile_domain a)
    (summable_inv_lattice_weight_pow_eight.mul_left C)
    (D := fun q y ↦ latticeChar d θ x q • fderivWithin ℝ (fun w ↦ f w q) (profileDomain a) y)
    (fun q y hy ↦ ?_) (fun q y hy ↦ ?_)
    (fun y hy ↦ summable_norm_lattice_series (hf.slice hy) (norm_lattice_char d θ x)) hz
  · have heq : (fun w ↦ f w q * latticeChar d θ x q) =
        latticeChar d θ x q • (fun w ↦ f w q) :=
      funext fun w ↦ mul_comm _ _
    rw [heq]
    exact (hD q y hy).const_smul (latticeChar d θ x q)
  · rw [norm_smul, norm_lattice_char, one_mul, ← norm_iteratedFDerivWithin_one
      (fun w ↦ f w q) (uniqueDiffOn_profile_domain a y hy)]
    simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hC y hy q

private theorem convolution_jet_majorant {a : ℝ} {S : Set (ℝ × ℝ)}
    {f g : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (hg : RapidProfile a S g) (n j b c : ℕ) :
    ∃ C : ℝ, ∀ q m z, z ∈ profileDomain a →
      (latticeWeight q ^ j * profileSlowWeight S b c z) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y m * g y (q - m)) (profileDomain a) z‖ ≤
          C * (latticeWeight m)⁻¹ ^ 8 := by
  choose A hA₀ hA using fun i ↦ hf.exists_jet_majorant i j b c
  choose B hB using fun i ↦ hg.2 i j 0 0
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A i * B (n - i)), ?_⟩
  intro q m z hz
  have hweight : latticeWeight q ≤ latticeWeight m * latticeWeight (q - m) := by
    simpa only [add_comm m (q - m), sub_add_cancel] using lattice_weight_add_le_mul m (q - m)
  let W := profileSlowWeight S b c z
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight S b c z)
  have hw (r : WaveLattice) : 0 ≤ latticeWeight r := zero_le_one.trans (one_le_lattice_weight r)
  let F (i : ℕ) := ‖iteratedFDerivWithin ℝ i (fun y ↦ f y m) (profileDomain a) z‖
  let G (i : ℕ) := ‖iteratedFDerivWithin ℝ i (fun y ↦ g y (q - m)) (profileDomain a) z‖
  have hG (i : ℕ) : latticeWeight (q - m) ^ j * G i ≤ B i := by
    simpa only [profileSlowWeight, pow_zero, one_mul, mul_one, G] using hB i z hz (q - m)
  have hL := norm_iteratedFDerivWithin_mul_le (hf.1 m) (hg.1 (q - m))
    (uniqueDiffOn_profile_domain a) hz (n := n) (by simp)
  refine (mul_le_mul_of_nonneg_left hL (mul_nonneg (pow_nonneg (hw q) _) hW)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change (latticeWeight q ^ j * W) * ((n.choose i : ℝ) * F i * G (n - i)) ≤ _
  calc
    _ ≤ ((latticeWeight m * latticeWeight (q - m)) ^ j * W) *
        ((n.choose i : ℝ) * F i * G (n - i)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw q) hweight j) hW)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    _ = (n.choose i : ℝ) * ((latticeWeight m ^ j * W) * F i *
        (latticeWeight (q - m) ^ j * G (n - i))) := by rw [mul_pow]; ac_rfl
    _ ≤ (n.choose i : ℝ) * ((A i * (latticeWeight m)⁻¹ ^ 8) * B (n - i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hA i z hz m) (hG (n - i))
        (mul_nonneg (pow_nonneg (hw _) _) (norm_nonneg _))
        (mul_nonneg (hA₀ i) (pow_nonneg (inv_nonneg.mpr (hw _)) _))) (Nat.cast_nonneg _)
    _ = _ := by ac_rfl

/-- Each output coefficient of a convolution has the Taylor series obtained by
summing the within-jets of its defining products. -/
theorem hasFTaylorSeriesUpToOn_profile_conv {a : ℝ} {S : Set (ℝ × ℝ)}
    {f g : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (hg : RapidProfile a S g) (q : WaveLattice) :
    HasFTaylorSeriesUpToOn ∞ (fun z ↦ latticeConv (f z) (g z) q)
      (fun z n ↦ ∑' m, iteratedFDerivWithin ℝ n
        (fun y ↦ f y m * g y (q - m)) (profileDomain a) z) (profileDomain a) := by
  choose C hC using fun n ↦ convolution_jet_majorant hf hg n 0 0 0
  exact hasFTaylorSeriesUpToOn_tsum_profile
    (f := fun m y ↦ f y m * g y (q - m)) (fun m ↦ (hf.1 m).mul (hg.1 (q - m)))
    (fun n ↦ summable_inv_lattice_weight_pow_eight.mul_left (C n))
    (fun n m z hz ↦ by
      simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hC n q m z hz)

/-- Coefficientwise lattice convolution preserves smoothness and all weighted slow-jet
estimates. The proof applies the Leibniz bound before summing at each output mode. -/
theorem rapid_profile_conv {a : ℝ} {S : Set (ℝ × ℝ)} {f g : ProfilePoint → WaveLattice → ℂ}
    (hf : RapidProfile a S f) (hg : RapidProfile a S g) :
    RapidProfile a S (fun z ↦ latticeConv (f z) (g z)) := by
  choose C hC using fun n ↦ convolution_jet_majorant hf hg n 0 0 0
  have hs (r : ℝ) : Summable (fun m : WaveLattice ↦ r * (latticeWeight m)⁻¹ ^ 8) :=
    summable_inv_lattice_weight_pow_eight.mul_left r
  refine ⟨fun q ↦ (hasFTaylorSeriesUpToOn_profile_conv hf hg q).contDiffOn, ?_⟩
  intro n j b c
  obtain ⟨B, hB⟩ := convolution_jet_majorant hf hg n j b c
  refine ⟨∑' m : WaveLattice, B * (latticeWeight m)⁻¹ ^ 8, ?_⟩
  intro z hz q
  change _ * ‖iteratedFDerivWithin ℝ n (fun y ↦ latticeConv (f y) (g y) q)
      (profileDomain a) z‖ ≤ _
  rw [← (hasFTaylorSeriesUpToOn_profile_conv hf hg q).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (show (n : ℕ∞ω) ≤ ∞ by simp)
    (uniqueDiffOn_profile_domain a) hz]
  let p (m : WaveLattice) :=
    iteratedFDerivWithin ℝ n (fun y ↦ f y m * g y (q - m)) (profileDomain a) z
  let W := latticeWeight q ^ j * profileSlowWeight S b c z
  change W * ‖∑' m, p m‖ ≤ _
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
    (zero_le_one.trans (one_le_profile_slow_weight S b c z))
  have hp : Summable (fun m ↦ ‖p m‖) :=
    (hs (C n)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      simpa only [p, profileSlowWeight, pow_zero, one_mul, mul_one] using hC n q m z hz)
  calc
    _ ≤ W * ∑' m, ‖p m‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hp) hW
    _ = ∑' m, W * ‖p m‖ := (hp.tsum_mul_left W).symm
    _ ≤ _ := (hp.mul_left W).tsum_le_tsum (fun m ↦ hB q m z hz) (hs B)

/-- The weighted absolute series of any slow jet converges on each slice. -/
theorem RapidProfile.summable_weighted_jet {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (n j b c : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    Summable (fun q ↦ (latticeWeight q ^ j * profileSlowWeight S b c z) *
      ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) := by
  obtain ⟨C, _, hC⟩ := hf.exists_jet_majorant n j b c
  exact (summable_inv_lattice_weight_pow_eight.mul_left C).of_nonneg_of_le
    (fun q ↦ mul_nonneg
      (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
        (zero_le_one.trans (one_le_profile_slow_weight S b c z))) (norm_nonneg _)) (hC z hz)

/-- A fixed slow directional derivative preserves rapid profiles, losing one derivative
in the estimates. In particular this applies to each time and spatial coordinate. -/
theorem RapidProfile.directional_derivative {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (v : ProfilePoint) :
    RapidProfile a S
      (fun z q ↦ fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z v) := by
  let s := profileDomain a
  have hs := uniqueDiffOn_profile_domain a
  have hD (q : WaveLattice) : ContDiffOn ℝ ∞ (fderivWithin ℝ (fun y ↦ f y q) s) s :=
    ((contDiffOn_succ_iff_fderivWithin hs).mp (hf.1 q)).2.2
  refine ⟨fun q ↦ (hD q).clm_apply contDiffOn_const, ?_⟩
  intro n j b c
  obtain ⟨C, hC⟩ := hf.2 (n + 1) j b c
  refine ⟨‖v‖ * C, fun z hz q ↦ ?_⟩
  have h := norm_iteratedFDerivWithin_clm_apply_const (c := v)
    ((hD q).contDiffWithinAt hz) hs hz (n := n) (by simp)
  rw [norm_iteratedFDerivWithin_fderivWithin hs hz] at h
  let W := latticeWeight q ^ j * profileSlowWeight S b c z
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
    (zero_le_one.trans (one_le_profile_slow_weight S b c z))
  change W * _ ≤ _
  exact (mul_le_mul_of_nonneg_left h hW).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC z hz q) (norm_nonneg v))

/-- At fixed fast angles the reconstructed field is smooth in the slow parameters,
and every within-jet is the sum of the jets of the individual character terms. -/
theorem hasFTaylorSeriesUpToOn_reconstruct_slow {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    HasFTaylorSeriesUpToOn ∞ (fun y ↦ latticeReconstruct d (f y) θ x)
      (fun z n ↦ ∑' q, iteratedFDerivWithin ℝ n
        (fun y ↦ f y q * latticeChar d θ x q) (profileDomain a) z) (profileDomain a) := by
  have h := hf.mul_multiplier (m := latticeChar d θ x) (k := 0) (B := 1)
    (fun q ↦ by rw [norm_lattice_char, pow_zero, mul_one])
  have heq :
      (fun z q ↦ latticeChar d θ x q * f z q) = (fun z q ↦ f z q * latticeChar d θ x q) :=
    funext fun z ↦ funext fun q ↦ mul_comm _ _
  rw [heq] at h
  choose C _ hC using fun n ↦ h.exists_jet_majorant n 0 0 0
  apply hasFTaylorSeriesUpToOn_tsum_profile (fun q ↦ h.1 q)
    (fun n ↦ summable_inv_lattice_weight_pow_eight.mul_left (C n))
  intro n q z hz
  simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hC n z hz q

section FourierExtraction

open MeasureTheory

variable {T : ℝ} [Fact (0 < T)]

private theorem integrable_circle_continuous (g : C(AddCircle T, ℂ)) :
    Integrable (fun t ↦ g t) AddCircle.haarAddCircle :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Extraction of one periodic Fourier coefficient as a real continuous linear functional
on the space of continuous circle profiles with the supremum norm. -/
noncomputable def profileFourierCoeff (k : ℤ) : C(AddCircle T, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ AddCircle.fourierCoeff (fun t ↦ g t) k
      map_add' := fun f g ↦ congrFun
        (AddCircle.fourierCoeff_add (integrable_circle_continuous f)
          (integrable_circle_continuous g)) k
      map_smul' := fun r g ↦ by
        change AddCircle.fourierCoeff (fun t ↦ r • g t) k = r • AddCircle.fourierCoeff _ k
        simp only [AddCircle.fourierCoeff, smul_comm _ r, integral_smul] }
    1 (fun g ↦ by
      change ‖AddCircle.fourierCoeff (fun t ↦ g t) k‖ ≤ 1 * ‖g‖
      rw [AddCircle.fourierCoeff, one_mul]
      simpa using (norm_integral_le_of_norm_le_const (μ := @AddCircle.haarAddCircle T _)
        (C := ‖g‖) (ae_of_all _ fun t ↦ by
          rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
          exact g.norm_coe_le_norm t) :
        ‖∫ t, AddCircle.fourier (-k) t • g t ∂AddCircle.haarAddCircle‖ ≤
          ‖g‖ * (@AddCircle.haarAddCircle T _).real univ))

/-- The continuous linear extraction operator agrees with Mathlib's Fourier coefficient. -/
@[simp] theorem profile_fourier_coeff_apply (k : ℤ) (g : C(AddCircle T, ℂ)) :
    profileFourierCoeff k g = AddCircle.fourierCoeff (fun t ↦ g t) k := by
  unfold profileFourierCoeff
  rw [LinearMap.mkContinuous_apply]
  rfl

/-- The extraction operator on a circle profile also gives its real periodic coefficient
computed over the interval from zero to the period. -/
theorem profile_fourier_coeff_eq_fourier_coeff_on (k : ℤ) (g : C(AddCircle T, ℂ)) :
    profileFourierCoeff k g =
      AddCircle.fourierCoeffOn (Fact.out : 0 < T) (fun x ↦ g (x : AddCircle T)) k := by
  rw [profile_fourier_coeff_apply, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,
    AddCircle.fourierCoeffOn_eq_integral, zero_add, sub_zero]

/-- Extracting a periodic Fourier coefficient commutes with every within-jet of a
smooth family of continuous circle profiles, including at the initial time. -/
theorem iteratedFDerivWithin_profile_fourier_coeff {a : ℝ}
    {g : ProfilePoint → C(AddCircle T, ℂ)} (hg : ContDiffOn ℝ ∞ g (profileDomain a))
    (n : ℕ) (k : ℤ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (v : Fin n → ProfilePoint) :
    iteratedFDerivWithin ℝ n (fun y ↦ AddCircle.fourierCoeff (fun t ↦ g y t) k)
      (profileDomain a) z v =
    AddCircle.fourierCoeff
      (fun t ↦ iteratedFDerivWithin ℝ n g (profileDomain a) z v t) k := by
  simp_rw [← profile_fourier_coeff_apply]
  have h := (profileFourierCoeff (T := T) k).iteratedFDerivWithin_comp_left
    (hg.contDiffWithinAt hz) (uniqueDiffOn_profile_domain a) hz
    (i := n) (by simp)
  exact congrArg (fun p : ProfilePoint [×n]→L[ℝ] ℂ ↦ p v) h

/-- The jet commutation formula in the real interval representation of a periodic
profile, with the same normalization as `AddCircle.fourierCoeffOn`. -/
theorem iteratedFDerivWithin_profile_fourier_coeff_on {a : ℝ}
    {g : ProfilePoint → C(AddCircle T, ℂ)} (hg : ContDiffOn ℝ ∞ g (profileDomain a))
    (n : ℕ) (k : ℤ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (v : Fin n → ProfilePoint) :
    iteratedFDerivWithin ℝ n
      (fun y ↦ AddCircle.fourierCoeffOn (Fact.out : 0 < T)
        (fun x ↦ g y (x : AddCircle T)) k) (profileDomain a) z v =
    AddCircle.fourierCoeffOn (Fact.out : 0 < T)
      (fun x ↦ iteratedFDerivWithin ℝ n g (profileDomain a) z v (x : AddCircle T)) k := by
  simp_rw [← profile_fourier_coeff_eq_fourier_coeff_on, profile_fourier_coeff_apply]
  exact iteratedFDerivWithin_profile_fourier_coeff hg n k hz v

end FourierExtraction

/-- Slow-dependent multipliers preserve rapid decay if each of their jets has at most
polynomial growth in frequency, time and distance to the reference support. The growth
orders and constants may depend on the derivative order. -/
theorem RapidProfile.mul_slow_multiplier {a : ℝ} {S : Set (ℝ × ℝ)}
    {f m : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (hm : ∀ q, ContDiffOn ℝ ∞ (fun z ↦ m z q) (profileDomain a))
    (hgrowth : ∀ n : ℕ, ∃ (B : ℝ) (k u v : ℕ), 0 ≤ B ∧ ∀ z ∈ profileDomain a, ∀ q,
      ‖iteratedFDerivWithin ℝ n (fun y ↦ m y q) (profileDomain a) z‖ ≤
        B * (latticeWeight q ^ k * profileSlowWeight S u v z)) :
    RapidProfile a S (fun z q ↦ m z q * f z q) := by
  choose B k u v hB hM using hgrowth
  refine ⟨fun q ↦ (hm q).mul (hf.1 q), ?_⟩
  intro n j b c
  choose C hC using fun i ↦ hf.2 (n - i) (j + k i) (b + u i) (c + v i)
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B i * C i), ?_⟩
  intro z hz q
  let W := latticeWeight q ^ j * profileSlowWeight S b c z
  let F (i : ℕ) := ‖iteratedFDerivWithin ℝ i (fun y ↦ f y q) (profileDomain a) z‖
  let M (i : ℕ) := ‖iteratedFDerivWithin ℝ i (fun y ↦ m y q) (profileDomain a) z‖
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
    (zero_le_one.trans (one_le_profile_slow_weight S b c z))
  change W * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDerivWithin_mul_le (hm q) (hf.1 q) (uniqueDiffOn_profile_domain a) hz
      (n := n) (by simp)) hW).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change W * ((n.choose i : ℝ) * M i * F (n - i)) ≤ _
  calc
    _ ≤ W * ((n.choose i : ℝ) * (B i * (latticeWeight q ^ k i *
        profileSlowWeight S (u i) (v i) z)) * F (n - i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM i z hz q) (Nat.cast_nonneg _)) (norm_nonneg _)) hW
    _ = (n.choose i : ℝ) * (B i * ((latticeWeight q ^ (j + k i) *
        profileSlowWeight S (b + u i) (c + v i) z) * F (n - i))) := by
      simp only [W, profileSlowWeight, pow_add]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC i z hz q) (hB i)) (Nat.cast_nonneg _)

/-- Slow profiles can be replaced by any ambient representative agreeing on the domain. -/
theorem RapidProfile.congr {a : ℝ} {S : Set (ℝ × ℝ)} {f g : ProfilePoint → WaveLattice → ℂ}
    (hf : RapidProfile a S f) (heq : EqOn g f (profileDomain a)) :
    RapidProfile a S g := by
  have h (q : WaveLattice) : EqOn (fun z ↦ g z q) (fun z ↦ f z q) (profileDomain a) :=
    fun _ hz ↦ congrFun (heq hz) q
  refine ⟨fun q ↦ (hf.1 q).congr (h q), ?_⟩
  intro n j b c
  obtain ⟨C, hC⟩ := hf.2 n j b c
  refine ⟨C, fun z hz q ↦ ?_⟩
  rw [iteratedFDerivWithin_congr (h q) hz n]
  exact hC z hz q

/-- Multiplication by slow time preserves rapid profiles. -/
theorem RapidProfile.mul_time {a : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    (hf : RapidProfile a S f) : RapidProfile a S (fun z q ↦ (z.1 : ℂ) * f z q) := by
  let L : ProfilePoint →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hs := uniqueDiffOn_profile_domain a
  have hL (z : ProfilePoint) (hz : z ∈ profileDomain a) :
      fderivWithin ℝ (fun y ↦ L y) (profileDomain a) z = L :=
    L.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hs z hz)
  change RapidProfile a S (fun z q ↦ L z * f z q)
  refine hf.mul_slow_multiplier (fun _ ↦ L.contDiff.contDiffOn) (fun n ↦ ?_)
  cases n with
  | zero =>
      refine ⟨1, 0, 1, 0, zero_le_one, fun z _ q ↦ ?_⟩
      simp only [norm_iteratedFDerivWithin_zero, profileSlowWeight, pow_zero, pow_one, one_mul, mul_one]
      change ‖(z.1 : ℂ)‖ ≤ 1 + |z.1|
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_add_of_nonneg_left zero_le_one
  | succ n =>
      refine ⟨‖L‖, 0, 0, 0, norm_nonneg _, fun z hz q ↦ ?_⟩
      rw [← norm_iteratedFDerivWithin_fderivWithin hs hz,
        iteratedFDerivWithin_congr (fun y hy ↦ hL y hy) hz n]
      simp only [profileSlowWeight, pow_zero, mul_one]
      cases n with
      | zero => rw [norm_iteratedFDerivWithin_zero]
      | succ n =>
          simpa only [iteratedFDerivWithin_succ_const, Pi.zero_apply,
            norm_zero] using norm_nonneg L

/-- Multiplication by any natural power of slow time preserves rapid profiles. -/
theorem RapidProfile.mul_time_pow {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (k : ℕ) :
    RapidProfile a S (fun z q ↦ (z.1 : ℂ) ^ k * f z q) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hf
  | succ k ih => simpa only [pow_succ', mul_assoc] using ih.mul_time

/-- The zero profile has all weighted jets bounded by zero. -/
theorem RapidProfile.zero (a : ℝ) (S : Set (ℝ × ℝ)) :
    RapidProfile a S (fun _ _ ↦ 0) := by
  refine ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ ↦ ⟨0, fun z hz q ↦ ?_⟩⟩
  simp only [iteratedFDerivWithin_fun_zero, norm_zero, mul_zero, le_refl]

/-- A finite sum of rapid profiles is rapid for the same domain and reference support. -/
theorem RapidProfile.finset_sum {ι : Type*} {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ι → ProfilePoint → WaveLattice → ℂ} {I : Finset ι}
    (hf : ∀ i ∈ I, RapidProfile a S (f i)) :
    RapidProfile a S (fun z q ↦ ∑ i ∈ I, f i z q) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using RapidProfile.zero a S
  | insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i I)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- The absolute sums of weighted jets have a uniform bound on the slow domain. -/
theorem RapidProfile.bounded_weighted_jet_sum {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (n j b c : ℕ) :
    ∃ C : ℝ, ∀ z ∈ profileDomain a,
      (∑' q, (latticeWeight q ^ j * profileSlowWeight S b c z) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) ≤ C := by
  obtain ⟨C, _, hC⟩ := hf.exists_jet_majorant n j b c
  refine ⟨∑' q : WaveLattice, C * (latticeWeight q)⁻¹ ^ 8, fun z hz ↦ ?_⟩
  exact (hf.summable_weighted_jet n j b c hz).tsum_le_tsum (hC z hz)
    (summable_inv_lattice_weight_pow_eight.mul_left C)

/-- Restricting to any mode set preserves rapid decay. This formulation uses the set
indicator and requires no decidability instance in its interface. -/
theorem RapidProfile.indicator {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (T : Set WaveLattice) :
    RapidProfile a S (fun z ↦ T.indicator (f z)) := by
  classical
  refine (hf.mask T).congr (fun z _ ↦ funext fun q ↦ ?_)
  change T.indicator (f z) q = (if q ∈ T then f z q else 0)
  by_cases hq : q ∈ T
  · rw [Set.indicator_of_mem hq, ite_eq_left hq]
  · rw [Set.indicator_of_notMem hq, ite_eq_right hq]

end NLW
