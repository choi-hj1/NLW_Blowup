module

public import NLW.Angular.ComplexDamped
public import NLW.Angular.CoordinateJets
public import NLW.Angular.LatticeTransport

import NLW.Angular.DampedWord
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rapid profiles for off-incident damped transport

The weighted estimate for the characteristic integral controls the spatial words.
The damped equation then controls time letters, with a polynomial loss in the lattice weight.
-/

public section

open Set
open scoped ContDiff

namespace NLW

private theorem transport_word_factor_le (Λ : ℕ) (q : WaveLattice) (n : ℕ) :
    (1 + |planarNormSq (latticeVelocity Λ q.1)| + 2 * ‖latticeVelocity Λ q.1‖) ^ n ≤
      (1 + 2 * ((Λ : ℝ) / 2) ^ 2 + 2 * ((Λ : ℝ) / 2)) ^ n * latticeWeight q ^ (4 * n) := by
  let v := latticeVelocity Λ q.1
  let W := latticeWeight q
  let D := (Λ : ℝ) / 2
  have hW : 1 ≤ W := one_le_lattice_weight q
  have hW₂ : 1 ≤ W ^ 2 := one_le_pow₀ hW
  have hW₄ : W ^ 2 ≤ W ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
    exact le_mul_of_one_le_right (by positivity) hW₂
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hv : ‖v‖ ≤ D * W ^ 2 := norm_lattice_velocity_le Λ q.1 q.2
  have hb : |planarNormSq v| ≤ 2 * ‖v‖ ^ 2 := by
    have hx := pow_le_pow_left₀ (norm_nonneg v.1) (norm_fst_le v) 2
    have hy := pow_le_pow_left₀ (norm_nonneg v.2) (norm_snd_le v) 2
    rw [Real.norm_eq_abs, sq_abs] at hx hy
    rw [abs_of_nonneg (show 0 ≤ planarNormSq v by unfold planarNormSq; positivity), planarNormSq]
    simpa only [two_mul] using add_le_add hx hy
  change (1 + |planarNormSq v| + 2 * ‖v‖) ^ n ≤
    (1 + 2 * D ^ 2 + 2 * D) ^ n * W ^ (4 * n)
  rw [pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hb' : |planarNormSq v| ≤ (2 * D ^ 2) * W ^ 4 := by
    calc
      _ ≤ 2 * (D * W ^ 2) ^ 2 :=
        hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) (by norm_num))
      _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hv' : 2 * ‖v‖ ≤ (2 * D) * W ^ 4 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hW₄ hD)) (by norm_num)
  rw [add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (hW₂.trans hW₄) hb') hv'

private theorem exists_bound_latticeDampedTransport_spatial_inputs
    {a : ℝ} {Λ : ℕ} {S : Set (ℝ × ℝ)}
    (ha : 0 ≤ a) (hΛ : 0 < Λ) (j b c : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {g : WaveLattice → ProfilePoint → ℝ} {M : ℝ},
      0 ≤ M → (∀ q, ContinuousOn (g q) (profileDomain a)) →
      (∀ q, ∀ z ∈ profileDomain a,
        (latticeWeight q ^ (j + 2 * c) * profileSlowWeight S b c z) * |g q z| ≤ M) →
      ∀ q, q.1 ≠ 0 → ∀ z ∈ profileDomain a,
        (latticeWeight q ^ j * profileSlowWeight S b c z) *
          |latticeDampedTransport Λ a g q z| ≤ C * M := by
  obtain ⟨C, hC, htransport⟩ := exists_nonneg_abs_latticeDampedTransport_mul_weights_le b c
  refine ⟨C * (1 + (Λ : ℝ) / 2) ^ c, by positivity, ?_⟩
  intro g M hM hg hbound q hq z hz
  let r (z : ProfilePoint) : ProfilePoint := (max a z.1, z.2)
  have hr : Continuous r := (continuous_const.max continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo r univ (profileDomain a) :=
    fun z _ ↦ ⟨le_max_left a z.1, mem_univ _⟩
  have hr_eq : EqOn r id (profileDomain a) := fun z hz ↦ Prod.ext (max_eq_right hz.1) rfl
  have hglobal (q : WaveLattice) (_ : q.1 ≠ 0) : Continuous (g q ∘ r) :=
    continuousOn_univ.mp ((hg q).comp hr.continuousOn hmaps)
  have heq : latticeDampedTransport Λ a (fun m ↦ g m ∘ r) q z =
      latticeDampedTransport Λ a g q z := by
    unfold latticeDampedTransport dampedTransport dampedIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    have htz : (t, z.2 - (z.1 - t) • latticeVelocity Λ q.1) ∈ profileDomain a := by
      have h := ht.1
      rw [min_eq_left hz.1] at h
      exact ⟨h, mem_univ _⟩
    exact congrArg (fun x ↦ Real.exp (-planarNormSq (latticeVelocity Λ q.1) * (z.1 - t)) * g q x)
      (hr_eq htz)
  have hsource (m : WaveLattice) (_ : m.1 ≠ 0) (t : ℝ) (ht : t ∈ Icc a z.1)
      (y : ℝ × ℝ) :
      |(g m ∘ r) (t, y)| * (1 + t) ^ b * (1 + Metric.infDist y S) ^ c *
        latticeWeight m ^ ((j : ℤ) + 2 * (c : ℤ)) ≤ M := by
    have hty : (t, y) ∈ profileDomain a := ⟨ht.1, mem_univ _⟩
    have hexp : ((j + 2 * c : ℕ) : ℤ) = (j : ℤ) + 2 * (c : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [Function.comp_apply, hr_eq hty, id_eq, ← hexp, zpow_natCast]
    have h := hbound m (t, y) hty
    simp only [profileSlowWeight, abs_of_nonneg (ha.trans ht.1)] at h
    calc
      _ = (latticeWeight m ^ (j + 2 * c) * ((1 + t) ^ b * (1 + Metric.infDist y S) ^ c)) *
          |g m (t, y)| := by ring
      _ ≤ M := h
  have h := htransport (q := (j : ℤ)) hΛ ha hM (Metric.lipschitz_infDist_pt S)
    (fun _ ↦ Metric.infDist_nonneg) hglobal hsource q hq z.1
    (show z.1 ∈ Icc a z.1 from ⟨hz.1, le_rfl⟩) z.2
  rw [zpow_natCast, Prod.mk.eta, heq] at h
  simp only [profileSlowWeight, abs_of_nonneg (ha.trans hz.1)]
  calc
    _ = |latticeDampedTransport Λ a g q z| * (1 + z.1) ^ b *
        (1 + Metric.infDist z.2 S) ^ c * latticeWeight q ^ j := by ring
    _ ≤ C * M * (1 + (Λ : ℝ) / 2) ^ c := h
    _ = _ := by ring

private theorem weight_mul_abs_le_of_higher_lattice_weight
    (S : Set (ℝ × ℝ)) (q : WaveLattice) (z : ProfilePoint) (p d b c : ℕ) (x : ℝ) :
    (latticeWeight q ^ p * profileSlowWeight S b c z) * |x| ≤
      (latticeWeight q ^ (p + d) * profileSlowWeight S b c z) * |x| := by
  have hW := one_le_lattice_weight q
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hW) _) (one_le_pow₀ hW))
      (zero_le_one.trans (one_le_profile_slow_weight S b c z))) (abs_nonneg x)

/-- Weighted bounds through order `n` for a smooth real source control every order-`n`
coordinate word of the lattice damped integral at nonzero angular modes. The
spatial weight costs `2 * c` lattice powers and the time derivatives cost at most
`4 * n` more. The bound is uniform on the entire forward half-space. -/
theorem exists_bound_latticeDampedTransport_coordinate_word
    {a : ℝ} {Λ : ℕ} {S : Set (ℝ × ℝ)} {g : WaveLattice → ProfilePoint → ℝ}
    (ha : 0 ≤ a) (hΛ : 0 < Λ)
    (hg : ∀ q, ContDiffOn ℝ ∞ (g q) (profileDomain a)) (n j b c : ℕ)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ k ≤ n, ∀ (w : ProfileCoordinateWord k) q, ∀ z ∈ profileDomain a,
      (latticeWeight q ^ (j + 4 * n + 2 * c) * profileSlowWeight S b c z) *
        |coordinateWordWithin (profileDomain a) (g q) w z| ≤ M) :
    ∃ B ≥ (0 : ℝ), ∀ q, q.1 ≠ 0 → ∀ z ∈ profileDomain a, ∀ w : ProfileCoordinateWord n,
      (latticeWeight q ^ j * profileSlowWeight S b c z) *
        |coordinateWordWithin (profileDomain a) (latticeDampedTransport Λ a g q) w z| ≤ B := by
  let p := j + 4 * n
  obtain ⟨T, _, htransport⟩ :=
    exists_bound_latticeDampedTransport_spatial_inputs (S := S) ha hΛ p b c
  let D := (1 + 2 * ((Λ : ℝ) / 2) ^ 2 + 2 * ((Λ : ℝ) / 2)) ^ n
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let K := max M (T * M)
  have hK : 0 ≤ K := hM.trans (le_max_left _ _)
  refine ⟨D * K, mul_nonneg hD hK, fun q hq z hz w ↦ ?_⟩
  let W := latticeWeight q ^ p * profileSlowWeight S b c z
  have hL : 0 < latticeWeight q := zero_lt_one.trans_le (one_le_lattice_weight q)
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg hL.le _)
    (zero_le_one.trans (one_le_profile_slow_weight S b c z))
  have hsp (k : ℕ) (hk : k ≤ n) (r : ProfileCoordinateWord k) :
      W * |latticeDampedTransport Λ a
        (fun m ↦ coordinateWordWithin (profileDomain a) (g m) r) q z| ≤ K := by
    have hAb := htransport hM
      (fun m ↦ (contDiffOn_directionalWordWithin_profile (hg m)
        (fun i ↦ profileCoordinateVector (r i))).continuousOn) (hbound k hk r)
    exact (hAb q hq z hz).trans (le_max_right M (T * M))
  have hforcing (k : ℕ) (hk : k < n) (r : ProfileCoordinateWord k) :
      W * |coordinateWordWithin (profileDomain a) (g q) r z| ≤ K :=
    (weight_mul_abs_le_of_higher_lattice_weight S q z p (2 * c) b c _).trans
      ((hbound k hk.le r q z hz).trans (le_max_left _ _))
  have hword := mul_abs_coordinateWordWithin_dampedTransport_le (le_refl a)
    (planarNormSq (latticeVelocity Λ q.1)) (latticeVelocity Λ q.1) (hg q) hz hW hK
    (fun k hk r _ ↦ hsp k hk r) hforcing w
  change W * |coordinateWordWithin (profileDomain a) (latticeDampedTransport Λ a g q) w z| ≤ _ at hword
  have hfactor :
      (1 + |planarNormSq (latticeVelocity Λ q.1)| + 2 * ‖latticeVelocity Λ q.1‖) ^ n ≤
        D * latticeWeight q ^ (4 * n) := transport_word_factor_le Λ q n
  have h := hword.trans (mul_le_mul_of_nonneg_right hfactor hK)
  apply le_of_mul_le_mul_right _ (pow_pos hL (4 * n))
  change ((latticeWeight q ^ j * profileSlowWeight S b c z) *
    |coordinateWordWithin (profileDomain a) (latticeDampedTransport Λ a g q) w z|) *
      latticeWeight q ^ (4 * n) ≤ _
  dsimp only [W, p] at h
  rw [pow_add] at h
  exact (le_of_eq (by ac_rfl)).trans (h.trans_eq (by ac_rfl))

private theorem IncidentLabels.scale_pos {N Λ : ℕ} (labels : IncidentLabels N Λ) : 0 < Λ := by
  by_contra! h
  have hN : 0 < N := by
    have hp := labels.P_pos
    rw [labels.P_eq] at hp
    exact Nat.pos_of_ne_zero (fun hn ↦ by simp only [hn, mul_zero, lt_irrefl] at hp)
  let i : AngularIndex N := Sum.inl ⟨0, hN⟩
  have hr := labels.radial_eq i
  have hzero : Λ = 0 := Nat.eq_zero_of_le_zero h
  subst Λ
  have hz : quadValue (labels.q i).2 = 0 := by
    simp only [Nat.cast_zero, angularRadial, angularWaveVector, zero_smul, radialFrequency,
      planarNormSq, Prod.fst_zero, Prod.snd_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, zero_div] at hr
    exact (div_eq_zero_iff.mp hr).resolve_right (Nat.cast_ne_zero.mpr labels.d_pos.ne')
  apply labels.radial_ne_zero i
  apply quad_value_injective
  simpa only [quadValue, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, add_zero] using hz

/-- With zero data at a nonnegative initial time, off-incident damped transport
preserves smoothness and rapid decay in time, distance to the reference set, and
the lattice index, including for derivatives at the initial slice. -/
theorem IncidentLabels.rapidProfile_offIncidentDampedTransport {N Λ : ℕ}
    (labels : IncidentLabels N Λ) {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (ha : 0 ≤ a) (hf : RapidProfile a S f) :
    RapidProfile a S (labels.offIncidentDampedTransport a f) := by
  classical
  have hu := labels.contDiffOn_offIncidentDampedTransport (le_refl a) (fun q _ ↦ hf.1 q)
  apply rapidProfile_iff_coordinate_word_bounds.mpr
  refine ⟨hu, fun n j b c ↦ ?_⟩
  let p := j + 4 * n + 2 * c
  have hsource := (rapidProfile_iff_coordinate_word_bounds.mp hf).2
  choose M hM using fun k ↦ hsource k p b c
  let A := ∑ k ∈ Finset.range (n + 1), max 0 (M k)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)
  have hbound (k : ℕ) (hk : k ≤ n) (w : ProfileCoordinateWord k) (q : WaveLattice)
      (z : ProfilePoint) (hz : z ∈ profileDomain a) :
      (latticeWeight q ^ p * profileSlowWeight S b c z) *
        ‖coordinateWordWithin (profileDomain a) (fun y ↦ f y q) w z‖ ≤ A :=
    (hM k z hz q w).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun i _ ↦ le_max_left 0 (M i))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))
  have hweight (q : WaveLattice) (z : ProfilePoint) (e : ℕ) :
      0 ≤ latticeWeight q ^ e * profileSlowWeight S b c z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
      (zero_le_one.trans (one_le_profile_slow_weight S b c z))
  obtain ⟨R, hR, hRe⟩ := exists_bound_latticeDampedTransport_coordinate_word ha labels.scale_pos
    (g := fun q z ↦ (f z q).re)
    (fun q ↦ Complex.reCLM.contDiff.comp_contDiffOn (hf.1 q)) n j b c hA (by
      intro k hk w q z hz
      rw [coordinate_word_within_re (uniqueDiffOn_profile_domain a) (hf.1 q) w hz]
      exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hweight q z p)).trans
        (hbound k hk w q z hz))
  obtain ⟨I, hI, hIm⟩ := exists_bound_latticeDampedTransport_coordinate_word ha labels.scale_pos
    (g := fun q z ↦ (f z q).im)
    (fun q ↦ Complex.imCLM.contDiff.comp_contDiffOn (hf.1 q)) n j b c hA (by
      intro k hk w q z hz
      rw [coordinate_word_within_im (uniqueDiffOn_profile_domain a) (hf.1 q) w hz]
      exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (hweight q z p)).trans
        (hbound k hk w q z hz))
  refine ⟨R + I, fun z hz q w ↦ ?_⟩
  by_cases hq : q ∈ labels.offIncidentResonances
  · have hangular : q.1 ≠ 0 := hq.1.1
    simp only [labels.offIncidentDampedTransport_apply_of_mem a f _ hq]
    have hs := uniqueDiffOn_profile_domain a
    have hsm := contDiffOn_complexDampedTransport (le_refl a)
      (planarNormSq (latticeVelocity Λ q.1)) (latticeVelocity Λ q.1) (hf.1 q)
    have hreal := coordinate_word_within_re hs hsm w hz
    have himag := coordinate_word_within_im hs hsm w hz
    simp only [complexDampedTransport_re] at hreal
    simp only [complexDampedTransport_im] at himag
    apply (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (hweight q z j)).trans
    rw [mul_add, ← hreal, ← himag]
    exact add_le_add (hRe q hangular z hz w) (hIm q hangular z hz w)
  · rw [coordinate_word_within_eq_iteratedFDerivWithin (uniqueDiffOn_profile_domain a) (hu q) w hz]
    simp only [labels.offIncidentDampedTransport_apply_of_notMem a f _ hq,
      iteratedFDerivWithin_fun_zero, zero_apply, norm_zero, mul_zero]
    exact add_nonneg hR hI

end NLW
