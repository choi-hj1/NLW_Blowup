module

public import NLW.Angular.DampedWithin
public import NLW.Angular.HigherPatching
public import NLW.Angular.LatticeVelocity
public import NLW.Angular.ProfileTail
public import NLW.Angular.TaperJets

import NLW.Angular.ChartSourceJets
import NLW.Angular.SupportTail
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exterior jets of the tapered inward source

A power-scale separation from the initial support absorbs arbitrary fixed
polynomial losses. In the joint heat source the subtraction of the slow
logarithmic coefficient leaves a small factor in every product.
-/

public section

open Set Metric
open scoped ContDiff BigOperators

namespace NLW

open SlowProfile

/-- A fixed polynomial loss is absorbed by `m` distance weights as soon as
`loss + A ≤ b * m`. This applies equally to derivative and counting losses. -/
theorem rpow_mul_div_pow_le_of_taper_separation
    {ε b c r loss A : ℝ} {m : ℕ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hc : 0 < c) (hr : c * ε ^ (-b) ≤ r) (hm : loss + A ≤ b * (m : ℝ)) :
    ε ^ (-loss) / r ^ m ≤ c⁻¹ ^ m * ε ^ A := by
  have he : 0 < ε ^ (-b) := Real.rpow_pos_of_pos hε _
  have hcr : 0 < c * ε ^ (-b) := mul_pos hc he
  calc
    _ ≤ ε ^ (-loss) / (c * ε ^ (-b)) ^ m :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hε.le _) (pow_pos hcr _)
        (pow_le_pow_left₀ hcr.le hr _)
    _ = c⁻¹ ^ m * ε ^ (b * (m : ℝ) - loss) := by
      rw [mul_pow, inv_pow]
      have hp : (ε ^ (-b)) ^ m = ε ^ (-b * (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      rw [hp, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hε.le, mul_left_comm,
        ← Real.rpow_add hε]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only [hm]))
      (pow_nonneg (inv_nonneg.mpr hc.le) _)

/-- Absolute chart jets at a power-scale spatial gap, after charging the
polynomial growth of the input seminorm and any additional fixed loss. -/
theorem summable_and_tsum_profile_weighted_jet_le_of_taper_separation
    {a ε b c L A C : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    {n j u v m : ℕ} {z : ProfilePoint}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hgap : c * ε ^ (-b) ≤ 1 + infDist z.2 S) (hm : L + A ≤ b * (m : ℝ))
    (hjets : ∀ q, profileWeightedJet a S f n (j + 8) u (v + m) z q ≤ C * ε ^ (-L)) :
    Summable (profileWeightedJet a S f n j u v z) ∧
      (∑' q, profileWeightedJet a S f n j u v z q) ≤
        C * profileJetLatticeConstant * c⁻¹ ^ m * ε ^ A := by
  have hr : 0 < c * ε ^ (-b) := mul_pos hc (Real.rpow_pos_of_pos hε _)
  obtain ⟨hs, ht⟩ := summable_and_tsum_profile_weighted_jet_le_of_seminorm hr hgap hjets
  refine ⟨hs, ht.trans ?_⟩
  have hQ : 0 ≤ profileJetLatticeConstant := tsum_nonneg fun _ ↦ by positivity
  calc
    _ = (C * profileJetLatticeConstant) * (ε ^ (-L) / (c * ε ^ (-b)) ^ m) := by ring
    _ ≤ (C * profileJetLatticeConstant) * (c⁻¹ ^ m * ε ^ A) :=
      mul_le_mul_of_nonneg_left
        (rpow_mul_div_pow_le_of_taper_separation hε hε₁ hc le_rfl hm) (mul_nonneg hC hQ)
    _ = _ := by ring

/-- The frequency-weighted norm of one slow jet of a bundled Fourier profile. -/
noncomputable def slowProfileJetNorm {a : ℝ} (u : SlowProfile a)
    (z : profileDomain a) (n j : ℕ) (q : WaveLattice) : ℝ :=
  latticeWeight q ^ j *
    ‖iteratedFDerivWithin ℝ n (fun w ↦ u.representative w q) (profileDomain a) z‖

private theorem norm_within_mul_le_of_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} {f g : E → ℂ} {n : ℕ} {U V : ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hU : 0 ≤ U) (hf' : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k f s x‖ ≤ U)
    (hg' : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k g s x‖ ≤ V) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y * g y) s x‖ ≤ 2 ^ n * (U * V) := by
  have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx (by simp)).trans ?_
  rw [← hchoose, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hf' i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (hg' _ (Nat.sub_le _ _)) (norm_nonneg _) hU) (Nat.cast_nonneg _)

private theorem slowProfileJetNorm_mul_le {a : ℝ} (u v : SlowProfile a)
    (z : profileDomain a) (n j : ℕ) (q : WaveLattice) {U V : ℝ} (hU : 0 ≤ U)
    (hu : ∀ k ≤ n, ∀ p, slowProfileJetNorm u z k (j + 8) p ≤ U)
    (hv : ∀ k ≤ n, ∀ p, slowProfileJetNorm v z k j p ≤ V) :
    slowProfileJetNorm (u * v) z n j q ≤ 2 ^ n * (U * V) * profileJetLatticeConstant := by
  let f := u.representative
  let g := v.representative
  let s := profileDomain a
  have hf := u.locallyRapid_representative
  have hg := v.locallyRapid_representative
  let p (m : WaveLattice) := iteratedFDerivWithin ℝ n
    (fun w ↦ f w m * g w (q - m)) s z
  have hp : Summable (fun m ↦ ‖p m‖) := hf.summable_norm_conv_jet hg n q z.property
  have hw (m : WaveLattice) : 0 < latticeWeight m := zero_lt_one.trans_le (one_le_lattice_weight m)
  have hpoint (m : WaveLattice) :
      latticeWeight q ^ j * ‖p m‖ ≤ (2 ^ n * (U * V)) * (latticeWeight m)⁻¹ ^ 8 := by
    have hUden : 0 < latticeWeight m ^ (j + 8) := pow_pos (hw m) _
    have hu' (k : ℕ) (hk : k ≤ n) :
        ‖iteratedFDerivWithin ℝ k (fun w ↦ f w m) s z‖ ≤ U / latticeWeight m ^ (j + 8) :=
      (le_div_iff₀ hUden).2 (by simpa only [slowProfileJetNorm, mul_comm] using hu k hk m)
    have hv' (k : ℕ) (hk : k ≤ n) :
        ‖iteratedFDerivWithin ℝ k (fun w ↦ g w (q - m)) s z‖ ≤ V / latticeWeight (q - m) ^ j :=
      (le_div_iff₀ (pow_pos (hw _) _)).2
        (by simpa only [slowProfileJetNorm, mul_comm] using hv k hk (q - m))
    have hbound := norm_within_mul_le_of_bounds (uniqueDiffOn_profile_domain a) z.property
      (hf.contDiffOn m) (hg.contDiffOn (q - m)) (div_nonneg hU hUden.le) hu' hv'
    have hweight : latticeWeight q ≤ latticeWeight m * latticeWeight (q - m) := by
      simpa only [add_comm m, sub_add_cancel] using lattice_weight_add_le_mul m (q - m)
    calc
      _ ≤ (latticeWeight m * latticeWeight (q - m)) ^ j * ‖p m‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw q).le hweight _) (norm_nonneg _)
      _ ≤ (latticeWeight m * latticeWeight (q - m)) ^ j *
          (2 ^ n * ((U / latticeWeight m ^ (j + 8)) * (V / latticeWeight (q - m) ^ j))) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg (mul_pos (hw _) (hw _)).le _)
      _ = (2 ^ n * (U * V)) * (latticeWeight m)⁻¹ ^ 8 := by
        rw [mul_pow, pow_add, inv_pow]
        field_simp [(hw m).ne', (hw (q - m)).ne']
  unfold slowProfileJetNorm
  rw [(u * v).iteratedFDerivWithin_representative_eq (fun w ↦ latticeConv (f w) (g w))
    (fun w m ↦ by
      dsimp only [f, g]
      rw [SlowProfile.mul_apply, funext (u.representative_apply w),
        funext (v.representative_apply w)]) n z q, hf.iteratedFDerivWithin_conv hg n q z.property]
  change latticeWeight q ^ j * ‖∑' m, p m‖ ≤ _
  calc
    _ ≤ latticeWeight q ^ j * ∑' m, ‖p m‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hp) (pow_nonneg (hw q).le _)
    _ = ∑' m, latticeWeight q ^ j * ‖p m‖ := (hp.tsum_mul_left _).symm
    _ ≤ ∑' m, (2 ^ n * (U * V)) * (latticeWeight m)⁻¹ ^ 8 :=
      (hp.mul_left _).tsum_le_tsum hpoint (summable_inv_lattice_weight_pow_eight.mul_left _)
    _ = _ := by rw [tsum_mul_left, profileJetLatticeConstant]

private theorem slowProfileJetNorm_sub_le {a : ℝ} (u v : SlowProfile a)
    (z : profileDomain a) (n j : ℕ) (q : WaveLattice) :
    slowProfileJetNorm (u - v) z n j q ≤
      slowProfileJetNorm u z n j q + slowProfileJetNorm v z n j q := by
  unfold slowProfileJetNorm
  rw [(u - v).iteratedFDerivWithin_representative_eq
    (fun w m ↦ u.representative w m - v.representative w m)
    (fun w m ↦ by simp only [SlowProfile.representative_apply, ← SlowProfile.eval_apply,
      map_sub, RapidSeries.sub_apply]) n z q,
    fun_iteratedFDerivWithin_sub_apply
      (((u.locallyRapid_representative.contDiffOn q).contDiffWithinAt z.property).of_le (by simp))
      (((v.locallyRapid_representative.contDiffOn q).contDiffWithinAt z.property).of_le (by simp))
      (uniqueDiffOn_profile_domain a) z.property, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)

private theorem slowProfileJetNorm_add_le {a : ℝ} (u v : SlowProfile a)
    (z : profileDomain a) (n j : ℕ) (q : WaveLattice) :
    slowProfileJetNorm (u + v) z n j q ≤
      slowProfileJetNorm u z n j q + slowProfileJetNorm v z n j q := by
  unfold slowProfileJetNorm
  rw [(u + v).iteratedFDerivWithin_representative_eq
    (fun w m ↦ u.representative w m + v.representative w m)
    (fun w m ↦ by simp only [SlowProfile.representative_apply, SlowProfile.add_apply]) n z q,
    fun_iteratedFDerivWithin_add_apply
      (((u.locallyRapid_representative.contDiffOn q).contDiffWithinAt z.property).of_le (by simp))
      (((v.locallyRapid_representative.contDiffOn q).contDiffWithinAt z.property).of_le (by simp))
      (uniqueDiffOn_profile_domain a) z.property, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)

section UniformJets

variable {ι : Type*} {a ε : ι → ℝ} {z : ∀ k, profileDomain (a k)} {N : ℕ}

/- The auxiliary estimates concern a common set of evaluation points. The chart
index, scale, and time may all vary among those points. -/
private def JetBound (z : ∀ k, profileDomain (a k)) (ε : ι → ℝ) (N : ℕ)
    (U : ∀ k, SlowProfile (a k)) (p : ℝ) : Prop :=
  ∀ j : ℕ, ∃ C ≥ (0 : ℝ), ∀ k n, n ≤ N → ∀ q,
    slowProfileJetNorm (U k) (z k) n j q ≤ C * ε k ^ p

private theorem JetBound.add {U V : ∀ k, SlowProfile (a k)} {p : ℝ}
    (hU : JetBound z ε N U p) (hV : JetBound z ε N V p) :
    JetBound z ε N (U + V) p := by
  intro j
  obtain ⟨C, hC, hU⟩ := hU j
  obtain ⟨D, hD, hV⟩ := hV j
  refine ⟨C + D, add_nonneg hC hD, fun k n hn q ↦ ?_⟩
  rw [add_mul]
  exact (slowProfileJetNorm_add_le _ _ _ _ _ _).trans (add_le_add (hU k n hn q) (hV k n hn q))

private theorem JetBound.sub {U V : ∀ k, SlowProfile (a k)} {p : ℝ}
    (hU : JetBound z ε N U p) (hV : JetBound z ε N V p) :
    JetBound z ε N (U - V) p := by
  intro j
  obtain ⟨C, hC, hU⟩ := hU j
  obtain ⟨D, hD, hV⟩ := hV j
  refine ⟨C + D, add_nonneg hC hD, fun k n hn q ↦ ?_⟩
  rw [add_mul]
  exact (slowProfileJetNorm_sub_le _ _ _ _ _ _).trans (add_le_add (hU k n hn q) (hV k n hn q))

private theorem JetBound.mul {U V : ∀ k, SlowProfile (a k)} {p r : ℝ}
    (hε : ∀ k, 0 < ε k) (hU : JetBound z ε N U p) (hV : JetBound z ε N V r) :
    JetBound z ε N (U * V) (p + r) := by
  intro j
  obtain ⟨C, hC, hU⟩ := hU (j + 8)
  obtain ⟨D, hD, hV⟩ := hV j
  have hQ : 0 ≤ profileJetLatticeConstant := tsum_nonneg fun _ ↦ by positivity
  refine ⟨2 ^ N * (C * D) * profileJetLatticeConstant, by positivity, fun k n hn q ↦ ?_⟩
  have hp := Real.rpow_nonneg (hε k).le p
  have hr := Real.rpow_nonneg (hε k).le r
  refine (slowProfileJetNorm_mul_le _ _ _ _ _ _ (mul_nonneg hC hp)
    (fun l hl ↦ hU k l (hl.trans hn)) (fun l hl ↦ hV k l (hl.trans hn))).trans ?_
  rw [Real.rpow_add (hε k)]
  calc
    _ ≤ 2 ^ N * (C * ε k ^ p * (D * ε k ^ r)) * profileJetLatticeConstant :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
          (mul_nonneg (mul_nonneg hC hp) (mul_nonneg hD hr))) hQ
    _ = _ := by ring

private theorem jetBound_zero (p : ℝ) : JetBound z ε N 0 p := by
  intro j
  refine ⟨0, le_rfl, fun k n _ q ↦ ?_⟩
  simp only [slowProfileJetNorm, Pi.zero_apply]
  rw [(0 : SlowProfile (a k)).iteratedFDerivWithin_representative_eq (fun _ _ ↦ 0)
    (fun w m ↦ (SlowProfile.zero_apply w m).symm) n (z k) q]
  simp only [iteratedFDerivWithin_fun_zero, norm_zero, mul_zero, zero_mul, le_refl]

private theorem jetBound_sum {σ : Type*} (s : Finset σ) (U : σ → ∀ k, SlowProfile (a k))
    (p : ℝ) (h : ∀ l ∈ s, JetBound z ε N (U l) p) :
    JetBound z ε N (∑ l ∈ s, U l) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using jetBound_zero (z := z) (ε := ε) (N := N) p
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (h l (Finset.mem_insert_self _ _)).add (ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx)))

private theorem jetBound_algebraMap (r : ℚ) :
    JetBound z ε N (fun k ↦ algebraMap ℚ (SlowProfile (a k)) r) 0 := by
  classical
  intro j
  have hC : 0 ≤ latticeWeight 0 ^ j * ‖(r : ℂ)‖ :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight 0)) _) (norm_nonneg _)
  refine ⟨_, hC, fun k n _ q ↦ ?_⟩
  unfold slowProfileJetNorm
  rw [(algebraMap ℚ (SlowProfile (a k)) r).iteratedFDerivWithin_representative_eq
    (fun _ m ↦ (r : ℂ) * latticeDelta m) (fun _ _ ↦ rfl) n (z k) q, Real.rpow_zero, mul_one]
  by_cases hq : q = 0
  · subst q
    cases n with
    | zero =>
      simp only [norm_iteratedFDerivWithin_zero, latticeDelta, ite_true, mul_one, le_refl]
    | succ n =>
      simpa only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero, mul_zero] using hC
  · simp only [latticeDelta, ite_eq_right hq, mul_zero, iteratedFDerivWithin_fun_zero, norm_zero]
    positivity

private theorem jetBound_cauchyPowCoeff {R : ℕ → ∀ k, SlowProfile (a k)} {B : ℝ}
    (hε : ∀ k, 0 < ε k) (hR : ∀ j, JetBound z ε N (R j) B) (l i : ℕ) :
    JetBound z ε N (fun k ↦ cauchyPowCoeff (fun j ↦ R j k) l i) ((l : ℝ) * B) := by
  induction l generalizing i with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, cauchyPowCoeff_zero]
    split
    · simpa only [map_one] using jetBound_algebraMap (z := z) (ε := ε) (N := N) 1
    · exact jetBound_zero 0
  | succ l ih =>
    have h := jetBound_sum (z := z) (ε := ε) (N := N) (Finset.range (i + 1))
      (fun j ↦ R j * fun k ↦ cauchyPowCoeff (fun u ↦ R u k) l (i - j))
      (B + (l : ℝ) * B) (fun j _ ↦ (hR j).mul hε (ih (i - j)))
    have hp : ((l + 1 : ℕ) : ℝ) * B = B + (l : ℝ) * B := by push_cast; ring
    rw [hp]
    convert h using 1
    funext k
    simp only [cauchyPowCoeff_succ, Finset.sum_apply, Pi.mul_apply]

private theorem jetBound_cauchyPowCoeff_sub {R T : ℕ → ∀ k, SlowProfile (a k)} {B D : ℝ}
    (hε : ∀ k, 0 < ε k) (hR : ∀ j, JetBound z ε N (R j) B)
    (hT : ∀ j, JetBound z ε N (T j) B)
    (hRT : ∀ j, JetBound z ε N (R j - T j) D) (l i : ℕ) :
    JetBound z ε N (fun k ↦ cauchyPowCoeff (fun j ↦ R j k) (l + 1) i -
      cauchyPowCoeff (fun j ↦ T j k) (l + 1) i) (D + (l : ℝ) * B) := by
  induction l generalizing i with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    convert hRT i using 1
    funext k
    change cauchyPowCoeff (fun j ↦ R j k) 1 i - cauchyPowCoeff (fun j ↦ T j k) 1 i = _
    simp only [cauchyPowCoeff_one, Pi.sub_apply]
  | succ l ih =>
    let P (j : ℕ) (k : ι) := cauchyPowCoeff (fun u ↦ R u k) (l + 1) (i - j)
    let Q (j : ℕ) (k : ι) := cauchyPowCoeff (fun u ↦ T u k) (l + 1) (i - j)
    have hp₂ : B + (D + (l : ℝ) * B) = D + ((l + 1 : ℕ) : ℝ) * B := by push_cast; ring
    have h := jetBound_sum (z := z) (ε := ε) (N := N) (Finset.range (i + 1))
      (fun j ↦ (R j - T j) * P j + T j * (P j - Q j)) (D + ((l + 1 : ℕ) : ℝ) * B)
      (fun j _ ↦ ((hRT j).mul hε (jetBound_cauchyPowCoeff hε hR (l + 1) (i - j))).add
        (hp₂ ▸ (hT j).mul hε (ih (i - j))))
    convert h using 1
    funext k
    simp only [cauchyPowCoeff_succ (l := l + 1), ← Finset.sum_sub_distrib, Finset.sum_apply,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    change R j k * P j k - T j k * Q j k =
      (R j k - T j k) * P j k + T j k * (P j k - Q j k)
    ring

private theorem jetBound_log_difference {R T : ℕ → ∀ k, SlowProfile (a k)} {B : ℝ}
    (hε : ∀ k, 0 < ε k)
    (hR : ∀ j, JetBound z ε N (R j) B) (hT : ∀ j, JetBound z ε N (T j) B)
    (hRT : ∀ d j, JetBound z ε N (R j - T j) d) (i : ℕ) (A : ℝ) :
    JetBound z ε N (fun k ↦ logCoeff 1 (fun j ↦ R j k) i -
      logCoeff 1 (fun j ↦ T j k) i) A := by
  let W (l : ℕ) (k : ι) := algebraMap ℚ (SlowProfile (a k)) ((-1 : ℚ) ^ l / (l : ℚ))
  let M (l : ℕ) (k : ι) :=
    cauchyPowCoeff (fun j ↦ R j k) l i - cauchyPowCoeff (fun j ↦ T j k) l i
  have h := jetBound_sum (z := z) (ε := ε) (N := N) (Finset.Ico 2 (i + 1))
    (fun l ↦ W l * M l) A (fun l hl ↦ by
      have hl' : 0 < l := (by omega : 0 < 2).trans_le (Finset.mem_Ico.mp hl).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl'.ne'
      have hm := jetBound_cauchyPowCoeff_sub (D := A - (m : ℝ) * B) hε hR hT
        (hRT _) m i
      rw [sub_add_cancel] at hm
      simpa only [zero_add] using
        (jetBound_algebraMap (z := z) (ε := ε) (N := N) ((-1 : ℚ) ^ (m + 1) / (m + 1 : ℕ))).mul hε hm)
  convert h using 1
  funext k
  simp only [logCoeff, one_mul, ← Finset.sum_sub_distrib, Finset.sum_apply,
    Pi.mul_apply, W, M, mul_sub]

private theorem jetBound_kappa_derivation {U : ∀ k, SlowProfile (a k)} {A : ℝ}
    (hU : JetBound z ε (N + 1) U A) :
    JetBound z ε N (fun k ↦ kappaDerivation (a k) (U k)) A := by
  intro j
  obtain ⟨C, hC, hb⟩ := hU j
  refine ⟨C, hC, fun k n hn q ↦ ?_⟩
  let u : ProfilePoint := (1, 0, 0)
  have hu : ‖u‖ = 1 := by simp [u, Prod.norm_def]
  have hs := uniqueDiffOn_profile_domain (a k)
  have hx := (z k).property
  have hdiff := (U k).locallyRapid_representative.contDiffOn q
  have hfd := hdiff.fderivWithin hs (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have h := norm_iteratedFDerivWithin_clm_apply_const (c := u) (n := n)
    (hfd.contDiffWithinAt hx) hs hx (by simp)
  unfold slowProfileJetNorm
  rw [(kappaDerivation (a k) (U k)).iteratedFDerivWithin_representative_eq
    (fun w m ↦ fderivWithin ℝ (fun v ↦ (U k).representative v m) (profileDomain (a k)) w u)
    (fun w m ↦ ((U k).directionalDerivation_apply u w m).symm) n (z k) q]
  rw [hu, one_mul, norm_iteratedFDerivWithin_fderivWithin hs hx] at h
  exact (mul_le_mul_of_nonneg_left h
    (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)).trans
      (hb k (n + 1) (Nat.succ_le_succ hn) q)

end UniformJets

/-- The bundled profile whose zero coefficient is the chart's oscillatory
correction. Its representative gives slow jets throughout the closed slab. -/
@[expose] noncomputable def inwardOscillatoryHeatProfile {a : ℝ} (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (i : ℕ) : SlowProfile a :=
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let H₀ := fun j ↦ SlowProfile.zeroMode (H j) (hH j)
  algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) *
    kappaDerivation a
      (logCoeff (SlowProfile.kappa a) (truncateProfile i (profileVelocity D F H₀ Gb)) i -
       logCoeff (SlowProfile.kappa a) (truncateProfile i (profileVelocity D 0 H₀ Gb)) i)

/-- The bundled correction agrees with the actual chart term of the global source. -/
theorem inwardOscillatoryHeatProfile_apply_zero {a : ℝ} (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (i : ℕ) (z : profileDomain a) :
    inwardOscillatoryHeatProfile P d Λ c ℓ F H hH i z 0 =
      inwardOscillatoryHeatSource P d Λ c ℓ F H hH i z := by
  unfold inwardOscillatoryHeatProfile inwardOscillatoryHeatSource inwardJointHeatSource
  rw [← Algebra.smul_def, SlowProfile.rat_smul_apply,
    show (((1 / 2 : ℚ) : ℂ)) = 1 / 2 by norm_num, one_div, div_eq_mul_inv, mul_comm]

/-- The velocity difference used in the distance-weighted input bound
contains only oscillatory potentials, including after time scaling and
truncation. -/
theorem kappa_mul_truncateProfile_velocity_sub_slow {a : ℝ}
    (D : ProfileOperators (SlowProfile a)) (F H G : ℕ → SlowProfile a) (i j : ℕ) :
    kappa a * truncateProfile i (profileVelocity D F H G) j -
      kappa a * truncateProfile i (profileVelocity D 0 H G) j =
        kappa a * truncateProfile i (profileVelocity D F 0 0) j := by
  rw [← mul_sub]
  by_cases hj : j < i
  · simp only [truncateProfile, ite_eq_left hj, profileVelocity_sub_slow]
  · simp only [truncateProfile, ite_eq_right hj, sub_self]

/-- Separation of the oscillatory part of the time-scaled earlier velocities
forces the actual oscillatory logarithmic correction to be small to every
algebraic order. The seminorm constants are common to all evaluation points.
The time derivative in the source uses one additional input jet. -/
theorem exists_slowProfileJetNorm_inwardOscillatoryHeatProfile_le
    {ι : Type*} {a ε : ι → ℝ} (z : ∀ k, profileDomain (a k))
    (P d Λ i N : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (F : ∀ k, ℕ → SlowProfile (a k)) (H : ι → ℕ → ProfilePoint → ℂ)
    (hH : ∀ k j, ContDiffOn ℝ ∞ (H k j) (profileDomain (a k)))
    (S : ι → Set (ℝ × ℝ)) {b δ B L : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k ≤ 1)
    (hgap : ∀ k, δ * ε k ^ (-b) ≤ 1 + infDist (z k).val.2 (S k)) :
    let R := fun j k ↦ SlowProfile.kappa (a k) * truncateProfile i
      (profileVelocity (inwardProfileOperators (a k) P d Λ) (F k)
        (fun l ↦ SlowProfile.zeroMode (H k l) (hH k l)) (radialPotentialCoeff (a k) c ℓ)) j
    let T := fun j k ↦ SlowProfile.kappa (a k) * truncateProfile i
      (profileVelocity (inwardProfileOperators (a k) P d Λ) 0
        (fun l ↦ SlowProfile.zeroMode (H k l) (hH k l)) (radialPotentialCoeff (a k) c ℓ)) j
    (∀ j < i, ∀ w : ℕ, ∃ C ≥ (0 : ℝ), ∀ k n, n ≤ N + 1 → ∀ q,
        slowProfileJetNorm (R j k) (z k) n w q ≤ C * ε k ^ B ∧
        slowProfileJetNorm (T j k) (z k) n w q ≤ C * ε k ^ B) →
    (∀ j < i, ∀ w m : ℕ, ∃ C ≥ (0 : ℝ), ∀ k n, n ≤ N + 1 → ∀ q,
        (1 + infDist (z k).val.2 (S k)) ^ m *
          slowProfileJetNorm (R j k - T j k) (z k) n w q ≤ C * ε k ^ (-L)) →
    ∀ (A : ℝ) (w : ℕ), ∃ C ≥ (0 : ℝ), ∀ k n, n ≤ N → ∀ q,
      slowProfileJetNorm (inwardOscillatoryHeatProfile P d Λ c ℓ (F k) (H k) (hH k) i)
        (z k) n w q ≤ C * ε k ^ A := by
  intro R T hpoly hrapid A w
  have hzero (j : ℕ) (hj : ¬ j < i) : R j = 0 ∧ T j = 0 := by
    constructor <;> funext k <;> simp only [R, T, truncateProfile, ite_eq_right hj, mul_zero, Pi.zero_apply]
  have hpoly' (j : ℕ) : JetBound z ε (N + 1) (R j) B ∧ JetBound z ε (N + 1) (T j) B := by
    by_cases hj : j < i
    · constructor <;> intro w
      · obtain ⟨C, hC, h⟩ := hpoly j hj w
        exact ⟨C, hC, fun k n hn q ↦ (h k n hn q).1⟩
      · obtain ⟨C, hC, h⟩ := hpoly j hj w
        exact ⟨C, hC, fun k n hn q ↦ (h k n hn q).2⟩
    · rw [(hzero j hj).1, (hzero j hj).2]
      exact ⟨jetBound_zero B, jetBound_zero B⟩
  have hrapid' (D : ℝ) (j : ℕ) : JetBound z ε (N + 1) (R j - T j) D := by
    by_cases hj : j < i
    · intro w
      obtain ⟨m, hm⟩ := exists_nat_ge ((L + D) / b)
      obtain ⟨C, hC, h⟩ := hrapid j hj w m
      refine ⟨C * δ⁻¹ ^ m, by positivity, fun k n hn q ↦ ?_⟩
      have hp : 0 < (1 + infDist (z k).val.2 (S k)) ^ m :=
        pow_pos (add_pos_of_pos_of_nonneg zero_lt_one infDist_nonneg) _
      have he : slowProfileJetNorm ((R j - T j) k) (z k) n w q ≤
          (C * ε k ^ (-L)) / (1 + infDist (z k).val.2 (S k)) ^ m :=
        (le_div_iff₀ hp).2 (by simpa only [Pi.sub_apply, mul_comm] using h k n hn q)
      refine he.trans ?_
      rw [mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (rpow_mul_div_pow_le_of_taper_separation
        (hε k) (hε₁ k) hδ (hgap k) (by rwa [mul_comm b, ← div_le_iff₀ hb])) hC
    · rw [(hzero j hj).1, (hzero j hj).2, sub_self]
      exact jetBound_zero D
  have hdiff := jetBound_log_difference hε (fun j ↦ (hpoly' j).1)
    (fun j ↦ (hpoly' j).2) hrapid' i A
  have hderiv := jetBound_kappa_derivation hdiff
  have hfinal := (jetBound_algebraMap (z := z) (ε := ε) (N := N) (1 / 2 : ℚ)).mul hε hderiv
  simpa only [zero_add, logCoeff, one_mul, inwardOscillatoryHeatProfile, R, T, Pi.mul_apply]
    using hfinal w

private theorem norm_within_comp_clm_le {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set G} {x : E} {f : G → ℂ} (L : E →L[ℝ] G) (hf : ContDiffOn ℝ ∞ f s)
    (hs : UniqueDiffOn ℝ s) (hpre : UniqueDiffOn ℝ (L ⁻¹' s)) (hx : L x ∈ s) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (f ∘ L) (L ⁻¹' s) x‖ ≤
      ‖iteratedFDerivWithin ℝ n f s (L x)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDerivWithin_comp_right hf hs hpre hx (by simp)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDerivWithin ℝ n f s (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)

private noncomputable def chartSpacetimeMap (p : UnitSphere) (J : ℝ) :
    ℝ × Space →L[ℝ] ProfilePoint :=
  (ContinuousLinearMap.fst ℝ ℝ Space).prod
    ((J • frameProjectionCLM p).comp (ContinuousLinearMap.snd ℝ ℝ Space))

private theorem chartSpacetimeMap_apply (p : UnitSphere) (J : ℝ) (x : ℝ × Space) :
    chartSpacetimeMap p J x = (x.1, frameProjection p (J • x.2)) := by
  change (x.1, J • frameProjectionCLM p x.2) = _
  rw [← map_smul, frameProjectionCLM_apply]

private theorem norm_chartSpacetimeMap_le (p : UnitSphere) {J : ℝ} (hJ : 1 ≤ J) :
    ‖chartSpacetimeMap p J‖ ≤ J := by
  rw [chartSpacetimeMap, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine max_le ((ContinuousLinearMap.norm_fst_le _ _ _).trans hJ) ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hJ)]
  simpa only [mul_one] using
    mul_le_mul (mul_le_mul_of_nonneg_left (norm_frameProjectionCLM_le_one p) (zero_le_one.trans hJ))
      (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) (mul_nonneg (zero_le_one.trans hJ) zero_le_one)

private theorem norm_within_chart_comp_le {a J : ℝ} {f : ProfilePoint → ℂ}
    (p : UnitSphere) (hJ : 1 ≤ J) (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    (x : ℝ × Space) (hx : a ≤ x.1) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun w : ℝ × Space ↦ f (w.1, frameProjection p (J • w.2)))
        (Ici a ×ˢ univ) x‖ ≤
      ‖iteratedFDerivWithin ℝ n f (profileDomain a) (x.1, frameProjection p (J • x.2))‖ * J ^ n := by
  let L := chartSpacetimeMap p J
  have hpre : L ⁻¹' profileDomain a = Ici a ×ˢ (univ : Set Space) := by
    ext w
    simp only [mem_preimage, L, chartSpacetimeMap_apply, profileDomain, mem_prod, mem_univ, and_true]
  have hx' : L x ∈ profileDomain a := by
    rw [← mem_preimage, hpre]
    exact ⟨hx, mem_univ _⟩
  have h := norm_within_comp_clm_le L hf (uniqueDiffOn_profile_domain a)
    (by rw [hpre]; exact (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ) hx' n
  rw [hpre] at h
  simp only [Function.comp_def, L, chartSpacetimeMap_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_chartSpacetimeMap_le p hJ) _) (norm_nonneg _))

/-- In ambient joint jets, the radial cutoff and its difference from a constant
cost at most `J^(2*N)` through order `N`, including projection back to the
chart. Taking the constant to be zero estimates the tapered field, and taking
it to be one estimates the taper error. -/
theorem exists_norm_iteratedFDerivWithin_packet_taper_mul_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a J D : ℝ}, 1 ≤ J → 1 ≤ D →
      ∀ (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J)
      (p : UnitSphere) (center : Space) (η : ℂ), ‖η‖ ≤ 1 →
      ∀ {f : ProfilePoint → ℂ}, ContDiffOn ℝ ∞ f (profileDomain a) →
      ∀ (x : ℝ × Space), a ≤ x.1 → ∀ {W : ℝ}, 0 ≤ W →
      (∀ n ≤ N,
        ‖iteratedFDerivWithin ℝ n f (profileDomain a) (x.1, frameProjection p (J • x.2))‖ ≤ W) →
      ∀ n ≤ N, ‖iteratedFDerivWithin ℝ n
        (fun w : ℝ × Space ↦ ((radialCutoff hr hrR (w.2 - center) : ℂ) - η) *
          f (w.1, frameProjection p (J • w.2))) (Ici a ×ˢ univ) x‖ ≤ C * J ^ (2 * N) * W := by
  obtain ⟨K, hK, hcut⟩ := exists_bound_iteratedFDeriv_radialCutoff_three_four N
  refine ⟨2 ^ N * (K + 1), by positivity, ?_⟩
  intro a J D hJ hD hr hrR p center η hη f hf x hx W hW hb n hn
  let s := Ici a ×ˢ (univ : Set Space)
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hx' : x ∈ s := ⟨hx, mem_univ _⟩
  let cutoff (y : Space) := (radialCutoff hr hrR (y - center) : ℂ)
  let cut (w : ℝ × Space) := cutoff w.2 - η
  let u (w : ℝ × Space) := f (w.1, frameProjection p (J • w.2))
  have hcutR : ContDiff ℝ ∞ (fun y : Space ↦ radialCutoff hr hrR (y - center)) :=
    (contDiff_radialCutoff hr hrR).comp (contDiff_id.sub contDiff_const)
  have hcut' : ContDiff ℝ ∞ cutoff := Complex.ofRealCLM.contDiff.comp hcutR
  have hcd : ContDiff ℝ ∞ cut := (hcut'.comp contDiff_snd).sub contDiff_const
  have hu : ContDiffOn ℝ ∞ u s := hf.comp
    (contDiff_fst.prodMk ((contDiff_frameProjection p).comp (contDiff_snd.const_smul J))).contDiffOn
    (fun _ hw ↦ ⟨hw.1, mem_univ _⟩)
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hscale : J / D ≤ J := div_le_self hJ₀ hD
  have hjets (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDerivWithin ℝ k (fun w : ℝ × Space ↦ cutoff w.2) s x‖ ≤ K * J ^ N := by
    let L := ContinuousLinearMap.snd ℝ ℝ Space
    have hval := norm_within_comp_clm_le L (s := univ) hcut'.contDiffOn uniqueDiffOn_univ
      (by simpa only [Set.preimage_univ] using (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set (ℝ × Space))))
      (mem_univ (L x)) k
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ, Function.comp_def, L,
      ContinuousLinearMap.coe_snd'] at hval
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (f := fun w : ℝ × Space ↦ cutoff w.2) (n := k) hs
      ((hcut'.comp contDiff_snd).contDiffAt.of_le (by simp)) hx']
    have hreal := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hcutR.contDiffAt
      (show (k : ℕ∞ω) ≤ ∞ by simp) (x := x.2)
    have hCnorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
      Complex.ofRealCLM.opNorm_le_bound zero_le_one
        (fun t ↦ by simp only [Complex.ofRealCLM_apply, Complex.norm_real, one_mul, le_refl])
    refine hval.trans ?_
    calc
      _ ≤ ‖iteratedFDeriv ℝ k cutoff x.2‖ * 1 ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _) _) (norm_nonneg _)
      _ ≤ ‖iteratedFDeriv ℝ k (fun y ↦ radialCutoff hr hrR (y - center)) x.2‖ := by
        rw [one_pow, mul_one]
        exact hreal.trans (mul_le_of_le_one_left (norm_nonneg _) hCnorm)
      _ ≤ K * (J / D) ^ k :=
        hcut (zero_lt_one.trans_le hJ) hD₀ hr hrR center k hk x.2
      _ ≤ K * J ^ N := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (div_nonneg hJ₀ hD₀.le) hscale _).trans (pow_le_pow_right₀ hJ hk)) hK
  have hcutB (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDerivWithin ℝ k cut s x‖ ≤ (K + 1) * J ^ N := by
    have hηjet : ‖iteratedFDerivWithin ℝ k (fun _ : ℝ × Space ↦ η) s x‖ ≤ 1 := by
      cases k with
      | zero => simpa only [norm_iteratedFDerivWithin_zero] using hη
      | succ k =>
        simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero, zero_le_one]
    unfold cut
    rw [fun_iteratedFDerivWithin_sub_apply (f := fun w : ℝ × Space ↦ cutoff w.2)
      ((hcut'.comp contDiff_snd).contDiffWithinAt.of_le (by simp)) contDiffWithinAt_const hs hx']
    calc
      _ ≤ K * J ^ N + 1 := (norm_sub_le _ _).trans (add_le_add (hjets k hk) hηjet)
      _ ≤ (K + 1) * J ^ N := by
        rw [add_mul, one_mul]
        exact add_le_add_right (one_le_pow₀ hJ) _
  have huB (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDerivWithin ℝ k u s x‖ ≤ W * J ^ N :=
    (norm_within_chart_comp_le p hJ hf x hx k).trans
      (mul_le_mul (hb k hk) (pow_le_pow_right₀ hJ hk) (pow_nonneg hJ₀ _) hW)
  refine (norm_within_mul_le_of_bounds hs hx' hcd.contDiffOn hu
    (mul_nonneg (by positivity) (pow_nonneg hJ₀ _))
    (fun k hk ↦ hcutB k (hk.trans hn)) (fun k hk ↦ huB k (hk.trans hn))).trans ?_
  calc
    _ ≤ 2 ^ N * (((K + 1) * J ^ N) * (W * J ^ N)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ = _ := by rw [two_mul, pow_add]; ring

/-- The same power-scale separation estimate for the tapered scalar field
and its taper error. It applies to ambient joint jets after evaluation in
the chart, with a polynomial bound on the projection scale. Setting the
projection scale to one gives jets in physical coordinates. -/
theorem exists_norm_iteratedFDerivWithin_packet_taper_mul_le_rpow
    {ι : Type*} (N : ℕ) {a ε J D : ι → ℝ} (p : ι → UnitSphere) (center : ι → Space)
    (x : ι → ℝ × Space) (f : ι → ProfilePoint → ℂ)
    (hr : ∀ k, 0 < 3 * D k / J k) (hrR : ∀ k, 3 * D k / J k < 4 * D k / J k)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (profileDomain (a k)))
    (hx : ∀ k, a k ≤ (x k).1)
    (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k ≤ 1)
    (hJ : ∀ k, 1 ≤ J k) (hD : ∀ k, 1 ≤ D k)
    {b δ L P : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hscale : ∀ k, J k ≤ ε k ^ (-P)) (S : ι → Set (ℝ × ℝ)) :
    let z := fun k ↦ ((x k).1, frameProjection (p k) (J k • (x k).2))
    (∀ k, δ * ε k ^ (-b) ≤ 1 + infDist (z k).2 (S k)) →
    (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ k n, n ≤ N →
      (1 + infDist (z k).2 (S k)) ^ m *
        ‖iteratedFDerivWithin ℝ n (f k) (profileDomain (a k)) (z k)‖ ≤ C * ε k ^ (-L)) →
    ∀ (A : ℝ), ∃ C ≥ (0 : ℝ), ∀ k n, n ≤ N → ∀ η : ℂ, ‖η‖ ≤ 1 →
      ‖iteratedFDerivWithin ℝ n (fun w : ℝ × Space ↦
        ((radialCutoff (hr k) (hrR k) (w.2 - center k) : ℂ) - η) *
          f k (w.1, frameProjection (p k) (J k • w.2))) (Ici (a k) ×ˢ univ) (x k)‖ ≤
        C * ε k ^ A := by
  intro z hsep hjet A
  obtain ⟨m, hm⟩ := exists_nat_ge ((L + (A + P * (2 * N : ℕ))) / b)
  obtain ⟨K, hK, hkb⟩ := hjet m
  obtain ⟨C, hC, hcut⟩ := exists_norm_iteratedFDerivWithin_packet_taper_mul_le N
  refine ⟨C * (K * δ⁻¹ ^ m), by positivity, fun k n hn η hη ↦ ?_⟩
  let W := K * δ⁻¹ ^ m * ε k ^ (A + P * (2 * N : ℕ))
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.mpr hδ.le) _))
    (Real.rpow_nonneg (hε k).le _)
  have hbound (l : ℕ) (hl : l ≤ N) :
      ‖iteratedFDerivWithin ℝ l (f k) (profileDomain (a k)) (z k)‖ ≤ W := by
    have hp : 0 < (1 + infDist (z k).2 (S k)) ^ m :=
      pow_pos (add_pos_of_pos_of_nonneg zero_lt_one infDist_nonneg) _
    refine ((le_div_iff₀ hp).2 ((mul_comm _ _).le.trans (hkb k l hl))).trans ?_
    dsimp only [W]
    rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_mul_div_pow_le_of_taper_separation
      (hε k) (hε₁ k) hδ (hsep k) (by rwa [mul_comm b, ← div_le_iff₀ hb])) hK
  have hpower : J k ^ (2 * N) ≤ ε k ^ (-P * (2 * N : ℕ)) := by
    rw [Real.rpow_mul_natCast (hε k).le]
    exact pow_le_pow_left₀ (zero_le_one.trans (hJ k)) (hscale k) _
  refine (hcut (hJ k) (hD k) (hr k) (hrR k) (p k) (center k) η hη (hf k) (x k) (hx k)
    hW hbound n hn).trans ?_
  calc
    _ ≤ C * ε k ^ (-P * (2 * N : ℕ)) * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hC) hW
    _ = _ := by
      dsimp only [W]
      rw [show C * ε k ^ (-P * (2 * N : ℕ)) * (K * δ⁻¹ ^ m * ε k ^ (A + P * (2 * N : ℕ))) =
        C * (K * δ⁻¹ ^ m) * (ε k ^ (-P * (2 * N : ℕ)) * ε k ^ (A + P * (2 * N : ℕ))) by ring,
        ← Real.rpow_add (hε k)]
      congr 2
      ring

/-- The oscillatory part of the global inward heat source in physical ambient
coordinates on the sphere of radius `J`. The cutoff radii are `3*D` and `4*D`. -/
@[expose] noncomputable def globalInwardHeatCorrection {ι : Type*} [Fintype ι] {a D : ℝ}
    (P d Λ i : ℕ) (c : ℕ → ℝ) (ℓ J : ℝ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (p : ι → UnitSphere) (hr : 0 < 3 * D) (hrR : 3 * D < 4 * D)
    (w : ℝ × Space) : ℂ :=
  ∑ k, (radialCutoff hr hrR (w.2 - J • (p k : Space)) : ℂ) *
    (inwardOscillatoryHeatProfile P d Λ c ℓ (F k) (K k) (hK k) i).representative
      (w.1, frameProjection (p k) w.2) 0

/-- Scaling the chord cutoff from unit to physical coordinates preserves its
value. The equality holds in the ambient space. -/
theorem radialCutoff_packet_scale {J D : ℝ} (hJ : 0 < J) (hD : 0 < D)
    (hr : 0 < 3 * D) (hrR : 3 * D < 4 * D)
    (hr' : 0 < 3 * D / J) (hrR' : 3 * D / J < 4 * D / J) (x : Space) :
    radialCutoff hr hrR (J • x) = radialCutoff hr' hrR' x := by
  have h := radialCutoff_three_four_apply (J := 1) (D := D) zero_lt_one hD
    (by simpa only [div_one] using hr) (by simpa only [div_one] using hrR) (J • x)
  simp only [div_one] at h
  rw [h, radialCutoff_three_four_apply hJ hD hr' hrR', smul_smul, one_div, inv_mul_eq_div]

/-- On the closed time slab the physical ambient correction is the
oscillatory term of the actual global source in unit coordinates. -/
theorem globalInwardHeatCorrection_eq_sub {ι : Type*} [Fintype ι] {a D : ℝ}
    (P d Λ i : ℕ) (c : ℕ → ℝ) (ℓ J : ℝ) (H : ℕ → ℝ × Space → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (p : ι → UnitSphere) (hJ : 0 < J) (hD : 0 < D)
    (hr : 0 < 3 * D) (hrR : 3 * D < 4 * D)
    (hr' : 0 < 3 * D / J) (hrR' : 3 * D / J < 4 * D / J)
    (t : Ici a) (y : Space) :
    globalInwardHeatCorrection P d Λ i c ℓ J F K hK p hr hrR (t, J • y) =
      globalInwardHeatSource P d Λ c ℓ H F K hK
        (fun k x ↦ frameProjection (p k) (J • x))
        (fun k x ↦ radialCutoff hr' hrR' (x - (p k : Space))) i t y -
        inwardSlowHeatSource a c ℓ H i t y := by
  rw [globalInwardHeatSource, add_sub_cancel_left, globalInwardHeatCorrection]
  apply Finset.sum_congr rfl
  intro k _
  let z : profileDomain a := ⟨(t, frameProjection (p k) (J • y)), t.property, mem_univ _⟩
  change (radialCutoff hr hrR (J • y - J • (p k : Space)) : ℂ) *
    (inwardOscillatoryHeatProfile P d Λ c ℓ (F k) (K k) (hK k) i).representative z 0 =
      (radialCutoff hr' hrR' (y - (p k : Space)) : ℂ) *
        inwardOscillatoryHeatSource P d Λ c ℓ (F k) (K k) (hK k) i z
  rw [← smul_sub, radialCutoff_packet_scale hJ hD hr hrR hr' hrR',
    representative_apply, inwardOscillatoryHeatProfile_apply_zero]

/-- The chart indices whose closed physical outer chord balls contain the
observation point. -/
noncomputable def packetTapersAt {ι : Type*} [Fintype ι]
    (p : ι → UnitSphere) (J D : ℝ) (x : Space) : Finset ι := by
  classical
  exact Finset.univ.filter fun k ↦ ‖x - J • (p k : Space)‖ ≤ 4 * D

/-- Membership in the finite set of possible chart contributions. -/
@[simp] theorem mem_packetTapersAt {ι : Type*} [Fintype ι]
    (p : ι → UnitSphere) (J D : ℝ) (x : Space) (k : ι) :
    k ∈ packetTapersAt p J D x ↔ ‖x - J • (p k : Space)‖ ≤ 4 * D := by
  classical
  simp only [packetTapersAt, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The packet geometry bounds the number of contributing chart tapers by
one, independently of the total number of charts. -/
theorem AngularPacketGeometry.card_packetTapersAt_le_one {n : ℕ} {J D r : ℝ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (r / J) p S) (hJ : 0 < J) (hD : 0 < D) (x : Space) :
    (packetTapersAt p J D x).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro k hk l hl
  by_contra hkl
  have hcenters : 20 * D ≤ dist (J • (p k : Space)) (J • (p l : Space)) :=
    hgeom.physical_outer_separated hJ hkl
  have hk' := (mem_packetTapersAt p J D x k).mp hk
  have hl' := (mem_packetTapersAt p J D x l).mp hl
  have ht := dist_triangle (J • (p k : Space)) x (J • (p l : Space))
  rw [dist_comm (J • (p k : Space)) x] at ht
  simp only [dist_eq_norm] at hcenters ht
  linarith only [hcenters, hk', hl', ht, hD]

/-- A common bound on the chart source jets is transferred to the global
correction. A chart is needed only in its closed outer chord ball. The cardinality factor
counts the chart tapers that can contribute at the observation point. -/
theorem exists_norm_iteratedFDerivWithin_globalInwardHeatCorrection_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} [Fintype ι] {a D : ℝ}, 1 ≤ D →
      ∀ (P d Λ i : ℕ) (c : ℕ → ℝ) (ℓ J : ℝ)
      (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
      (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
      (p : ι → UnitSphere) (hr : 0 < 3 * D) (hrR : 3 * D < 4 * D)
      (x : ℝ × Space), a ≤ x.1 → ∀ {W : ℝ}, 0 ≤ W →
      (∀ k, ‖x.2 - J • (p k : Space)‖ ≤ 4 * D → ∀ l ≤ N,
        ‖iteratedFDerivWithin ℝ l
          (fun w ↦ (inwardOscillatoryHeatProfile P d Λ c ℓ (F k) (K k) (hK k) i).representative w 0)
          (profileDomain a) (x.1, frameProjection (p k) x.2)‖ ≤ W) →
      ∀ n ≤ N, ‖iteratedFDerivWithin ℝ n
        (globalInwardHeatCorrection P d Λ i c ℓ J F K hK p hr hrR) (Ici a ×ˢ univ) x‖ ≤
        ((packetTapersAt p J D x.2).card : ℝ) * (C * W) := by
  obtain ⟨C, hC, htaper⟩ := exists_norm_iteratedFDerivWithin_packet_taper_mul_le N
  refine ⟨C, hC, ?_⟩
  intro ι _ a D hD P d Λ i c ℓ J F
  classical
  intro K hK p hr hrR x hx W hW hlocal n hn
  let s := Ici a ×ˢ (univ : Set Space)
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hx' : x ∈ s := ⟨hx, mem_univ _⟩
  let f (k : ι) (w : ProfilePoint) :=
    (inwardOscillatoryHeatProfile P d Λ c ℓ (F k) (K k) (hK k) i).representative w 0
  have hf (k : ι) : ContDiffOn ℝ ∞ (f k) (profileDomain a) :=
    (inwardOscillatoryHeatProfile P d Λ c ℓ (F k) (K k) (hK k) i).locallyRapid_representative.contDiffOn 0
  let U (k : ι) (w : ℝ × Space) := (radialCutoff hr hrR (w.2 - J • (p k : Space)) : ℂ) *
    f k (w.1, frameProjection (p k) w.2)
  have hU (k : ι) : ContDiffOn ℝ ∞ (U k) s := by
    apply ((Complex.ofRealCLM.contDiff.comp ((contDiff_radialCutoff hr hrR).comp
      (contDiff_snd.sub contDiff_const))).contDiffOn).mul
    exact (hf k).comp
      (contDiff_fst.prodMk ((contDiff_frameProjection (p k)).comp contDiff_snd)).contDiffOn
      (fun _ hw ↦ ⟨hw.1, mem_univ _⟩)
  change ‖iteratedFDerivWithin ℝ n (fun w ↦ ∑ k, U k w) s x‖ ≤ _
  rw [iteratedFDerivWithin_fun_sum_apply hs hx' (fun k _ ↦
    ((hU k).contDiffWithinAt hx').of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const, packetTapersAt, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : ‖x.2 - J • (p k : Space)‖ ≤ 4 * D
  · rw [ite_eq_left hk]
    have h := htaper (J := 1) le_rfl hD (by simpa only [div_one] using hr)
      (by simpa only [div_one] using hrR) (p k) (J • (p k : Space)) 0
      (by simp only [norm_zero, zero_le_one]) (hf k) x hx hW
      (by simpa only [one_smul] using hlocal k hk) n hn
    simpa only [U, s, div_one, sub_zero, one_smul, one_pow, mul_one] using h
  · have hopen : IsOpen {w : ℝ × Space | 4 * D < ‖w.2 - J • (p k : Space)‖} :=
      isOpen_lt continuous_const ((continuous_snd.sub continuous_const).norm)
    have he : U k =ᶠ[nhdsWithin x s] fun _ ↦ 0 :=
      by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (t := s) (hopen.mem_nhds (lt_of_not_ge hk))] with w hw
        change 4 * D < ‖w.2 - J • (p k : Space)‖ at hw
        simp only [U, radialCutoff_eq_zero hr hrR hw.le, Complex.ofReal_zero, zero_mul]
    rw [he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin hx') n,
      iteratedFDerivWithin_fun_zero, norm_zero, ite_eq_right hk]

/-- On the part of the slab where every chart meeting the observation point
is separated from its initial support, the actual global oscillatory
correction is small to every algebraic order in all joint jets through
`N`. The count may grow polynomially in the inverse small parameter. In disjoint
packet geometry the count is at most one even for arbitrarily many charts. The inputs are bounds on the lower, time-scaled velocities and
rapid distance bounds on their oscillatory difference. -/
theorem exists_norm_iteratedFDerivWithin_globalInwardHeatCorrection_le_rpow
    {ι : Type*} {a ε J D : ι → ℝ} (count : ι → ℕ) (P d Λ i N : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F : ∀ k, Fin (count k) → ℕ → SlowProfile (a k))
    (K : ∀ k, Fin (count k) → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k l j, ContDiffOn ℝ ∞ (K k l j) (profileDomain (a k)))
    (p : ∀ k, Fin (count k) → UnitSphere) (x : ι → ℝ × Space) (hx : ∀ k, a k ≤ (x k).1)
    (hr : ∀ k, 0 < 3 * D k) (hrR : ∀ k, 3 * D k < 4 * D k)
    (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k ≤ 1)
    (hD : ∀ k, 1 ≤ D k)
    {b δ B L Q M : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hcount : ∀ k, ((packetTapersAt (p k) (J k) (D k) (x k).2).card : ℝ) ≤ M * ε k ^ (-Q))
    (S : ∀ k, Fin (count k) → Set (ℝ × ℝ)) :
    let active := fun k (l : Fin (count k)) ↦ ‖(x k).2 - J k • (p k l : Space)‖ ≤ 4 * D k
    let z := fun k l ↦ (⟨((x k).1, frameProjection (p k l) (x k).2),
      hx k, mem_univ _⟩ : profileDomain (a k))
    let V := fun k l (U : ℕ → SlowProfile (a k)) j ↦ kappa (a k) * truncateProfile i
      (profileVelocity (inwardProfileOperators (a k) P d Λ) U
        (fun m ↦ zeroMode (K k l m) (hK k l m)) (radialPotentialCoeff (a k) c ℓ)) j
    (∀ k l, active k l → δ * ε k ^ (-b) ≤ 1 + infDist (z k l).val.2 (S k l)) →
    (∀ j < i, ∀ w : ℕ, ∃ C ≥ (0 : ℝ), ∀ k l, active k l → ∀ n ≤ N + 1, ∀ q,
        slowProfileJetNorm (V k l (F k l) j) (z k l) n w q ≤ C * ε k ^ B ∧
        slowProfileJetNorm (V k l 0 j) (z k l) n w q ≤ C * ε k ^ B) →
    (∀ j < i, ∀ w m : ℕ, ∃ C ≥ (0 : ℝ), ∀ k l, active k l → ∀ n ≤ N + 1, ∀ q,
        (1 + infDist (z k l).val.2 (S k l)) ^ m *
          slowProfileJetNorm (V k l (F k l) j - V k l 0 j) (z k l) n w q ≤ C * ε k ^ (-L)) →
    ∀ (A : ℝ), ∃ C ≥ (0 : ℝ), ∀ k n, n ≤ N →
      ‖iteratedFDerivWithin ℝ n
        (globalInwardHeatCorrection P d Λ i c ℓ (J k) (F k) (K k) (hK k) (p k) (hr k) (hrR k))
        (Ici (a k) ×ˢ univ) (x k)‖ ≤ C * ε k ^ A := by
  intro active z V hgap hpoly hrapid A
  let σ := Σ k : ι, {l : Fin (count k) // active k l}
  let y (r : σ) := z r.1 r.2.val
  have hlocal := exists_slowProfileJetNorm_inwardOscillatoryHeatProfile_le
    (ε := fun r : σ ↦ ε r.1) (B := B) (L := L) y P d Λ i N c ℓ
    (fun r ↦ F r.1 r.2.val) (fun r ↦ K r.1 r.2.val) (fun r ↦ hK r.1 r.2.val)
    (fun r ↦ S r.1 r.2.val) hb hδ
    (fun r ↦ hε r.1) (fun r ↦ hε₁ r.1) (fun r ↦ hgap r.1 r.2.val r.2.property)
  dsimp only at hlocal
  obtain ⟨C, hC, hjet⟩ := hlocal
    (fun j hj w ↦ by
      obtain ⟨C, hC, h⟩ := hpoly j hj w
      exact ⟨C, hC, fun r n hn q ↦ h r.1 r.2.val r.2.property n hn q⟩)
    (fun j hj w m ↦ by
      obtain ⟨C, hC, h⟩ := hrapid j hj w m
      exact ⟨C, hC, fun r n hn q ↦ h r.1 r.2.val r.2.property n hn q⟩)
    (A + Q) 0
  obtain ⟨T, hT, hglobal⟩ := exists_norm_iteratedFDerivWithin_globalInwardHeatCorrection_le N
  refine ⟨M * T * C, by positivity, fun k n hn ↦ ?_⟩
  let W := C * ε k ^ (A + Q)
  have hW : 0 ≤ W := mul_nonneg hC (Real.rpow_nonneg (hε k).le _)
  have hbound := hglobal (hD k) P d Λ i c ℓ (J k) (F k) (K k) (hK k)
    (p k) (hr k) (hrR k) (x k) (hx k) hW
    (fun l hl m hm ↦ by
      have h := hjet (⟨k, ⟨l, hl⟩⟩ : σ) m hm 0
      simpa only [slowProfileJetNorm, pow_zero, one_mul] using h) n hn
  refine hbound.trans ?_
  calc
    _ ≤ (M * ε k ^ (-Q)) * (T * W) :=
      mul_le_mul_of_nonneg_right (hcount k) (mul_nonneg hT hW)
    _ = (M * T * C) * (ε k ^ (-Q) * ε k ^ (A + Q)) := by dsimp only [W]; ring
    _ = _ := by
      rw [← Real.rpow_add (hε k), show -Q + (A + Q) = A by ring]

/-- On the short slab, a fixed spatial word of the damped transport tail
has every algebraic order at unit separation, even after a polynomial loss.
The differentiated source supplies the support and frequency bounds. -/
theorem exists_tsum_iteratedSpatialDirectionalDerivWithin_dampedTransport_le_rpow
    (Λ : ℕ) (j A loss : ℝ) (directions : List (ℝ × ℝ)) (M : ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) :
    ∃ C ≥ (0 : ℝ), ∀ {ε a κ₀ κ : ℝ} {S : Set (ℝ × ℝ)} {y : ℝ × ℝ}
        {b : WaveLattice → ℝ} {f : WaveLattice → ProfilePoint → ℝ},
      0 < ε → ε ≤ 1 → a ≤ κ₀ → κ₀ ≤ κ → κ ≤ κ₀ + 2 * ε ^ (1 / 8 : ℝ) →
      (∀ m, 0 ≤ b m) → (∀ m, ContDiffOn ℝ ∞ (f m) (profileDomain a)) →
      (∀ m t, t ∈ Icc κ₀ κ → ∀ z ∉ S,
        iteratedSpatialDirectionalDerivWithin a directions (f m) (t, z) = 0) →
      (∀ z ∈ S, 1 ≤ Real.sqrt (planarNormSq (y - z))) →
      (∀ k m t, t ∈ Icc κ₀ κ → ∀ z, latticeWeight m ^ k *
        |iteratedSpatialDirectionalDerivWithin a directions (f m) (t, z)| ≤ M k) →
      let tail := fun m ↦ latticeWeight m ^ j *
        |iteratedSpatialDirectionalDerivWithin a directions
          (dampedTransport (b m) κ₀ (latticeVelocity Λ m.1) (f m)) (κ, y)|
      Summable tail ∧ ε ^ (-loss) * (∑' m, tail m) ≤ C * ε ^ A := by
  obtain ⟨C, hC, htail⟩ :=
    exists_summable_and_tsum_weighted_abs_dampedTransport_le_rpow Λ j (A + loss) M hM
  refine ⟨C, hC, ?_⟩
  intro ε a κ₀ κ S y b f hε hε₁ ha hκ hshort hb hf hsupport hsep hsource tail
  have hEq : tail = fun m ↦ latticeWeight m ^ j *
      |dampedTransport (b m) κ₀ (latticeVelocity Λ m.1)
        (iteratedSpatialDirectionalDerivWithin a directions (f m)) (κ, y)| := by
    funext m
    exact congrArg (fun t : ℝ ↦ latticeWeight m ^ j * |t|)
      (iteratedSpatialDirectionalDerivWithin_dampedTransport ha (b m) (latticeVelocity Λ m.1)
        directions (hf m) (show (κ, y) ∈ profileDomain a from ⟨ha.trans hκ, mem_univ _⟩))
  obtain ⟨hs, ht⟩ := htail hε hε₁ hκ hshort hb hsupport hsep hsource
  rw [hEq]
  refine ⟨hs, (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hε.le _)).trans_eq ?_⟩
  rw [mul_left_comm, ← Real.rpow_add hε, show -loss + (A + loss) = A by ring]

end NLW
