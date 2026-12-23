module

public import NLW.Angular.ComplexDamped
public import NLW.Angular.ProfileSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import NLW.Angular.ComplexJetTransport
import NLW.Angular.DampedWord
import NLW.Angular.OffIncidentSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short-time spatial leakage of off-incident transport

Short characteristics sample the source outside the smaller neighborhood.
For long displacements, the quadratic bound on lattice velocities trades
extra source weights for powers of the short time scale.
-/

public section

open Set
open scoped ContDiff

namespace NLW

private theorem characteristic_dist (v y : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    dist y (y - t • v) = t * ‖v‖ := by
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

/-- A lattice characteristic that moves farther than `r` within
`2 * ε^(1/8)` time has enough lattice weight to pay for `ε^A`.
The bound uses `16 * B` powers of the weight for an integer `B ≥ A`. -/
theorem one_le_short_time_lattice_weight_mul_rpow (Λ : ℕ) (q : WaveLattice) (B : ℕ)
    {ε r t A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hr : 0 < r) (hA : A ≤ B)
    (hshort : t ≤ 2 * ε ^ (1 / 8 : ℝ))
    (hfar : r < t * ‖latticeVelocity Λ q.1‖) :
    1 ≤ latticeWeight q ^ (2 * (8 * B)) *
      (((Λ : ℝ) / r) ^ (8 * B) * ε ^ A) := by
  have hv := norm_lattice_velocity_le Λ q.1 q.2
  have hW : 0 ≤ latticeWeight q := zero_le_one.trans (one_le_lattice_weight q)
  have hscale : r ≤ latticeWeight q ^ 2 * ((Λ : ℝ) * ε ^ (1 / 8 : ℝ)) := by
    calc
      r ≤ t * ‖latticeVelocity Λ q.1‖ := hfar.le
      _ ≤ (2 * ε ^ (1 / 8 : ℝ)) * ((Λ : ℝ) / 2 * latticeWeight q ^ 2) :=
        mul_le_mul hshort hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hbase : 1 ≤ latticeWeight q ^ 2 * ((Λ : ℝ) / r * ε ^ (1 / 8 : ℝ)) := by
    calc
      1 = r / r := (div_self hr.ne').symm
      _ ≤ (latticeWeight q ^ 2 * ((Λ : ℝ) * ε ^ (1 / 8 : ℝ))) / r :=
        div_le_div_of_nonneg_right hscale hr.le
      _ = _ := by ring
  have hpower := one_le_pow₀ hbase (n := 8 * B)
  have hpow : (ε ^ (1 / 8 : ℝ)) ^ (8 * B) = ε ^ B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (1 / 8 : ℝ) * (8 * (B : ℝ)) = B by ring, Real.rpow_natCast]
  rw [mul_pow, mul_pow, ← pow_mul, hpow] at hpower
  exact hpower.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hA) (by positivity)) (by positivity))

private theorem abs_damped_transport_short_time_le (Λ : ℕ) (q : WaveLattice) (p B : ℕ)
    {a ε r L G A : ℝ} {S : Set (ℝ × ℝ)} {z : ProfilePoint} {g : ProfilePoint → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hr : 0 < r) (hA : A ≤ B) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hz : a ≤ z.1) (htime : z.1 - a ≤ 2 * ε ^ (1 / 8 : ℝ))
    {ρ : ℝ} (hspace : ρ + r ≤ Metric.infDist z.2 S)
    (hsmall : ∀ x : ProfilePoint, x.1 ∈ Icc a z.1 → ρ ≤ Metric.infDist x.2 S →
      latticeWeight q ^ p * |g x| ≤ L * ε ^ A)
    (hglobal : ∀ x : ProfilePoint, x.1 ∈ Icc a z.1 →
      latticeWeight q ^ (p + 2 * (8 * B)) * |g x| ≤ G) :
    latticeWeight q ^ p *
      |dampedTransport (planarNormSq (latticeVelocity Λ q.1)) a
        (latticeVelocity Λ q.1) g z| ≤
      2 * ((L + G * ((Λ : ℝ) / r) ^ (8 * B)) * ε ^ A) := by
  let v := latticeVelocity Λ q.1
  let W := latticeWeight q ^ p
  let C := (L + G * ((Λ : ℝ) / r) ^ (8 * B)) * ε ^ A
  have hW : 0 ≤ W := pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hlocal : L * ε ^ A ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg hε.le _)
  have hbound (s : ℝ) (hs : s ∈ Icc a z.1) :
      W * |g (s, z.2 - (z.1 - s) • v)| ≤ C := by
    have hs₀ : 0 ≤ z.1 - s := sub_nonneg.mpr hs.2
    by_cases hmove : (z.1 - s) * ‖v‖ ≤ r
    · have hd := Metric.infDist_le_infDist_add_dist (x := z.2)
        (y := z.2 - (z.1 - s) • v) (s := S)
      rw [characteristic_dist v z.2 hs₀] at hd
      exact (hsmall _ hs (by linarith only [hd, hspace, hmove])).trans hlocal
    · have hgain := one_le_short_time_lattice_weight_mul_rpow Λ q B hε hε₁ hr hA
        ((sub_le_sub_left hs.1 z.1).trans htime) (lt_of_not_ge hmove)
      have hg := hglobal (s, z.2 - (z.1 - s) • v) hs
      rw [pow_add, mul_assoc, mul_comm (latticeWeight q ^ (2 * (8 * B))) _,
        ← mul_assoc] at hg
      calc
        _ ≤ (W * |g (s, z.2 - (z.1 - s) • v)|) *
              (latticeWeight q ^ (2 * (8 * B)) * (((Λ : ℝ) / r) ^ (8 * B) * ε ^ A)) :=
          le_mul_of_one_le_right (mul_nonneg hW (abs_nonneg _)) hgain
        _ = ((W * |g (s, z.2 - (z.1 - s) • v)|) * latticeWeight q ^ (2 * (8 * B))) *
              (((Λ : ℝ) / r) ^ (8 * B) * ε ^ A) := by ring
        _ ≤ G * (((Λ : ℝ) / r) ^ (8 * B) * ε ^ A) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
        _ ≤ C := by
          dsimp only [C]
          rw [add_mul, mul_assoc]
          exact le_add_of_nonneg_left (by positivity)
  have hlen : z.1 - a ≤ 2 := htime.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.rpow_le_one hε.le hε₁ (by norm_num : 0 ≤ (1 / 8 : ℝ)))
        (by norm_num : (0 : ℝ) ≤ 2))
  change W * |dampedTransport (planarNormSq v) a v g z| ≤ 2 * C
  rw [dampedTransport, dampedIntegral, ← abs_of_nonneg hW, ← abs_mul,
    ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans ?_
  · intro s hs
    rw [uIoc_of_le hz] at hs
    have hs' : s ∈ Icc a z.1 := ⟨hs.1.le, hs.2⟩
    have hb : 0 ≤ planarNormSq v := by unfold planarNormSq; positivity
    have he : Real.exp (-planarNormSq v * (z.1 - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
        (sub_nonneg.mpr hs.2))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hW,
      abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _) _, ← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hW (abs_nonneg _)) he).trans (hbound s hs')
  · rw [abs_of_nonneg (sub_nonneg.mpr hz), mul_comm]
    exact mul_le_mul_of_nonneg_right hlen hC

private theorem lattice_damping_jet_factor_le (Λ : ℕ) (q : WaveLattice) (n : ℕ) :
    (1 + |planarNormSq (latticeVelocity Λ q.1)| + 2 * ‖latticeVelocity Λ q.1‖) ^ n ≤
      (1 + ((Λ : ℝ) / 2) ^ 2 + (Λ : ℝ)) ^ n * latticeWeight q ^ (4 * n) := by
  let W := latticeWeight q
  let v := latticeVelocity Λ q.1
  have hW : 1 ≤ W := one_le_lattice_weight q
  have hW₄ : 1 ≤ W ^ 4 := one_le_pow₀ hW
  have hW₂₄ : W ^ 2 ≤ W ^ 4 := pow_le_pow_right₀ hW (by decide)
  have hb : 0 ≤ planarNormSq v := by unfold planarNormSq; positivity
  have hv : 2 * ‖v‖ ≤ (Λ : ℝ) * W ^ 4 := by
    calc
      _ ≤ 2 * ((Λ : ℝ) / 2 * W ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_lattice_velocity_le Λ q.1 q.2) (by norm_num)
      _ = (Λ : ℝ) * W ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW₂₄ (Nat.cast_nonneg _)
  rw [abs_of_nonneg hb, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add hW₄ (planar_norm_sq_lattice_velocity_le Λ q)) hv

/-- The actual off-incident characteristic integral has short-time leakage of order
`ε^A` outside the larger neighborhood. The integer `B ≥ A` sets the lattice weight
needed for the large displacements. Source jets through order `n` must be
small outside the radius `ρ` and globally bounded at the larger lattice weight.
Distances use the product norm on the chart. The constant is independent of the
source, support, initial slice, and the number of incident labels. -/
theorem IncidentLabels.exists_short_time_off_incident_jet_seminorm_le
    (Λ n j B : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ} (labels : IncidentLabels N Λ)
        {a ε ρ M A : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
        {z : ProfilePoint}, 0 < ε → ε ≤ 1 → 0 ≤ M → A ≤ B →
        a ≤ z.1 → z.1 - a ≤ 2 * ε ^ (1 / 8 : ℝ) →
        ρ + r ≤ Metric.infDist z.2 S →
        (∀ q ∈ labels.offIncidentResonances,
          ContDiffOn ℝ ∞ (fun x ↦ f x q) (profileDomain a)) →
        (∀ k ≤ n, ∀ q ∈ labels.offIncidentResonances, ∀ x : ProfilePoint,
          x.1 ∈ Icc a z.1 → ρ ≤ Metric.infDist x.2 S →
          latticeWeight q ^ (j + 8 + 4 * n) *
            ‖iteratedFDerivWithin ℝ k (fun y ↦ f y q) (profileDomain a) x‖ ≤ M * ε ^ A) →
        (∀ k ≤ n, ∀ q ∈ labels.offIncidentResonances, ∀ x : ProfilePoint,
          x.1 ∈ Icc a z.1 →
          latticeWeight q ^ (j + 8 + 4 * n + 2 * (8 * B)) *
            ‖iteratedFDerivWithin ℝ k (fun y ↦ f y q) (profileDomain a) x‖ ≤ M) →
        Summable (fun q : WaveLattice ↦ latticeWeight q ^ j *
          ‖iteratedFDerivWithin ℝ n (fun x ↦ labels.offIncidentDampedTransport a f x q)
            (profileDomain a) z‖) ∧
        profileJetSeminorm a (labels.offIncidentDampedTransport a f) n j z ≤ C * M * ε ^ A := by
  let D := (1 + ((Λ : ℝ) / 2) ^ 2 + (Λ : ℝ)) ^ n
  let T := 2 * (1 + ((Λ : ℝ) / r) ^ (8 * B))
  let C := (2 * ((3 : ℝ) ^ n * (D * T))) * profileJetLatticeConstant
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hT : 1 ≤ T := by
    have hpow := pow_nonneg (div_nonneg (Nat.cast_nonneg Λ) hr.le) (8 * B)
    dsimp only [T]
    linarith only [hpow]
  have hlat : 0 ≤ profileJetLatticeConstant := tsum_nonneg (fun _ ↦ by positivity)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro N labels a ε ρ M A S f z hε hε₁ hM hA hz htime hspace hf hsmall hglobal
  have hz' : z ∈ profileDomain a := ⟨hz, mem_univ _⟩
  let p := j + 8 + 4 * n
  let K := T * M * ε ^ A
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hT) hM) (Real.rpow_nonneg hε.le _)
  have hpoint (q : WaveLattice) :
      latticeWeight q ^ (j + 8) * ‖iteratedFDerivWithin ℝ n
        (fun x ↦ labels.offIncidentDampedTransport a f x q) (profileDomain a) z‖ ≤
        2 * ((3 : ℝ) ^ n * (D * K)) := by
    by_cases hq : q ∈ labels.offIncidentResonances
    · let v := latticeVelocity Λ q.1
      let b := planarNormSq v
      let W := latticeWeight q
      let F := fun x ↦ f x q
      have hW : 0 ≤ W := zero_le_one.trans (one_le_lattice_weight q)
      have hF : ContDiffOn ℝ ∞ F (profileDomain a) := hf q hq
      have hcomponent (L : ℂ →L[ℝ] ℝ) (hL : ∀ u, |L u| ≤ ‖u‖) :
          W ^ p * ‖iteratedFDerivWithin ℝ n (dampedTransport b a v (L ∘ F))
            (profileDomain a) z‖ ≤ (3 : ℝ) ^ n * ((1 + |b| + 2 * ‖v‖) ^ n * K) := by
        have hcomp : ContDiffOn ℝ ∞ (L ∘ F) (profileDomain a) :=
          L.contDiff.comp_contDiffOn hF
        have hword {k : ℕ} (w : ProfileCoordinateWord k) {x : ProfilePoint}
            (hx : x.1 ∈ Icc a z.1) :
            |coordinateWordWithin (profileDomain a) (L ∘ F) w x| ≤
              ‖iteratedFDerivWithin ℝ k F (profileDomain a) x‖ := by
          have hx' : x ∈ profileDomain a := ⟨hx.1, mem_univ _⟩
          rw [coordinate_word_within_comp_clm L (uniqueDiffOn_profile_domain a) hF w hx']
          exact (hL _).trans (norm_coordinate_word_within_le hF w hx')
        apply mul_norm_iteratedFDerivWithin_dampedTransport_le (le_refl a) b v
          hcomp hz' (pow_nonneg hW _) hK
        · intro k hk w _
          have h := abs_damped_transport_short_time_le Λ q p B hε hε₁ hr hA hM hM hz htime hspace
            (g := coordinateWordWithin (profileDomain a) (L ∘ F) w)
            (fun x hx hρ ↦ (mul_le_mul_of_nonneg_left (hword w hx) (pow_nonneg hW _)).trans
              (hsmall k hk q hq x hx hρ))
            (fun x hx ↦ (mul_le_mul_of_nonneg_left (hword w hx) (pow_nonneg hW _)).trans
              (hglobal k hk q hq x hx))
          exact h.trans_eq (by dsimp only [K, T]; ring)
        · intro k hk w
          calc
            _ ≤ W ^ p * ‖iteratedFDerivWithin ℝ k F (profileDomain a) z‖ :=
              mul_le_mul_of_nonneg_left (hword w ⟨hz, le_rfl⟩) (pow_nonneg hW _)
            _ ≤ M * ε ^ A := hsmall k hk.le q hq z ⟨hz, le_rfl⟩
              (le_trans (le_add_of_nonneg_right hr.le) hspace)
            _ ≤ K := by
              rw [show K = T * (M * ε ^ A) by dsimp only [K]; ring]
              exact le_mul_of_one_le_left (by positivity) hT
      rw [show (fun x ↦ labels.offIncidentDampedTransport a f x q) =
          complexDampedTransport b a v F from
        funext fun x ↦ labels.offIncidentDampedTransport_apply_of_mem a f x hq]
      have hsplit := norm_iteratedFDerivWithin_le_re_add_im
        (contDiffOn_complexDampedTransport (le_refl a) b v hF) hz' n
      have hre : Complex.reCLM ∘ complexDampedTransport b a v F =
          dampedTransport b a v (Complex.reCLM ∘ F) := rfl
      have him : Complex.imCLM ∘ complexDampedTransport b a v F =
          dampedTransport b a v (Complex.imCLM ∘ F) := rfl
      rw [hre, him] at hsplit
      have hsum := mul_le_mul_of_nonneg_left hsplit (pow_nonneg hW p)
      rw [mul_add] at hsum
      have hfull := hsum.trans (add_le_add
        (hcomponent Complex.reCLM (fun u ↦ Complex.abs_re_le_norm u))
        (hcomponent Complex.imCLM (fun u ↦ Complex.abs_im_le_norm u)))
      have hpoly := lattice_damping_jet_factor_le Λ q n
      change (1 + |b| + 2 * ‖v‖) ^ n ≤ D * W ^ (4 * n) at hpoly
      have hfull' := hfull.trans (add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly hK) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly hK) (by positivity)))
      apply le_of_mul_le_mul_right _
        (pow_pos (zero_lt_one.trans_le (one_le_lattice_weight q)) (4 * n))
      change W ^ (j + 8) * _ * W ^ (4 * n) ≤ _
      calc
        _ = W ^ p * ‖iteratedFDerivWithin ℝ n (complexDampedTransport b a v F)
              (profileDomain a) z‖ := by dsimp only [p]; rw [pow_add]; ring
        _ ≤ _ := hfull'.trans_eq (by ring)
    · rw [show (fun x ↦ labels.offIncidentDampedTransport a f x q) = 0 from
        funext fun x ↦ labels.offIncidentDampedTransport_apply_of_notMem a f x hq]
      simp only [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity
  have hsum := summable_and_tsum_profile_weighted_jet_le_of_seminorm
    (a := a) (S := ∅) (f := labels.offIncidentDampedTransport a f)
    (n := n) (j := j) (b := 0) (c := 0) (m := 0) (z := z)
    (r := 1) zero_lt_one (le_add_of_nonneg_right Metric.infDist_nonneg)
    (by simpa only [profileWeightedJet, profileSlowWeight, Nat.add_zero,
      pow_zero, one_mul, mul_one] using hpoint)
  refine ⟨?_, ?_⟩
  · have hs : Summable (fun q ↦ profileWeightedJet a ∅
        (labels.offIncidentDampedTransport a f) n j 0 0 z q) := hsum.1
    simpa only [profileWeightedJet, profileSlowWeight, pow_zero, one_mul, mul_one] using hs
  · have hle := hsum.2
    simp only [profileWeightedJet, profileSlowWeight, pow_zero, mul_one, div_one] at hle
    exact hle.trans_eq (by dsimp only [C, K]; ring)

end NLW
