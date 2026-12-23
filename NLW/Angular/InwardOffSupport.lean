module

public import NLW.Angular.InwardLogFast
public import NLW.Angular.SmallTimeTransport

import NLW.Angular.OffIncidentSolution
import NLW.Angular.JointSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short-time off-support bounds for the inward logarithmic forcing

A nonzero-mode projection removes the purely slow terms. In each remaining
logarithmic monomial one fast factor supplies the small off-support bound.
-/

public section

open Finset
open scoped ContDiff

namespace NLW
namespace SlowProfile

variable {a : ℝ}

private theorem inward_slot_lt_degree {l u : ℕ} {d : Fin l → ℕ}
    (hl : 2 ≤ l) (hd : ∑ v, d v = u) (hpos : ∀ v, 1 ≤ d v) (v : Fin l) :
    d v < u := by
  have hc : 1 < Fintype.card (Fin l) := by rw [Fintype.card_fin]; omega
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hc v
  have hle : d w ≤ ∑ x ∈ univ.erase v, d x :=
    single_le_sum (fun x _ ↦ Nat.zero_le (d x)) (mem_erase.mpr ⟨hw, mem_univ w⟩)
  have he := sum_erase_add univ d (mem_univ v)
  have := hpos w
  omega

private theorem jetSeminorm_fast_log_monomial_le
    (O : ProfileOperators (SlowProfile a)) (F H Gb : ℕ → SlowProfile a)
    (u n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1) (hz₂ : z.val.1 ≤ 2)
    {D C δ : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hbound : ∀ i < u, ∀ b k, k ≤ n →
      (inwardVelocityFactor O F H Gb i b).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 1)) * (if b = .fast then δ else 1))
    {l : ℕ} (hl : l ∈ Ico 2 (u + 1)) {d : Fin l → ℕ}
    (hd : d ∈ Finset.Nat.antidiagonalTuple l u) {c : Fin l → InwardFactor}
    (hc : ∀ v, (c v).minOrder ≤ d v) (hf : ∃ v, c v = .fast) :
    (kappa a ^ l * ∏ v, inwardVelocityFactor O F H Gb (d v) (c v)).jetSeminorm n j z ≤
      ((2 * (l : ℝ)) ^ n * C ^ l) * ((3 : ℝ) ^ u * D ^ (8 * (u - 2)) * δ) := by
  obtain ⟨v₀, hv₀⟩ := hf
  have hs := Finset.Nat.mem_antidiagonalTuple.mp hd
  have hl₂ := (mem_Ico.mp hl).1
  have hlu : l ≤ u := by have := (mem_Ico.mp hl).2; omega
  have hd₁ (v : Fin l) : 1 ≤ d v :=
    (by cases c v <;> decide : 1 ≤ (c v).minOrder).trans (hc v)
  let A (v : Fin l) := C * D ^ (8 * (d v - 1)) * (if v = v₀ then δ else 1)
  have hA (v : Fin l) (k : ℕ) (hk : k ≤ n) :
      (inwardVelocityFactor O F H Gb (d v) (c v)).jetSeminorm k j z ≤ A v := by
    refine (hbound _ (inward_slot_lt_degree hl₂ hs hd₁ v) _ k hk).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hv : v = v₀
    · simp only [hv, hv₀, ite_true, le_refl]
    · simp only [ite_eq_right hv]
      split
      · exact hδ₁
      · exact le_rfl
  have hj := jetSeminorm_incident_monomial_le univ
    (fun v ↦ inwardVelocityFactor O F H Gb (d v) (c v)) n j z hz A
      (fun v _ k hk ↦ hA v k hk)
  simp only [card_univ, Fintype.card_fin] at hj
  have he : (∑ v : Fin l, 8 * (d v - 1)) = 8 * (u - l) := by
    rw [← mul_sum, sum_tsub_distrib univ (fun v _ ↦ hd₁ v), hs]
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]
  have hδprod : (∏ v : Fin l, if v = v₀ then δ else 1) = δ := by
    rw [prod_eq_single v₀]
    · rw [ite_eq_left rfl]
    · exact fun v _ hv ↦ ite_eq_right hv
    · exact fun h ↦ (h (mem_univ v₀)).elim
  have hprod : (∏ v, A v) = C ^ l * D ^ (8 * (u - l)) * δ := by
    simp only [A, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum, he, hδprod]
  refine hj.trans ?_
  rw [hprod]
  calc
    _ ≤ (2 * (l : ℝ)) ^ n *
          ((3 : ℝ) ^ u * (C ^ l * D ^ (8 * (u - 2)) * δ)) := by
      have ht : (1 + z.val.1) ^ l ≤ (3 : ℝ) ^ u :=
        (pow_le_pow_left₀ (by positivity) (by linarith) l).trans
          (pow_le_pow_right₀ (by norm_num) hlu)
      have hD' : D ^ (8 * (u - l)) ≤ D ^ (8 * (u - 2)) :=
        pow_le_pow_right₀ hD (by omega)
      gcongr
    _ = _ := by ring

private theorem sum_filter_le_sum_filter {α : Type*} (s : Finset α) (p : α → Prop)
    {d₁ d₂ : DecidablePred p} {f g : α → ℝ} (h : ∀ x ∈ s, p x → f x ≤ g x) :
    (∑ x ∈ @Finset.filter α p d₁ s, f x) ≤ ∑ x ∈ @Finset.filter α p d₂ s, g x := by
  rw [@filter_congr_decidable α s p d₁ d₂]
  exact sum_le_sum fun x hx ↦ h x (@mem_filter α p d₂ s x |>.mp hx).1
    (@mem_filter α p d₂ s x |>.mp hx).2

/-- On the short slab, one small fast velocity factor gives the projected
degree-`u` logarithmic coefficient the same small factor, with scale cost
`D^(8(u-2))`. The larger input weight can be chosen independently of the
smallness factor. The mode mask may retain any set omitting zero. -/
theorem jetSeminorm_mask_inward_logCoeff_short_slab_le
    (T : Set WaveLattice) (hT : 0 ∉ T)
    (O : ProfileOperators (SlowProfile a)) (F H Gb : ℕ → SlowProfile a)
    (u n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1) (hz₂ : z.val.1 ≤ 2)
    {D C δ : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hbound : ∀ i < u, ∀ b k, k ≤ n →
      (inwardVelocityFactor O F H Gb i b).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 1)) * (if b = .fast then δ else 1))
    (hs : ∀ i b, b ≠ .fast → ∀ (y : profileDomain a) q, q ≠ 0 →
      inwardVelocityFactor O F H Gb i b y q = 0) :
    (mask T (logCoeff (kappa a) (profileVelocity O F H Gb) u)).jetSeminorm n j z ≤
      inwardLogBudget u n C * ((3 : ℝ) ^ u * D ^ (8 * (u - 2)) * δ) := by
  classical
  rw [mask_inward_logCoeff_eq_fast_sector T hT O F H Gb u hs]
  refine (jetSeminorm_mask_le T _ n j z).trans ?_
  let B := (3 : ℝ) ^ u * D ^ (8 * (u - 2)) * δ
  let keep (l : ℕ) (c : Fin l → InwardFactor) : Prop := ∃ v, c v = .fast
  change (inwardLogSector O (kappa a) F H Gb u keep).jetSeminorm n j z ≤ _
  rw [inwardLogSector, inwardLogBudget, sum_mul]
  refine (jetSeminorm_sum_rat_smul_le_of_le _ _ _ n j z
    (fun l ↦ ∑ d ∈ Finset.Nat.antidiagonalTuple l u,
      ∑ _c ∈ (univ : Finset (Fin l → InwardFactor)).filter
        (fun c ↦ (∀ v, (c v).minOrder ≤ d v) ∧ keep l c),
        ((2 * (l : ℝ)) ^ n * C ^ l) * B) ?_).trans ?_
  · intro l hl
    apply (jetSeminorm_sum_le _ _ n j z).trans
    apply sum_le_sum
    intro d hd
    apply (jetSeminorm_sum_le _ _ n j z).trans
    apply sum_filter_le_sum_filter
    intro c _ hc
    exact jetSeminorm_fast_log_monomial_le O F H Gb u n j z hz hz₂ hD hC hδ hδ₁
      hbound hl hd hc.1 hc.2
  · apply sum_le_sum
    intro l _
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∑ _d ∈ Finset.Nat.antidiagonalTuple l u,
          ∑ _c : Fin l → InwardFactor, (2 * (l : ℝ)) ^ n * (C ^ l * B) := by
        apply sum_le_sum
        intro d _
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by
          dsimp only [B]
          positivity)
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, B, mul_assoc]

/-- The lattice damping multiplier costs four lattice weights. -/
theorem norm_inward_damping_le (Λ : ℕ) (q : WaveLattice) :
    ‖(planarNormSq (latticeVelocity Λ q.1) : ℂ)‖ ≤ ((Λ : ℝ) / 2) ^ 2 * latticeWeight q ^ 4 := by
  rw [Complex.norm_of_nonneg (show 0 ≤ planarNormSq (latticeVelocity Λ q.1) by
    unfold planarNormSq
    positivity)]
  exact planar_norm_sq_lattice_velocity_le Λ q

/-- The logarithmic part of the normalized inward forcing on a nonzero mode mask.
The positive squared-speed multiplier comes from moving the known terms to the
right after applying the negative transport normalization. -/
@[expose] noncomputable def inwardLogTransportSource (T : Set WaveLattice)
    (P d Λ i : ℕ) (F H Gb : ℕ → SlowProfile a) : SlowProfile a :=
  let O := inwardProfileOperators a P d Λ
  let L := logCoeff (kappa a) (profileVelocity O F H Gb)
  multiplierLinearMap (fun q ↦ (planarNormSq (latticeVelocity Λ q.1) : ℂ))
    (norm_inward_damping_le Λ)
    (kappaDerivation a (mask T (L i)) + fastAxialDerivation d (mask T (L (i + 1))))

/-- On a retained mode this source has precisely the two logarithmic terms
of the inward profile equation, with the resonant normalization. -/
theorem inwardLogTransportSource_apply_of_mem
    {T : Set WaveLattice} (P d Λ i : ℕ) (F H Gb : ℕ → SlowProfile a)
    (z : profileDomain a) {q : WaveLattice} (hq : q ∈ T) :
    let O := inwardProfileOperators a P d Λ
    let L := logCoeff (kappa a) (profileVelocity O F H Gb)
    inwardLogTransportSource T P d Λ i F H Gb z q =
      (planarNormSq (latticeVelocity Λ q.1) : ℂ) *
        (O.slow (L i) z q + O.fast (L (i + 1)) z q) := by
  intro O L
  have hslow (w : SlowProfile a) :
      kappaDerivation a (mask T w) z q = kappaDerivation a w z q := by
    change directionalDerivation (1, 0, 0) (mask T w) z q =
      directionalDerivation (1, 0, 0) w z q
    rw [(mask T w).directionalDerivation_apply_of_coefficient_eq (1, 0, 0) q
      (fun x ↦ w.representative x q) (fun x ↦ by
        rw [representative_apply, mask_apply, Set.indicator_of_mem hq]),
      directionalDerivation_apply]
  have hfast (w : SlowProfile a) :
      fastAxialDerivation d (mask T w) z q = fastAxialDerivation d w z q := by
    rw [fastAxialDerivation_apply, fastAxialDerivation_apply, mask_apply, Set.indicator_of_mem hq]
  change multiplierLinearMap _ (norm_inward_damping_le Λ)
      (kappaDerivation a (mask T (L i)) + fastAxialDerivation d (mask T (L (i + 1)))) z q = _
  rw [multiplierLinearMap_apply, SlowProfile.add_apply, hslow, hfast]
  rfl

/-- The normalized logarithmic source vanishes at every label omitted by
the mask, including after the slow derivative in the source. -/
theorem inwardLogTransportSource_apply_of_notMem
    {T : Set WaveLattice} (P d Λ i : ℕ) (F H Gb : ℕ → SlowProfile a)
    (z : profileDomain a) {q : WaveLattice} (hq : q ∉ T) :
    inwardLogTransportSource T P d Λ i F H Gb z q = 0 := by
  have hz (w : SlowProfile a) (x : profileDomain a) : mask T w x q = 0 := by
    rw [mask_apply, Set.indicator_of_notMem hq]
  have hslow (w : SlowProfile a) : kappaDerivation a (mask T w) z q = 0 :=
    (mask T w).directionalDerivation_apply_eq_zero (1, 0, 0) q (hz w) z
  have hfast (w : SlowProfile a) : fastAxialDerivation d (mask T w) z q = 0 := by
    rw [fastAxialDerivation_apply, hz, mul_zero]
  simp only [inwardLogTransportSource, multiplierLinearMap_apply, SlowProfile.add_apply,
    hslow, hfast, add_zero, mul_zero]

/-- The jet constant for the two normalized logarithmic terms. -/
@[expose] noncomputable def inwardLogSourceBudget (Λ d i k : ℕ) (C : ℝ) : ℝ :=
  ((Λ : ℝ) / 2) ^ 2 *
    (inwardLogBudget i (k + 1) C * (3 : ℝ) ^ i +
      |(d : ℝ)⁻¹| * (inwardLogBudget (i + 1) k C * (3 : ℝ) ^ (i + 1)))

private theorem inward_log_budget_nonneg (i k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ inwardLogBudget i k C := by
  unfold inwardLogBudget
  exact sum_nonneg fun _ _ ↦ by positivity

private theorem inward_log_source_budget_nonneg (Λ d i k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ inwardLogSourceBudget Λ d i k C := by
  have hi := inward_log_budget_nonneg i (k + 1) hC
  have hi' := inward_log_budget_nonneg (i + 1) k hC
  unfold inwardLogSourceBudget
  positivity

/-- The normalized logarithmic source inherits a small fast-factor bound on the
short slab. Its lattice weights include those lost to axial differentiation
and to the characteristic normalization. -/
theorem jetSeminorm_inwardLogTransportSource_le
    (T : Set WaveLattice) (hT : 0 ∉ T) (P d Λ i k j : ℕ)
    (F H Gb : ℕ → SlowProfile a) (z : profileDomain a)
    (hz : 0 ≤ z.val.1) (hz₂ : z.val.1 ≤ 2)
    {D C δ : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hbound : ∀ m ≤ i, ∀ b v, v ≤ k + 1 → ∀ p ≤ j + 5,
      (inwardVelocityFactor (inwardProfileOperators a P d Λ) F H Gb m b).jetSeminorm v p z ≤
        C * D ^ (8 * (m - 1)) * (if b = .fast then δ else 1))
    (hH : ∀ m (y : profileDomain a) q, q ≠ 0 → H m y q = 0)
    (hGb : ∀ m (y : profileDomain a) q, q ≠ 0 → Gb m y q = 0) :
    (inwardLogTransportSource T P d Λ i F H Gb).jetSeminorm k j z ≤
      inwardLogSourceBudget Λ d i k C * (D ^ (8 * (i - 1)) * δ) := by
  let O := inwardProfileOperators a P d Λ
  let L := logCoeff (kappa a) (profileVelocity O F H Gb)
  have hs := inwardVelocityFactor_apply_eq_zero_of_no_fast P d Λ F H Gb hH hGb
  have hκ := jetSeminorm_mask_inward_logCoeff_short_slab_le T hT O F H Gb i (k + 1)
    (j + 4) z hz hz₂ hD hC hδ hδ₁
    (fun m hm b v hv ↦ hbound m hm.le b v hv _ (by omega)) hs
  have hx := jetSeminorm_mask_inward_logCoeff_short_slab_le T hT O F H Gb (i + 1) k
    (j + 4 + 1) z hz hz₂ hD hC hδ hδ₁
    (fun m hm b v hv ↦ hbound m (by omega) b v (by omega) _ (by omega)) hs
  have hscale : D ^ (8 * (i - 2)) ≤ D ^ (8 * (i - 1)) := pow_le_pow_right₀ hD (by omega)
  have hκ' : (mask T (L i)).jetSeminorm (k + 1) (j + 4) z ≤
      inwardLogBudget i (k + 1) C * ((3 : ℝ) ^ i * D ^ (8 * (i - 1)) * δ) :=
    hκ.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) hδ)
      (inward_log_budget_nonneg i (k + 1) hC))
  have hmult := jetSeminorm_multiplierLinearMap_le
    (kappaDerivation a (mask T (L i)) + fastAxialDerivation d (mask T (L (i + 1))))
    _ (norm_inward_damping_le Λ) k j z
  have hsum := (jetSeminorm_add_le _ _ k (j + 4) z).trans
    (add_le_add ((jetSeminorm_kappaDerivation_le (mask T (L i)) k (j + 4) z).trans hκ')
      ((jetSeminorm_fastAxialDerivation_le d (mask T (L (i + 1))) k (j + 4) z).trans
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _))))
  unfold inwardLogTransportSource
  refine hmult.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  simp only [inwardLogSourceBudget, show i + 1 - 2 = i - 1 by omega]
  ring

private theorem weighted_jet_le_jetSeminorm (u : SlowProfile a)
    (k j : ℕ) (z : profileDomain a) (q : WaveLattice) :
    latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ k (fun y ↦ u.representative y q) (profileDomain a) z‖ ≤
      u.jetSeminorm k j z := by
  exact (u.summable_jetSeminorm k j z).le_tsum q
    (fun r _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight r)) _)
      (norm_nonneg _))

end SlowProfile
namespace IncidentLabels

open SlowProfile

/-- The off-incident solution driven by the two normalized logarithmic terms inherits order `ε^A`
outside the enlarged neighborhood. The fast velocity factors are small outside the smaller
neighborhood at exponent `A + 8*(i-1)/128`, which pays for the scale loss in degree `i+1`. The
global factor bounds supply the additional moments for characteristics that leave this neighborhood.
The estimate applies on any short slab contained in `0 ≤ κ ≤ 2`, including the paper slab near one.
-/
theorem exists_short_time_inward_log_transport_le (Λ i n j B : ℕ)
    {r : ℝ} (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {N : ℕ} (labels : IncidentLabels N Λ) {a ε A ρ : ℝ}
        {S : Set (ℝ × ℝ)} (F H Gb : ℕ → SlowProfile a) (z : profileDomain a),
        0 ≤ a → 0 < ε → ε ≤ 1 → 0 ≤ A →
        A + ((8 * (i - 1) : ℕ) : ℝ) / 128 ≤ B →
        z.val.1 ≤ 2 → z.val.1 - a ≤ 2 * ε ^ (1 / 8 : ℝ) →
        ρ + r ≤ Metric.infDist z.val.2 S →
        (∀ m (x : profileDomain a) q, q ≠ 0 → H m x q = 0) →
        (∀ m (x : profileDomain a) q, q ≠ 0 → Gb m x q = 0) →
        (∀ (x : profileDomain a), x.val.1 ≤ z.val.1 →
          ∀ m ≤ i, ∀ b k, k ≤ n + 1 → ∀ p ≤ j + 8 + 4 * n + 2 * (8 * B) + 5,
          (inwardVelocityFactor (inwardProfileOperators a labels.P labels.d Λ)
            F H Gb m b).jetSeminorm k p x ≤ C * (ε ^ (-(1 / 128) : ℝ)) ^ (8 * (m - 1))) →
        (∀ (x : profileDomain a), x.val.1 ≤ z.val.1 → ρ ≤ Metric.infDist x.val.2 S →
          ∀ m ≤ i, ∀ k ≤ n + 1, ∀ p ≤ j + 8 + 4 * n + 5,
          (inwardVelocityFactor (inwardProfileOperators a labels.P labels.d Λ)
            F H Gb m .fast).jetSeminorm k p x ≤
              C * (ε ^ (-(1 / 128) : ℝ)) ^ (8 * (m - 1)) *
                ε ^ (A + ((8 * (i - 1) : ℕ) : ℝ) / 128)) →
        let U := inwardLogTransportSource labels.offIncidentResonances labels.P labels.d Λ
          i F H Gb
        let V := labels.offIncidentDampedTransport a U.representative
        Summable (fun q : WaveLattice ↦ latticeWeight q ^ j *
          ‖iteratedFDerivWithin ℝ n (fun x ↦ V x q) (profileDomain a) z‖) ∧
          profileJetSeminorm a V n j z ≤ K * ε ^ A := by
  obtain ⟨L, hL, htransport⟩ :=
    IncidentLabels.exists_short_time_off_incident_jet_seminorm_le Λ n j B hr
  let K₀ := ∑ k ∈ range (n + 1), inwardLogSourceBudget Λ 1 i k C
  have hK₀ : 0 ≤ K₀ := sum_nonneg fun k _ ↦ inward_log_source_budget_nonneg Λ 1 i k hC
  refine ⟨L * K₀, mul_nonneg hL hK₀, ?_⟩
  intro N labels a ε A ρ S F H Gb z ha hε hε₁ hA hB hz₂ htime hspace hH hGb hglobal hlocal
  let D := ε ^ (-(1 / 128) : ℝ)
  let E : ℝ := ((8 * (i - 1) : ℕ) : ℝ) / 128
  let δ := ε ^ (A + E)
  let T := labels.offIncidentResonances
  let U := inwardLogTransportSource T labels.P labels.d Λ i F H Gb
  have hT : 0 ∉ T := fun h ↦ h.1.1 rfl
  have hD : 1 ≤ D := by
    calc
      1 = ε ^ (0 : ℝ) := (Real.rpow_zero ε).symm
      _ ≤ D := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hδ : 0 ≤ δ := Real.rpow_nonneg hε.le _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one hε.le hε₁ (add_nonneg hA hE)
  have hda : |(labels.d : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast labels.d_pos)
  have hbudget (k : ℕ) (hk : k ≤ n) : inwardLogSourceBudget Λ labels.d i k C ≤ K₀ := by
    have hterm := single_le_sum (f := fun k ↦ inwardLogSourceBudget Λ 1 i k C)
      (fun k _ ↦ inward_log_source_budget_nonneg Λ 1 i k hC)
      (mem_range.mpr (show k < n + 1 by omega))
    refine le_trans ?_ hterm
    unfold inwardLogSourceBudget
    simp only [Nat.cast_one, inv_one, abs_one, one_mul]
    have hf : 0 ≤ inwardLogBudget (i + 1) k C * (3 : ℝ) ^ (i + 1) :=
      mul_nonneg (inward_log_budget_nonneg _ _ hC) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_of_le_one_left hf hda)) (by positivity)
  have hz₀ : a ≤ z.val.1 := z.property.1
  have hsource (x : profileDomain a) (hx : x.val.1 ≤ z.val.1) (k : ℕ) (hk : k ≤ n)
      (p : ℕ) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
      (hf : ∀ m ≤ i, ∀ b v, v ≤ k + 1 → ∀ w ≤ p + 5,
        (inwardVelocityFactor (inwardProfileOperators a labels.P labels.d Λ)
          F H Gb m b).jetSeminorm v w x ≤
            C * D ^ (8 * (m - 1)) * (if b = .fast then η else 1)) :
      U.jetSeminorm k p x ≤ K₀ * D ^ (8 * (i - 1)) * η := by
    exact (jetSeminorm_inwardLogTransportSource_le T hT labels.P labels.d Λ i k p F H Gb
      x (ha.trans x.property.1) (hx.trans hz₂) hD hC hη hη₁ hf hH hGb).trans
      ((mul_le_mul_of_nonneg_right (hbudget k hk) (by positivity)).trans_eq (by ring))
  have hM : 0 ≤ K₀ * D ^ (8 * (i - 1)) := by positivity
  have hsol := htransport labels hε hε₁ hM hB hz₀ htime hspace
    (f := U.representative) (fun q _ ↦ U.locallyRapid_representative.contDiffOn q) ?_ ?_
  · have hscale : D ^ (8 * (i - 1)) = ε ^ (-E) := by
      rw [show D ^ (8 * (i - 1)) = D ^ ((8 * (i - 1) : ℕ) : ℝ) from
        (Real.rpow_natCast _ _).symm]
      dsimp only [D, E]
      rw [← Real.rpow_mul hε.le]
      congr 1
      ring
    refine ⟨hsol.1, hsol.2.trans_eq ?_⟩
    change L * (K₀ * D ^ (8 * (i - 1))) * ε ^ (A + E) = (L * K₀) * ε ^ A
    rw [hscale, show A + E = E + A by ring, Real.rpow_add hε E A]
    calc
      _ = (L * K₀) * (ε ^ (-E) * ε ^ E) * ε ^ A := by ring
      _ = _ := by rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, mul_one]
  · intro k hk q _ x hx hρ
    let y : profileDomain a := ⟨x, hx.1, Set.mem_univ _⟩
    refine (weighted_jet_le_jetSeminorm U _ _ y q).trans
      (hsource y hx.2 k hk _ hδ hδ₁ ?_)
    intro m hm b v hv w hw
    by_cases hb : b = .fast
    · subst b
      simpa only [ite_true] using hlocal y hx.2 hρ m hm v (by omega) w hw
    · simpa only [ite_eq_right hb, mul_one] using hglobal y hx.2 m hm b v (by omega) w (by omega)
  · intro k hk q _ x hx
    let y : profileDomain a := ⟨x, hx.1, Set.mem_univ _⟩
    refine (weighted_jet_le_jetSeminorm U _ _ y q).trans ?_
    have hg := hsource y hx.2 k hk (j + 8 + 4 * n + 2 * (8 * B))
      (η := 1) zero_le_one le_rfl (fun m hm b v hv w hw ↦ by
        simpa only [ite_self, mul_one] using hglobal y hx.2 m hm b v (by omega) w hw)
    exact hg.trans_eq (mul_one _)

end IncidentLabels
end NLW
