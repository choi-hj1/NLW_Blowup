module

public import NLW.Angular.ProfileSeminorm
public import NLW.Angular.InwardSequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import NLW.Angular.InwardHistorySupport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior Taylor estimates from the inward starting slice

Flatness at the left endpoint propagates to arbitrary powers of epsilon
through the slab centered at time one, uniformly over a finite range of
inward profile orders.
-/

public section

open Set
open scoped ContDiff

namespace NLW

private theorem norm_joint_jet_le_of_endpoint_flat {a κ ρ B : ℝ} {y : ℝ × ℝ}
    {f : ProfilePoint → ℂ} (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    (hκ : a ≤ κ) (hρκ : κ - a ≤ ρ)
    (n r : ℕ)
    (hzero : ∀ m, n ≤ m → m < n + r →
      iteratedFDerivWithin ℝ m f (profileDomain a) (a, y) = 0)
    (hbound : ∀ t ∈ Icc a κ,
      ‖iteratedFDerivWithin ℝ (n + r) f (profileDomain a) (t, y)‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n f (profileDomain a) (κ, y)‖ ≤ B * ρ ^ r := by
  induction r generalizing n κ with
  | zero => simpa only [Nat.add_zero, pow_zero, mul_one] using hbound κ (right_mem_Icc.mpr hκ)
  | succ r ih =>
    let I := Icc a κ
    let S : Set ProfilePoint := I ×ˢ {y}
    have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_singleton y)
    have hsub : S ⊆ profileDomain a :=
      fun _ hz ↦ ⟨hz.1.1, mem_univ _⟩
    have hleft : (a, y) ∈ S := ⟨left_mem_Icc.mpr hκ, mem_singleton y⟩
    have hright : (κ, y) ∈ S := ⟨right_mem_Icc.mpr hκ, mem_singleton y⟩
    have hdiff := hf.differentiableOn_iteratedFDerivWithin
      (m := n) (by simp) (uniqueDiffOn_profile_domain a)
    have hB : 0 ≤ B := (norm_nonneg _).trans (hbound a (left_mem_Icc.mpr hκ))
    have hρ : 0 ≤ ρ := (sub_nonneg.mpr hκ).trans hρκ
    have hderiv (z : ProfilePoint) (hz : z ∈ S) :
        ‖fderivWithin ℝ (iteratedFDerivWithin ℝ n f (profileDomain a))
          (profileDomain a) z‖ ≤ B * ρ ^ r := by
      obtain ⟨t, w⟩ := z
      have hw : w = y := hz.2
      subst w
      have ht : t ∈ Icc a κ := hz.1
      have hseg : Icc a t ⊆ Icc a κ := Icc_subset_Icc_right ht.2
      have htρ : t - a ≤ ρ := (sub_le_sub_right ht.2 a).trans hρκ
      rw [norm_fderivWithin_iteratedFDerivWithin]
      refine ih ht.1 htρ (n + 1)
        (fun m hm hmr ↦ hzero m (by omega) (by omega)) (fun s hs ↦ ?_)
      rw [show n + 1 + r = n + (r + 1) by omega]
      exact hbound s (hseg hs)
    have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hdiff z (hsub hz)).hasFDerivWithinAt.mono hsub) hderiv hleft hright
    have hdist : ‖((κ, y) : ProfilePoint) - (a, y)‖ = κ - a := by
      simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hκ), hκ]
    rw [hzero n le_rfl (by omega), sub_zero, hdist] at hmv
    exact (hmv.trans (mul_le_mul_of_nonneg_left hρκ (mul_nonneg hB (pow_nonneg hρ _)))).trans_eq
      (by rw [pow_succ, mul_assoc])

private theorem inward_growth_le_epsilon_loss {ε D₁ : ℝ} {m M : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hD₁ : 1 ≤ D₁)
    (hscale : D₁ ≤ ε ^ (-1 / 128 : ℝ)) (hm : m ≤ M) :
    D₁ ^ (8 * m) ≤ ε ^ (-((M : ℝ) / 16)) := by
  refine (pow_le_pow_left₀ (zero_le_one.trans hD₁) hscale _).trans ?_
  rw [← Real.rpow_mul_natCast hε.le]
  apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
  have hm' : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm
  push_cast
  linarith only [hm']

namespace SlowProfile

/-- A finite-order short-time bound in the history's weighted absolute lattice
seminorm. The top joint jet is bounded on the fixed spatial slice, and the
lower joint jets starting at the target order vanish at the left endpoint.
The time weight is bounded on the slab of radius one about time one. Eight
additional input lattice weights pay for modewise summation. -/
theorem weighted_jetSeminorm_le_mul_pow_of_endpoint_flat {a κ ρ B : ℝ} (F : SlowProfile a)
    (K : Set (ℝ × ℝ)) (y : ℝ × ℝ) (hκ : a ≤ κ)
    (hκ₁ : |κ - 1| ≤ 1) (hρκ : κ - a ≤ ρ) (n j b s r : ℕ)
    (hzero : ∀ m, n ≤ m → m < n + r → ∀ q,
      iteratedFDerivWithin ℝ m (fun z ↦ F.representative z q) (profileDomain a) (a, y) = 0)
    (hbound : ∀ (z : profileDomain a), z.val.1 ∈ Icc a κ → z.val.2 = y →
      profileSlowWeight K 0 s z * F.jetSeminorm (n + r) (j + 8) z ≤ B) :
    profileSlowWeight K b s (κ, y) * F.jetSeminorm n j ⟨(κ, y), hκ, mem_univ _⟩ ≤
      (3 ^ b * profileJetLatticeConstant) * B * ρ ^ r := by
  let W := (1 + Metric.infDist y K) ^ s
  have hW : 0 < W := pow_pos (by linarith [Metric.infDist_nonneg (x := y) (s := K)]) _
  have hmode (q : WaveLattice) :
      profileWeightedJet a K F.representative n (j + 8) 0 s (κ, y) q ≤ B * ρ ^ r := by
    let L := latticeWeight q ^ (j + 8)
    have hL : 0 < L := pow_pos (zero_lt_one.trans_le (one_le_lattice_weight q)) _
    have htbound (t : ℝ) (ht : t ∈ Icc a κ) :
        ‖iteratedFDerivWithin ℝ (n + r) (fun z ↦ F.representative z q)
          (profileDomain a) (t, y)‖ ≤ B / (L * W) := by
      let z : profileDomain a := ⟨(t, y), ht.1, mem_univ _⟩
      have hterm := (F.summable_jetSeminorm (n + r) (j + 8) z).le_tsum q
        (fun p _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight p)) _)
          (norm_nonneg _))
      have hb := (mul_le_mul_of_nonneg_left hterm hW.le).trans (by
        simpa only [profileSlowWeight, pow_zero, one_mul, jetSeminorm, profileJetSeminorm]
          using hbound z ht rfl)
      apply (le_div_iff₀ (mul_pos hL hW)).mpr
      convert hb using 1
      change _ * (L * W) = W * (L * _)
      ac_rfl
    have hjet := norm_joint_jet_le_of_endpoint_flat (F.locallyRapid_representative.contDiffOn q)
      hκ hρκ n r (fun m hm hmr ↦ hzero m hm hmr q) htbound
    have hmul := mul_le_mul_of_nonneg_left hjet (mul_pos hL hW).le
    simpa only [profileWeightedJet, profileSlowWeight, pow_zero, one_mul, ← mul_assoc,
      mul_div_cancel₀ _ (mul_pos hL hW).ne'] using hmul
  have hsum := (summable_and_tsum_profile_weighted_jet_le_of_seminorm
    (n := n) (j := j) (b := 0) (c := s) (m := 0) (z := (κ, y))
    (r := 1) zero_lt_one (le_add_of_nonneg_right Metric.infDist_nonneg)
    (by simpa only [Nat.add_zero] using hmode)).2
  have hbase : W * F.jetSeminorm n j ⟨(κ, y), hκ, mem_univ _⟩ ≤
      B * ρ ^ r * profileJetLatticeConstant := by
    calc
      _ = ∑' q, profileWeightedJet a K F.representative n j 0 s (κ, y) q := by
        rw [jetSeminorm, profileJetSeminorm, ← tsum_mul_left]
        apply tsum_congr
        intro q
        simp only [profileWeightedJet, profileSlowWeight, pow_zero, one_mul]
        change W * (_ * _) = _ * W * _
        ac_rfl
      _ ≤ _ := by simpa only [one_pow, div_one] using hsum
  have ht : |κ| ≤ 2 := by
    have he : |κ| ≤ |κ - 1| + 1 := by simpa using abs_add_le (κ - 1) 1
    linarith only [he, hκ₁]
  have htime : (1 + |κ|) ^ b ≤ (3 : ℝ) ^ b :=
    pow_le_pow_left₀ (by positivity) (by linarith only [ht]) _
  calc
    _ = (1 + |κ|) ^ b * (W * F.jetSeminorm n j ⟨(κ, y), hκ, mem_univ _⟩) := by
      rw [profileSlowWeight, ← mul_assoc]
    _ ≤ 3 ^ b * (B * ρ ^ r * profileJetLatticeConstant) :=
      mul_le_mul htime hbase (mul_nonneg hW.le (F.jetSeminorm_nonneg _ _ _)) (by positivity)
    _ = _ := by ring

/-- A uniform fixed polynomial loss in epsilon is absorbed by taking enough
Taylor steps on the slab of radius epsilon to the power one eighth. The
constant is shared by the whole profile family. The endpoint lies in the
slab, and every Taylor segment has length at most twice its radius. -/
theorem exists_uniform_weighted_jetSeminorm_le_rpow_of_endpoint_flat
    {ι : Type*} {a ε : ι → ℝ} {K E : ι → Set (ℝ × ℝ)} (F : ∀ u, SlowProfile (a u))
    (ha : ∀ u, a u ≤ 1) (haNear : ∀ u, 1 - a u ≤ ε u ^ (1 / 8 : ℝ))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1) (L : ℝ)
    (hzero : ∀ u y, y ∈ E u → ∀ m q,
      iteratedFDerivWithin ℝ m (fun z ↦ (F u).representative z q)
        (profileDomain (a u)) (a u, y) = 0)
    (hbound : ∀ n j s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) → z.val.2 ∈ E u →
      profileSlowWeight (K u) 0 s z * (F u).jetSeminorm n j z ≤
        C * ε u ^ (-L))
    (n j b s : ℕ) (A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) → z.val.2 ∈ E u →
      profileSlowWeight (K u) b s z * (F u).jetSeminorm n j z ≤ C * ε u ^ A := by
  obtain ⟨r, hr⟩ := exists_nat_ge (8 * (A + L))
  obtain ⟨B, hB, hjet⟩ := hbound (n + r) (j + 8) s
  let C := 3 ^ b * profileJetLatticeConstant * B * 2 ^ r
  have hlat : 0 ≤ profileJetLatticeConstant := by
    unfold profileJetLatticeConstant
    exact tsum_nonneg fun q ↦ pow_nonneg
      (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlat) hB) (by positivity)
  refine ⟨C, hC, ?_⟩
  rintro u ⟨⟨κ, y⟩, hκ⟩ hslab hy
  have hρ := Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hdist : κ - a u ≤ 2 * ε u ^ (1 / 8 : ℝ) := by
    linarith only [(abs_le.mp hslab).2, haNear u]
  have haSlab : |a u - 1| ≤ ε u ^ (1 / 8 : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (ha u))]
    linarith only [haNear u]
  have hsegment (t : ℝ) (ht : t ∈ Icc (a u) κ) : |t - 1| ≤ ε u ^ (1 / 8 : ℝ) := by
    apply abs_le.mpr
    constructor
    · exact (abs_le.mp haSlab).1.trans (sub_le_sub_right ht.1 1)
    · exact (sub_le_sub_right ht.2 1).trans (abs_le.mp hslab).2
  have hstep := (F u).weighted_jetSeminorm_le_mul_pow_of_endpoint_flat
    (B := B * ε u ^ (-L)) (K u) y hκ.1 (hslab.trans hρ) hdist n j b s r
    (fun m _ _ ↦ hzero u y hy m)
    (fun z hz hyz ↦ hjet u z (hsegment z.val.1 hz) (by rwa [hyz]))
  refine hstep.trans ?_
  change (3 ^ b * profileJetLatticeConstant) *
    (B * ε u ^ (-L)) * (2 * ε u ^ (1 / 8 : ℝ)) ^ r ≤ C * ε u ^ A
  calc
    _ = C * ε u ^ (-L + (1 / 8 : ℝ) * r) := by
      rw [mul_pow, Real.rpow_add (hε u), Real.rpow_mul_natCast (hε u).le]
      dsimp only [C]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by linarith only [hr])) hC

/-- For a fixed finite range of inward orders, the history bound with growth
D₁ to the power eight times the profile order yields arbitrary epsilon
powers off the envelope. The time, distance, and lattice weights are those
of the history seminorm. -/
theorem exists_uniform_weighted_jetSeminorm_le_rpow_of_endpoint_inward_growth
    {ι : Type*} {a ε D₁ : ι → ℝ} {K E : ι → Set (ℝ × ℝ)} {M : ℕ}
    (F : ∀ u, ℕ → SlowProfile (a u))
    (ha : ∀ u, a u ≤ 1) (haNear : ∀ u, 1 - a u ≤ ε u ^ (1 / 8 : ℝ))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-1 / 128 : ℝ))
    (hzero : ∀ u m, m ≤ M → ∀ y ∈ E u, ∀ k q,
      iteratedFDerivWithin ℝ k (fun z ↦ (F u m).representative z q)
        (profileDomain (a u)) (a u, y) = 0)
    (hbound : ∀ n j s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ (z : profileDomain (a u)), |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) → z.val.2 ∈ E u →
      profileSlowWeight (K u) 0 s z * (F u m).jetSeminorm n j z ≤ C * D₁ u ^ (8 * m))
    (n j b s : ℕ) (A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M → ∀ (z : profileDomain (a u)),
      |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) → z.val.2 ∈ E u →
      profileSlowWeight (K u) b s z * (F u m).jetSeminorm n j z ≤ C * ε u ^ A := by
  let J := ι × {m : ℕ // m ≤ M}
  have hbudget (n j s : ℕ) : ∃ B ≥ (0 : ℝ), ∀ (x : J) (z : profileDomain (a x.1)),
      |z.val.1 - 1| ≤ ε x.1 ^ (1 / 8 : ℝ) → z.val.2 ∈ E x.1 →
      profileSlowWeight (K x.1) 0 s z * (F x.1 x.2).jetSeminorm n j z ≤
        B * ε x.1 ^ (-((M : ℝ) / 16)) := by
    obtain ⟨B, hB, hB'⟩ := hbound n j s
    refine ⟨B, hB, fun x z ht hy ↦ (hB' x.1 x.2 x.2.property z ht hy).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (inward_growth_le_epsilon_loss (hε x.1) (hε₁ x.1) (hD₁ x.1) (hscale x.1) x.2.property) hB
  obtain ⟨C, hC, hC'⟩ := exists_uniform_weighted_jetSeminorm_le_rpow_of_endpoint_flat
    (fun x : J ↦ F x.1 x.2) (fun x ↦ ha x.1) (fun x ↦ haNear x.1) (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1)
    ((M : ℝ) / 16) (fun x ↦ hzero x.1 x.2 x.2.property) hbudget n j b s A
  exact ⟨C, hC, fun u m hm ↦ hC' (u, ⟨m, hm⟩)⟩

end SlowProfile

namespace InwardSequenceStage

/-- The initial-slice support and the uniform distance-weighted bounds of a
family of inward histories give arbitrary epsilon powers on the exterior.
The starting slice is one minus the slab radius. The constant is uniform
over the histories, their stages, their packets, and all available orders
through the partial top coefficient at each stage. -/
theorem exists_uniform_weighted_fast_jets_le_rpow_of_initial_support
    {ν ι : Type*} {ε : ν → ℝ} {D₁ : ν → ι → ℝ} {packetCount : ν → ι → ℕ} {M : ℕ}
    (envelope : ∀ v u, Fin (packetCount v u) → ℝ × ℝ → ℝ)
    (hε : ∀ v, 0 < ε v) (hε₁ : ∀ v, ε v ≤ 1)
    (hD₁ : ∀ v u, 1 ≤ D₁ v u) (hscale : ∀ v u, D₁ v u ≤ ε v ^ (-1 / 128 : ℝ)) :
    let a := fun v ↦ 1 - ε v ^ (1 / 8 : ℝ)
    ∀ (S : ∀ v, ℕ → InwardSequenceStage (a v) (packetCount v)),
      (∀ v r, r ≤ M → ∀ u k, ∀ y ∉ tsupport (envelope v u k), ∀ m n j,
        ((S v r).fast u k m).jetSeminorm n j ⟨(a v, y), le_rfl, mem_univ _⟩ = 0) →
      (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ v r, r ≤ M → ∀ u k m, m ≤ r + 2 →
        ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a v),
          profileSlowWeight (tsupport (envelope v u k)) b s z *
            ((S v r).fast u k m).jetSeminorm l w z ≤ C * D₁ v u ^ (8 * m)) →
      ∀ (n j b s : ℕ) (A : ℝ), ∃ C ≥ (0 : ℝ), ∀ v r, r ≤ M → ∀ u k m, m ≤ r + 2 →
        ∀ z : profileDomain (a v), |z.val.1 - 1| ≤ ε v ^ (1 / 8 : ℝ) →
        z.val.2 ∉ tsupport (envelope v u k) →
        profileSlowWeight (tsupport (envelope v u k)) b s z *
          ((S v r).fast u k m).jetSeminorm n j z ≤ C * ε v ^ A := by
  intro a S hzero hbound n j b s A
  let I := Σ v : ν, Σ u : ι, Fin (packetCount v u) × {p : ℕ × ℕ // p.1 ≤ M ∧ p.2 ≤ p.1 + 2}
  let F : (x : I) → SlowProfile (a x.1) :=
    fun ⟨v, u, k, ⟨(r, m), _⟩⟩ ↦ (S v r).fast u k m
  let K : I → Set (ℝ × ℝ) := fun ⟨v, u, k, _⟩ ↦ tsupport (envelope v u k)
  have ha (x : I) : a x.1 ≤ 1 :=
    sub_le_self _ (Real.rpow_nonneg (hε x.1).le _)
  have haNear (x : I) : 1 - a x.1 ≤ ε x.1 ^ (1 / 8 : ℝ) := by
    change 1 - (1 - ε x.1 ^ (1 / 8 : ℝ)) ≤ _
    rw [sub_sub_cancel]
  have hflat (x : I) (y : ℝ × ℝ) (hy : y ∈ (K x)ᶜ) (i : ℕ) (q : WaveLattice) :
      iteratedFDerivWithin ℝ i (fun z ↦ (F x).representative z q)
        (profileDomain (a x.1)) (a x.1, y) = 0 := by
    obtain ⟨v, u, k, ⟨⟨r, m⟩, hr, _⟩⟩ := x
    exact ((S v r).fast u k m).coefficient_jet_eq_zero_of_jetSeminorm_eq_zero
      ⟨(a v, y), le_rfl, mem_univ _⟩ i 0 (hzero v r hr u k y hy m i 0) q
  have hbudget (i w d : ℕ) : ∃ B ≥ (0 : ℝ), ∀ (x : I) (z : profileDomain (a x.1)),
      |z.val.1 - 1| ≤ ε x.1 ^ (1 / 8 : ℝ) → z.val.2 ∈ (K x)ᶜ →
      profileSlowWeight (K x) 0 d z * (F x).jetSeminorm i w z ≤
        B * ε x.1 ^ (-((↑(M + 2) : ℝ) / 16)) := by
    obtain ⟨B, hB, hjet⟩ := hbound i w 0 d
    refine ⟨B, hB, ?_⟩
    rintro ⟨v, u, k, ⟨⟨r, m⟩, hr, hm⟩⟩ z _ _
    refine (hjet v r hr u k m hm i le_rfl w le_rfl z).trans ?_
    exact mul_le_mul_of_nonneg_left
      (inward_growth_le_epsilon_loss (hε v) (hε₁ v) (hD₁ v u) (hscale v u) (by omega)) hB
  obtain ⟨C, hC, hjet⟩ := SlowProfile.exists_uniform_weighted_jetSeminorm_le_rpow_of_endpoint_flat
    F ha haNear (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1) ((↑(M + 2) : ℝ) / 16)
    hflat hbudget n j b s A
  exact ⟨C, hC, fun v r hr u k m hm ↦ hjet ⟨v, u, k, ⟨(r, m), hr, hm⟩⟩⟩

end InwardSequenceStage

end NLW
