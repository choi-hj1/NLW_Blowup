module

public import NLW.Angular.ProfileSeminorm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import NLW.Angular.JointJetBound
import NLW.Angular.UniformJointSource
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short-time Taylor bounds off an inward envelope

Repeated mean-value estimates on the time segment propagate flatness at one
into joint slow-jet bounds. A fixed polynomial scale loss is absorbed by
increasing the number of Taylor steps.
-/

public section

open Set
open scoped ContDiff

namespace NLW

private theorem norm_joint_jet_le_of_flat {a κ ρ B : ℝ} {y : ℝ × ℝ}
    {f : ProfilePoint → ℂ} (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    (ha : a ≤ 1) (hκ : a ≤ κ) (hρκ : |κ - 1| ≤ ρ)
    (n r : ℕ)
    (hzero : ∀ m, n ≤ m → m < n + r →
      iteratedFDerivWithin ℝ m f (profileDomain a) (1, y) = 0)
    (hbound : ∀ t ∈ uIcc (1 : ℝ) κ,
      ‖iteratedFDerivWithin ℝ (n + r) f (profileDomain a) (t, y)‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n f (profileDomain a) (κ, y)‖ ≤ B * ρ ^ r := by
  induction r generalizing n κ with
  | zero => simpa only [Nat.add_zero, pow_zero, mul_one] using hbound κ right_mem_uIcc
  | succ r ih =>
    let I := uIcc (1 : ℝ) κ
    let S : Set ProfilePoint := I ×ˢ {y}
    have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_singleton y)
    have hsub : S ⊆ profileDomain a :=
      fun _ hz ↦ ⟨(le_min ha hκ).trans hz.1.1, mem_univ _⟩
    have hleft : (1, y) ∈ S := ⟨left_mem_uIcc, mem_singleton y⟩
    have hright : (κ, y) ∈ S := ⟨right_mem_uIcc, mem_singleton y⟩
    have hdiff := hf.differentiableOn_iteratedFDerivWithin
      (m := n) (by simp) (uniqueDiffOn_profile_domain a)
    have hB : 0 ≤ B := (norm_nonneg _).trans (hbound 1 left_mem_uIcc)
    have hρ : 0 ≤ ρ := (abs_nonneg _).trans hρκ
    have hderiv (z : ProfilePoint) (hz : z ∈ S) :
        ‖fderivWithin ℝ (iteratedFDerivWithin ℝ n f (profileDomain a))
          (profileDomain a) z‖ ≤ B * ρ ^ r := by
      obtain ⟨t, w⟩ := z
      have hw : w = y := hz.2
      subst w
      have ht : t ∈ uIcc (1 : ℝ) κ := hz.1
      have hseg : uIcc (1 : ℝ) t ⊆ uIcc 1 κ :=
        uIcc_subset_uIcc_left ht
      have htρ : |t - 1| ≤ ρ := (abs_sub_left_of_mem_uIcc ht).trans hρκ
      rw [norm_fderivWithin_iteratedFDerivWithin]
      refine ih ((le_min ha hκ).trans hz.1.1) htρ (n + 1)
        (fun m hm hmr ↦ hzero m (by omega) (by omega)) (fun s hs ↦ ?_)
      rw [show n + 1 + r = n + (r + 1) by omega]
      exact hbound s (hseg hs)
    have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hdiff z (hsub hz)).hasFDerivWithinAt.mono hsub) hderiv hleft hright
    have hdist : ‖((κ, y) : ProfilePoint) - (1, y)‖ = |κ - 1| := by
      simp [Prod.norm_def, Real.norm_eq_abs, abs_nonneg]
    rw [hzero n le_rfl (by omega), sub_zero, hdist] at hmv
    exact (hmv.trans (mul_le_mul_of_nonneg_left hρκ (mul_nonneg hB (pow_nonneg hρ _)))).trans_eq
      (by rw [pow_succ, mul_assoc])

/-- Pure time flatness on an open part of the initial slice gives flatness
of the joint slow jet there, including when time one is the boundary. -/
theorem iteratedFDerivWithin_profileDomain_eq_zero_of_time_flat
    {a : ℝ} {f : ProfilePoint → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (ha : a ≤ 1)
    (hzero : ∀ y ∈ U, ∀ m, iteratedDerivWithin m (fun t ↦ f (t, y)) (Ici a) 1 = 0)
    {y : ℝ × ℝ} (hy : y ∈ U) (n : ℕ) :
    iteratedFDerivWithin ℝ n f (profileDomain a) (1, y) = 0 := by
  have hsub : Ici a ×ˢ U ⊆ profileDomain a := fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  have hmem : ((1, y) : ProfilePoint) ∈ Ici a ×ˢ U := ⟨ha, hy⟩
  rw [← iteratedFDerivWithin_subset hsub ((uniqueDiffOn_Ici a).prod hU.uniqueDiffOn)
    (uniqueDiffOn_profile_domain a) (hf.of_le (by simp)) hmem]
  apply norm_le_zero_iff.mp
  have hmixed (m k : ℕ) :
      ‖iteratedFDeriv ℝ k (fun x ↦ iteratedDerivWithin m (fun t ↦ f (t, x)) (Ici a) 1) y‖ ≤ 0 := by
    have he : EqOn (fun x ↦ iteratedDerivWithin m (fun t ↦ f (t, x)) (Ici a) 1)
        (fun _ ↦ (0 : ℂ)) U := fun x hx ↦ hzero x hx m
    rw [← iteratedFDerivWithin_of_isOpen k hU hy, iteratedFDerivWithin_congr he hy k,
      iteratedFDerivWithin_of_isOpen k hU hy]
    simp
  simpa only [mul_zero] using
    norm_iteratedFDerivWithin_slab_le_of_mixed hU ha hy n (hf.mono hsub) le_rfl
      (fun m k _ ↦ hmixed m k)

namespace SlowProfile

/-- A finite-order short-time bound in the history's weighted absolute lattice
seminorm. The top joint jet is bounded on the fixed spatial slice, and the
lower joint jets starting at the target order vanish at time one. The estimate
works on either side of time one within the profile's half-space. Eight
additional input lattice weights pay for modewise summation. -/
theorem weighted_jetSeminorm_le_mul_pow_of_flat {a κ ρ B : ℝ} (F : SlowProfile a)
    (K : Set (ℝ × ℝ)) (y : ℝ × ℝ) (ha : a ≤ 1) (hκ : a ≤ κ)
    (hρκ : |κ - 1| ≤ ρ) (hρ : ρ ≤ 1) (n j b s r : ℕ)
    (hzero : ∀ m, n ≤ m → m < n + r → ∀ q,
      iteratedFDerivWithin ℝ m (fun z ↦ F.representative z q) (profileDomain a) (1, y) = 0)
    (hbound : ∀ (z : profileDomain a), z.val.1 ∈ uIcc (1 : ℝ) κ → z.val.2 = y →
      profileSlowWeight K 0 s z * F.jetSeminorm (n + r) (j + 8) z ≤ B) :
    profileSlowWeight K b s (κ, y) * F.jetSeminorm n j ⟨(κ, y), hκ, mem_univ _⟩ ≤
      (3 ^ b * profileJetLatticeConstant) * B * ρ ^ r := by
  let W := (1 + Metric.infDist y K) ^ s
  have hW : 0 < W := pow_pos (by linarith [Metric.infDist_nonneg (x := y) (s := K)]) _
  have hmode (q : WaveLattice) :
      profileWeightedJet a K F.representative n (j + 8) 0 s (κ, y) q ≤ B * ρ ^ r := by
    let L := latticeWeight q ^ (j + 8)
    have hL : 0 < L := pow_pos (zero_lt_one.trans_le (one_le_lattice_weight q)) _
    have htbound (t : ℝ) (ht : t ∈ uIcc (1 : ℝ) κ) :
        ‖iteratedFDerivWithin ℝ (n + r) (fun z ↦ F.representative z q)
          (profileDomain a) (t, y)‖ ≤ B / (L * W) := by
      let z : profileDomain a := ⟨(t, y), (le_min ha hκ).trans ht.1, mem_univ _⟩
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
    have hjet := norm_joint_jet_le_of_flat (F.locallyRapid_representative.contDiffOn q)
      ha hκ hρκ n r (fun m hm hmr ↦ hzero m hm hmr q) htbound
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
    linarith only [he, hρκ, hρ]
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
constant is shared by the whole profile family. -/
theorem exists_uniform_weighted_jetSeminorm_le_rpow_of_flat
    {ι : Type*} {a ε : ι → ℝ} {K E : ι → Set (ℝ × ℝ)} (F : ∀ u, SlowProfile (a u))
    (ha : ∀ u, a u ≤ 1) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1) (L : ℝ)
    (hzero : ∀ u y, y ∈ E u → ∀ m q,
      iteratedFDerivWithin ℝ m (fun z ↦ (F u).representative z q)
        (profileDomain (a u)) (1, y) = 0)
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
  let C := 3 ^ b * profileJetLatticeConstant * B
  have hlat : 0 ≤ profileJetLatticeConstant := by
    unfold profileJetLatticeConstant
    exact tsum_nonneg fun q ↦ pow_nonneg
      (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) hlat) hB
  refine ⟨C, hC, ?_⟩
  rintro u ⟨⟨κ, y⟩, hκ⟩ hslab hy
  have hρ := Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hstep := (F u).weighted_jetSeminorm_le_mul_pow_of_flat
    (B := B * ε u ^ (-L)) (K u) y (ha u) hκ.1 hslab hρ n j b s r (fun m _ _ ↦ hzero u y hy m)
    (fun z hz hyz ↦ hjet u z ((abs_sub_left_of_mem_uIcc hz).trans hslab) (by rwa [hyz]))
  refine hstep.trans ?_
  change (3 ^ b * profileJetLatticeConstant) *
    (B * ε u ^ (-L)) * (ε u ^ (1 / 8 : ℝ)) ^ r ≤ C * ε u ^ A
  calc
    _ = C * ε u ^ (-L + (1 / 8 : ℝ) * r) := by
      rw [Real.rpow_add (hε u), Real.rpow_mul_natCast (hε u).le]
      dsimp only [C]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by linarith only [hr])) hC

/-- Pure time flatness off a closed envelope suffices for every weighted
joint jet to decay to arbitrary order on the short slab. -/
theorem exists_uniform_weighted_jetSeminorm_le_rpow_of_time_flat
    {ι : Type*} {a ε : ι → ℝ} {K E : ι → Set (ℝ × ℝ)} (F : ∀ u, SlowProfile (a u))
    (ha : ∀ u, a u ≤ 1) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1) (L : ℝ)
    (hE : ∀ u, IsOpen (E u))
    (hzero : ∀ u y, y ∈ E u → ∀ m q,
      iteratedDerivWithin m (fun t ↦ (F u).representative (t, y) q) (Ici (a u)) 1 = 0)
    (hbound : ∀ n j s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) → z.val.2 ∈ E u →
      profileSlowWeight (K u) 0 s z * (F u).jetSeminorm n j z ≤ C * ε u ^ (-L))
    (n j b s : ℕ) (A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u (z : profileDomain (a u)),
      |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) → z.val.2 ∈ E u →
      profileSlowWeight (K u) b s z * (F u).jetSeminorm n j z ≤ C * ε u ^ A := by
  refine exists_uniform_weighted_jetSeminorm_le_rpow_of_flat F ha hε hε₁ L ?_ hbound n j b s A
  intro u y hy m q
  exact iteratedFDerivWithin_profileDomain_eq_zero_of_time_flat (hE u)
    ((F u).locallyRapid_representative.contDiffOn q) (ha u)
    (fun x hx r ↦ hzero u x hx r q) hy m

/-- For a fixed finite range of inward orders, the history bound with growth
D₁ to the power eight times the profile order yields arbitrary epsilon
powers off the envelope. The time, distance, and lattice weights are those
of the history seminorm. -/
theorem exists_uniform_weighted_jetSeminorm_le_rpow_of_inward_growth
    {ι : Type*} {a ε D₁ : ι → ℝ} {K E : ι → Set (ℝ × ℝ)} {M : ℕ}
    (F : ∀ u, ℕ → SlowProfile (a u))
    (ha : ∀ u, a u ≤ 1) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-1 / 128 : ℝ))
    (hzero : ∀ u m, m ≤ M → ∀ y ∈ E u, ∀ k q,
      iteratedFDerivWithin ℝ k (fun z ↦ (F u m).representative z q)
        (profileDomain (a u)) (1, y) = 0)
    (hbound : ∀ n j s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ (z : profileDomain (a u)), |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) → z.val.2 ∈ E u →
      profileSlowWeight (K u) 0 s z * (F u m).jetSeminorm n j z ≤ C * D₁ u ^ (8 * m))
    (n j b s : ℕ) (A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M → ∀ (z : profileDomain (a u)),
      |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) → z.val.2 ∈ E u →
      profileSlowWeight (K u) b s z * (F u m).jetSeminorm n j z ≤ C * ε u ^ A := by
  let J := ι × {m : ℕ // m ≤ M}
  have hgrowth (u : ι) (m : ℕ) (hm : m ≤ M) : D₁ u ^ (8 * m) ≤ ε u ^ (-(M : ℝ) / 16) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (hD₁ u)) (hscale u) _).trans ?_
    rw [← Real.rpow_mul_natCast (hε u).le]
    apply Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u)
    have hm' : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm
    push_cast
    linarith only [hm']
  have hbudget (n j s : ℕ) : ∃ B ≥ (0 : ℝ), ∀ (x : J) (z : profileDomain (a x.1)),
      |z.val.1 - 1| ≤ ε x.1 ^ (1 / 8 : ℝ) → z.val.2 ∈ E x.1 →
      profileSlowWeight (K x.1) 0 s z * (F x.1 x.2).jetSeminorm n j z ≤
        B * ε x.1 ^ (-((M : ℝ) / 16)) := by
    obtain ⟨B, hB, hB'⟩ := hbound n j s
    refine ⟨B, hB, fun x z ht hy ↦ (hB' x.1 x.2 x.2.property z ht hy).trans ?_⟩
    rw [← neg_div]
    exact mul_le_mul_of_nonneg_left (hgrowth x.1 x.2 x.2.property) hB
  obtain ⟨C, hC, hC'⟩ := exists_uniform_weighted_jetSeminorm_le_rpow_of_flat
    (fun x : J ↦ F x.1 x.2) (fun x ↦ ha x.1) (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1)
    ((M : ℝ) / 16) (fun x ↦ hzero x.1 x.2 x.2.property) hbudget n j b s A
  exact ⟨C, hC, fun u m hm ↦ hC' (u, ⟨m, hm⟩)⟩

/-- The absolute lattice sum of any fixed mixed time and spatial derivatives
is summable and bounded by the joint seminorm at their total order. -/
theorem summable_and_tsum_mixed_jet_le_jetSeminorm {a t : ℝ} (F : SlowProfile a)
    (ht : a ≤ t) (y : ℝ × ℝ) (m n j : ℕ) :
    let term := fun q ↦ latticeWeight q ^ j *
      ‖iteratedFDeriv ℝ n (fun x ↦ iteratedDerivWithin m
        (fun s ↦ F.representative (s, x) q) (Ici a) t) y‖
    Summable term ∧ (∑' q, term q) ≤ F.jetSeminorm (n + m) j ⟨(t, y), ht, mem_univ _⟩ := by
  intro term
  let z : profileDomain a := ⟨(t, y), ht, mem_univ _⟩
  have hmajor := F.summable_jetSeminorm (n + m) j z
  have hnonneg (q : WaveLattice) : 0 ≤ latticeWeight q ^ j :=
    pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _
  have hle (q : WaveLattice) : term q ≤ latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ (n + m) (fun w ↦ F.representative w q) (profileDomain a) z‖ := by
    have h := (contDiff_and_norm_mixed_timeJet_comp_clm_le
      (F.locallyRapid_representative.contDiffOn q) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) m ht).2 n y
    apply mul_le_mul_of_nonneg_left _ (hnonneg q)
    simpa only [profileDomain, ContinuousLinearMap.id_apply, ContinuousLinearMap.norm_id,
      one_pow, mul_one] using h
  have hs : Summable term := hmajor.of_nonneg_of_le (fun q ↦ mul_nonneg (hnonneg q) (norm_nonneg _)) hle
  exact ⟨hs, hs.tsum_le_tsum hle hmajor⟩

end SlowProfile

end NLW
