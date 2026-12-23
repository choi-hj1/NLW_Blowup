module

public import NLW.Acoustic.FinitePhysicalStability
public import NLW.Acoustic.FinitePhysicalWordEmbedding
import NLW.Acoustic.FiniteNonlinearTrace
import NLW.Acoustic.FiniteTrialEmbedding
import all NLW.Acoustic.FiniteNonlinearCauchy

/-! # Parameter limit by interpolation and Sobolev embedding for finite acoustic evolutions

Corollary 6.4, the limit `δ → 0` (continuous dependence in the damping parameter `δ` for the
continued outer graph, `SeedDampingFamily.outer_continuous` in
`NLW/Acoustic/GraphTrialSeedFamily.lean`).

Given a family of finite acoustic evolutions whose `L²` differences are small
(via `finite_acoustic_nonlinear_l2_stability_with_source` in
`FinitePhysicalStability.lean`) and whose tangential words up to order `m`
share a single `L²` bound `R`:

* Integration by parts along each tangential flow direction gives the
  discrete interpolation inequality `‖v‖² ≤ ‖u‖ ‖w‖` for consecutive words.
* Iterating this inequality along the length of a word bounds
  `‖d w‖ ^ (2 ^ w.length) ≤ ‖d []‖ * R ^ (2 ^ w.length - 1)` for every word
  of length at most `m - 1`, yielding uniform `L²` convergence of all words
  up to order `m - 1` whenever the base `L²` norm tends to `0`.
* Combining this with the shifted acoustic Sobolev embedding (following
  `FinitePhysicalWordEmbedding.lean`) gives uniform `C⁰` convergence of all
  tangential words up to order `m - 5` (within the flow order `k` of the
  evolutions).
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "flow" => finiteAcousticTangentialFlow

/-- **Tangential interpolation by integration by parts.** For any shifted
acoustic tangential direction `j`, if `v` is the `j`-derivative of `u` and
`w` is the `j`-derivative of `v`, then `‖v‖² ≤ ‖u‖ * ‖w‖`. -/
theorem norm_sq_le_mul_of_hasShiftedAcousticTangentialDeriv {J : ℝ} {j : Letter}
    {u v w : H}
    (hv : HasShiftedAcousticTangentialDeriv J j u v)
    (hw : HasShiftedAcousticTangentialDeriv J j v w) :
    ‖v‖ ^ 2 ≤ ‖u‖ * ‖w‖ := by
  have hh : inner ℝ v v = -inner ℝ u w := hv.inner_eq_neg hw
  calc
    ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
    _ = -inner ℝ u w := hh
    _ ≤ |inner ℝ u w| := neg_le_abs _
    _ ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w

/-- For word data `d` of `z` through order `m`, any word `j :: v` with
`(j :: v).length < m` satisfies `‖d (j :: v)‖² ≤ ‖d v‖ * ‖d (j :: j :: v)‖`. -/
theorem norm_word_cons_sq_le_mul {J : ℝ} {m : ℕ} {z : H} {d : List Letter → H}
    (hd : ∀ w : List Letter, w.length ≤ m → HasShiftedAcousticTangentialWord J w z (d w))
    (j : Letter) (v : List Letter) (hv : v.length + 2 ≤ m) :
    ‖d (j :: v)‖ ^ 2 ≤ ‖d v‖ * ‖d (j :: j :: v)‖ := by
  obtain ⟨x, hxv, hxd⟩ := hd (j :: v) (by simp only [List.length_cons]; omega)
  have hx : x = d v := hxv.unique (hd v (by omega))
  subst hx
  obtain ⟨y, hyjv, hyd⟩ := hd (j :: j :: v) (by simp only [List.length_cons]; omega)
  have hy : y = d (j :: v) := hyjv.unique (hd (j :: v) (by simp only [List.length_cons]; omega))
  subst hy
  exact norm_sq_le_mul_of_hasShiftedAcousticTangentialDeriv hxd hyd

/-- **Iterated word interpolation.** If `z` has words `d` bounded in `L²` by
`R ≥ 0` through order `m` and `‖d []‖ ≤ η`, then for every word `w` of length
at most `m - 1`, `‖d w‖ ^ (2 ^ w.length) ≤ η * R ^ (2 ^ w.length - 1)`. -/
theorem norm_word_pow_le_of_base_le {J : ℝ} {m : ℕ} {z : H} {d : List Letter → H}
    {η R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ w : List Letter, w.length ≤ m → HasShiftedAcousticTangentialWord J w z (d w))
    (h0 : ‖d []‖ ≤ η)
    (hb : ∀ w : List Letter, w.length ≤ m → ‖d w‖ ≤ R) :
    ∀ w : List Letter, w.length ≤ m - 1 →
      ‖d w‖ ^ (2 ^ w.length) ≤ η * R ^ (2 ^ w.length - 1) := by
  intro w
  induction w with
  | nil =>
    intro _
    simpa only [List.length_nil, pow_zero, pow_one, Nat.sub_self, mul_one] using h0
  | cons j v ih =>
    intro hw
    have hv_le : v.length ≤ m - 1 := by
      simp only [List.length_cons] at hw
      omega
    have hv2 : v.length + 2 ≤ m := by
      simp only [List.length_cons] at hw
      omega
    have hstep : ‖d (j :: v)‖ ^ 2 ≤ ‖d v‖ * R :=
      (norm_word_cons_sq_le_mul hd j v hv2).trans
        (mul_le_mul_of_nonneg_left (hb (j :: j :: v) (by simp only [List.length_cons]; omega))
          (norm_nonneg _))
    set p : ℕ := 2 ^ v.length
    have hp : 1 ≤ p := Nat.one_le_pow _ _ (by norm_num)
    have hpow : (‖d (j :: v)‖ ^ 2) ^ p ≤ (‖d v‖ * R) ^ p :=
      pow_le_pow_left₀ (sq_nonneg _) hstep p
    rw [← pow_mul, mul_pow] at hpow
    have hih := ih hv_le
    have hmul : ‖d v‖ ^ p * R ^ p ≤ (η * R ^ (p - 1)) * R ^ p :=
      mul_le_mul_of_nonneg_right hih (pow_nonneg hR p)
    have hlen : (j :: v).length = v.length + 1 := rfl
    rw [hlen, pow_succ', show 2 * p - 1 = (p - 1) + p by omega, pow_add]
    exact (hpow.trans hmul).trans_eq (by ring)

/-- Every word norm is bounded by the `FiniteAcousticWordBound` constant. -/
theorem norm_word_le_of_finiteAcousticWordBound_data {m : ℕ} {d : List Letter → H} {R : ℝ}
    (hsum : √(∑ w ∈ graphWordsThrough Letter m, ‖d w‖ ^ 2) ≤ R)
    {w : List Letter} (hw : w.length ≤ m) :
    ‖d w‖ ≤ R := by
  have hmem : w ∈ graphWordsThrough Letter m := mem_graphWordsThrough.mpr hw
  have hterm : ‖d w‖ ^ 2 ≤ ∑ v ∈ graphWordsThrough Letter m, ‖d v‖ ^ 2 :=
    Finset.single_le_sum (fun v _ => sq_nonneg ‖d v‖) hmem
  calc
    ‖d w‖ = √(‖d w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(∑ v ∈ graphWordsThrough Letter m, ‖d v‖ ^ 2) := Real.sqrt_le_sqrt hterm
    _ ≤ R := hsum

/-- Given a uniform word bound `R` through order `m` and a target `τ > 0`,
there exists `η > 0` such that any state `z` with `‖z‖ ≤ η` and words `d`
bounded by `R` through order `m` satisfies `‖d w‖ ≤ τ` for all words of
length at most `m - 1`. -/
theorem exists_l2_threshold_for_word_interpolation (m : ℕ) (R : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {J : ℝ} {z : H} {d : List Letter → H},
        (∀ w : List Letter, w.length ≤ m → HasShiftedAcousticTangentialWord J w z (d w)) →
        (∀ w : List Letter, w.length ≤ m → ‖d w‖ ≤ R) →
        ‖z‖ ≤ η →
        ∀ w : List Letter, w.length ≤ m - 1 → ‖d w‖ ≤ τ := by
  let M : ℝ := max R 1
  have hM1 : 1 ≤ M := le_max_right R 1
  have hRM : R ≤ M := le_max_left R 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let τ₀ : ℝ := min τ 1
  have hτ₀pos : 0 < τ₀ := lt_min hτ zero_lt_one
  have hτ₀le1 : τ₀ ≤ 1 := min_le_right τ 1
  have hτ₀le : τ₀ ≤ τ := min_le_left τ 1
  let N : ℕ := 2 ^ (m - 1)
  let η : ℝ := τ₀ ^ N / M ^ N
  have hηpos : 0 < η := div_pos (pow_pos hτ₀pos N) (pow_pos hMpos N)
  refine ⟨η, hηpos, ?_⟩
  intro J z d hd hb hz w hw
  have h0 : ‖d []‖ ≤ η := by
    have heq : d [] = z := (hd [] (Nat.zero_le m)).unique rfl
    rwa [heq]
  have hpow := norm_word_pow_le_of_base_le hMpos.le hd h0
    (fun v hv => (hb v hv).trans hRM) w hw
  have hkle : 2 ^ w.length ≤ N := Nat.pow_le_pow_right (by norm_num) hw
  have hMle : M ^ (2 ^ w.length - 1) ≤ M ^ N :=
    pow_le_pow_right₀ hM1 ((Nat.sub_le _ _).trans hkle)
  have hτle : τ₀ ^ N ≤ τ₀ ^ (2 ^ w.length) :=
    pow_le_pow_of_le_one hτ₀pos.le hτ₀le1 hkle
  have hbound : ‖d w‖ ^ (2 ^ w.length) ≤ τ₀ ^ (2 ^ w.length) := by
    calc
      ‖d w‖ ^ (2 ^ w.length) ≤ η * M ^ (2 ^ w.length - 1) := hpow
      _ ≤ η * M ^ N := mul_le_mul_of_nonneg_left hMle hηpos.le
      _ = τ₀ ^ N := div_mul_cancel₀ _ (pow_pos hMpos N).ne'
      _ ≤ τ₀ ^ (2 ^ w.length) := hτle
  have hkpos : 2 ^ w.length ≠ 0 := (pow_pos (by norm_num : 0 < 2) w.length).ne'
  exact (le_of_pow_le_pow_left₀ hkpos hτ₀pos.le hbound).trans hτ₀le

/-- **Interpolation yields a `FiniteAcousticWordBound` through order `m - 1`.**
From a uniform bound `R` through order `m` and a small target `τ > 0`, there
is `η > 0` such that `‖z‖ ≤ η` implies
`FiniteAcousticWordBound J (m - 1) z τ`. -/
theorem exists_l2_threshold_for_finiteAcousticWordBound (m : ℕ) (R : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {J : ℝ} {z : H},
        FiniteAcousticWordBound J m z R →
        ‖z‖ ≤ η →
        FiniteAcousticWordBound J (m - 1) z τ := by
  let card : ℕ := (graphWordsThrough Letter (m - 1)).card
  have hden : 0 < √(card : ℝ) + 1 := by positivity
  obtain ⟨η, hη, hinterp⟩ := exists_l2_threshold_for_word_interpolation m R (div_pos hτ hden)
  refine ⟨η, hη, ?_⟩
  intro J z ⟨d, hd, hsum⟩ hz
  have hpt : ∀ w : List Letter, w.length ≤ m - 1 → ‖d w‖ ≤ τ / (√(card : ℝ) + 1) :=
    hinterp hd (fun w hw => norm_word_le_of_finiteAcousticWordBound_data hsum hw) hz
  refine ⟨d, fun w hw => hd w (hw.trans (Nat.sub_le m 1)), ?_⟩
  have hsq_sum : ∑ w ∈ graphWordsThrough Letter (m - 1), ‖d w‖ ^ 2 ≤
      (card : ℝ) * (τ / (√(card : ℝ) + 1)) ^ 2 := by
    calc
      ∑ w ∈ graphWordsThrough Letter (m - 1), ‖d w‖ ^ 2
          ≤ ∑ _w ∈ graphWordsThrough Letter (m - 1), (τ / (√(card : ℝ) + 1)) ^ 2 :=
        Finset.sum_le_sum fun w hw =>
          pow_le_pow_left₀ (norm_nonneg _) (hpt w (mem_graphWordsThrough.mp hw)) 2
      _ = (card : ℝ) * (τ / (√(card : ℝ) + 1)) ^ 2 := by
        simp [card]
  have hroot : √(∑ w ∈ graphWordsThrough Letter (m - 1), ‖d w‖ ^ 2) ≤
      √(card : ℝ) * (τ / (√(card : ℝ) + 1)) := by
    calc
      √(∑ w ∈ graphWordsThrough Letter (m - 1), ‖d w‖ ^ 2)
          ≤ √((card : ℝ) * (τ / (√(card : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hsq_sum
      _ = √(card : ℝ) * (τ / (√(card : ℝ) + 1)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg card), Real.sqrt_sq (div_pos hτ hden).le]
  have hle : √(card : ℝ) * (τ / (√(card : ℝ) + 1)) ≤ τ := by
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith only [hτ]
  exact hroot.trans hle

/-- **Sobolev embedding for a difference of tangential-flow word families.**
Follows the proof of
`FiniteAcousticLocalEvolution.norm_word_le_of_finiteAcousticWordBound`
(`FinitePhysicalWordEmbedding.lean`), without requiring the function itself
to satisfy a nonlinear evolution equation. -/
theorem norm_word_le_of_tangentialFlow_and_wordBound
    {J : ℝ} {k m : ℕ} {G : List Letter → C(X, Vec)} {R : ℝ}
    (hflow : ∀ v : List Letter, v.length < k → ∀ (j : Letter) (p : ℝ),
      HasDerivAt (fun q => (G v).comp (flow J j q)) ((G (j :: v)).comp (flow J j p)) p)
    (w : List Letter) (hwk : w.length + 4 ≤ k) (hwm : w.length + 4 ≤ m)
    (hR : FiniteAcousticWordBound J m (lift (G [])) R)
    (hJ : 4 ≤ J) :
    ‖G w‖ ≤ (536 * √(4 * Real.pi * J ^ 2)) * R := by
  have hd (v : List Letter) (hv : v.length ≤ 4) :
      HasShiftedAcousticTangentialWord J v (lift (G w)) (lift (G (v ++ w))) := by
    induction v with
    | nil => rfl
    | cons j v ih =>
      have hv' : v.length < 4 := Nat.lt_of_succ_le hv
      have hlt : (v ++ w).length < k := by
        rw [List.length_append, Nat.add_comm v.length w.length]
        exact (Nat.add_lt_add_left hv' w.length).trans_le hwk
      refine ⟨lift (G (v ++ w)), ih hv'.le, ?_⟩
      have hderiv := shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt 0
        (hflow (v ++ w) hlt j 0)
      simpa only [HasShiftedAcousticTangentialDeriv, Function.comp_def,
        shiftedAcousticArrayToL2_comp_tangentialFlow, finiteAcousticTangentialFlow_zero,
        ContinuousMap.comp_id, List.cons_append] using hderiv
  have hword : HasShiftedAcousticTangentialWord J w (lift (G [])) (lift (G w)) := by
    have haux : ∀ v : List Letter, v.length ≤ k →
        HasShiftedAcousticTangentialWord J v (lift (G [])) (lift (G v)) := by
      intro v
      induction v with
      | nil => intro _; rfl
      | cons j v ih =>
        intro hv
        have hlt : v.length < k := Nat.lt_of_succ_le hv
        refine ⟨lift (G v), ih hlt.le, ?_⟩
        have hderiv := shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt 0
          (hflow v hlt j 0)
        simpa only [HasShiftedAcousticTangentialDeriv, Function.comp_def,
          shiftedAcousticArrayToL2_comp_tangentialFlow, finiteAcousticTangentialFlow_zero,
          ContinuousMap.comp_id] using hderiv
    exact haux w ((Nat.le_add_right w.length 4).trans hwk)
  have htrace := tendsto_shiftedAcousticArrayLift_trace (J := J) (m := 4)
    (C := 536 * √(4 * Real.pi * J ^ 2))
    (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
    (G w) (fun v => lift (G (v ++ w))) hd
  have hprojected :=
    (finiteAcousticWordBound_iff_projected J m (lift (G [])) R).mp hR
  apply le_of_tendsto htrace.norm
  refine Eventually.of_forall fun N => ?_
  have hproj :
      (shiftedAcousticTrial N).orthogonalProjectionOnto (lift (G w)) =
        graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w
          ((shiftedAcousticTrial N).orthogonalProjectionOnto (lift (G []))) := by
    apply Subtype.ext
    exact (graphTangentialWord_shiftedAcoustic_initialTrace N hword).symm
  rw [hproj]
  refine (norm_shiftedAcousticTrialArrayLift_word_le hJ w _).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((shifted_projected_word_norm_mono J hwm _).trans (hprojected N))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- **Parameter limit (interpolation + Sobolev embedding) for a family of
finite acoustic evolutions on `[a, b]`** (`NLW/Acoustic/GraphTrialSeedFamily.lean`,
`SeedDampingFamily.outer_continuous`).

Suppose a family of evolutions `G δ` and a reference evolution `G₀` on
`[a, b]` satisfy:
1. a uniform `L²` stability bound with source (matching the conclusion of
   `finite_acoustic_nonlinear_l2_stability_with_source` in
   `FinitePhysicalStability.lean`),
2. initial `L²` convergence `‖lift (G δ [] a - G₀ [] a)‖ → 0` and source
   convergence `η δ → 0` as `δ → 0⁺`,
3. a common `L²` word bound `R` up to order `m` for every difference
   `G δ [] t - G₀ [] t` on `[a, b]`,
4. tangential flow derivatives up to order `k` on `[a, b]`.

Then as `δ → 0⁺`, uniformly on `t ∈ [a, b]`:
* the difference words through order `m - 1` converge to `0` in `L²`
  (`FiniteAcousticWordBound J (m - 1) (lift (G δ [] t - G₀ [] t)) τ`), and
* every tangential word `G δ w t - G₀ w t` with `w.length + 4 ≤ min k (m - 1)`
  converges to `0` uniformly on `X`. -/
theorem finiteAcoustic_parameter_limit_of_l2_stability
    {J a b K C₀ C R : ℝ} {k m : ℕ}
    (hJ : 4 ≤ J) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    {G : ℝ → List Letter → ℝ → C(X, Vec)} {G₀ : List Letter → ℝ → C(X, Vec)}
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {η : ℝ → ℝ}
    (hGflow : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ∀ v : List Letter, v.length < k →
      ∀ (j : Letter) (p : ℝ),
        HasDerivAt (fun q => (G δ v t).comp (flow J j q)) ((G δ (j :: v) t).comp (flow J j p)) p)
    (hG₀flow : ∀ t ∈ Icc a b, ∀ v : List Letter, v.length < k → ∀ (j : Letter) (p : ℝ),
      HasDerivAt (fun q => (G₀ v t).comp (flow J j q)) ((G₀ (j :: v) t).comp (flow J j p)) p)
    (hstab : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b,
      ‖lift (G δ [] t - G₀ [] t)‖ ≤
        C₀ * Real.exp (K * (t - a)) * ‖lift (G δ [] a - G₀ [] a)‖ + C * η δ)
    (hinit : Tendsto (fun δ => ‖lift (G δ [] a - G₀ [] a)‖) (𝓝[>] 0) (𝓝 0))
    (hsrc : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hword : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b,
      FiniteAcousticWordBound J m (lift (G δ [] t - G₀ [] t)) R) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ t ∈ Icc a b,
      FiniteAcousticWordBound J (m - 1) (lift (G δ [] t - G₀ [] t)) τ ∧
      ∀ w : List Letter, w.length + 4 ≤ k → w.length + 4 ≤ m - 1 →
        ‖G δ w t - G₀ w t‖ ≤ τ := by
  intro τ hτ
  let S : ℝ := 536 * √(4 * Real.pi * J ^ 2) + 1
  have hSpos : 0 < S := by positivity
  let τ' : ℝ := min τ (τ / S)
  have hτ'pos : 0 < τ' := lt_min hτ (div_pos hτ hSpos)
  obtain ⟨ρ, hρpos, hinterp⟩ := exists_l2_threshold_for_finiteAcousticWordBound m R hτ'pos
  have hlim : Tendsto (fun δ => C₀ * Real.exp (K * (b - a)) * ‖lift (G δ [] a - G₀ [] a)‖ +
      C * η δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hinit.const_mul (C₀ * Real.exp (K * (b - a)))).add (hsrc.const_mul C)
  have hev : ∀ᶠ δ in 𝓝[>] 0,
      δ ≤ δ₁ ∧ C₀ * Real.exp (K * (b - a)) * ‖lift (G δ [] a - G₀ [] a)‖ + C * η δ < ρ := by
    filter_upwards [Ioc_mem_nhdsGT hδ₁, hlim (Iio_mem_nhds hρpos)] with δ hδ hlt
    exact ⟨hδ.2, hlt⟩
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min δ₀ δ₁ / 2, half_pos (lt_min hδ₀pos hδ₁), ?_⟩
  intro δ hδ t ht
  have hδlt : δ < δ₀ := by
    have h1 : δ ≤ min δ₀ δ₁ / 2 := hδ.2
    have h2 : min δ₀ δ₁ / 2 < min δ₀ δ₁ := half_lt_self (lt_min hδ₀pos hδ₁)
    exact lt_of_le_of_lt h1 (h2.trans_le (min_le_left _ _))
  have hdist : dist δ 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact hδlt
  obtain ⟨hδle, hsmall⟩ := hδ₀ ⟨hdist, hδ.1⟩
  have hδmem : δ ∈ Ioc 0 δ₁ := ⟨hδ.1, hδle⟩
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp (K * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)
  have hbase : ‖lift (G δ [] t - G₀ [] t)‖ ≤ ρ := by
    calc
      ‖lift (G δ [] t - G₀ [] t)‖
          ≤ C₀ * Real.exp (K * (t - a)) * ‖lift (G δ [] a - G₀ [] a)‖ + C * η δ :=
        hstab δ hδmem t ht
      _ ≤ C₀ * Real.exp (K * (b - a)) * ‖lift (G δ [] a - G₀ [] a)‖ + C * η δ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC₀) (norm_nonneg _))
          le_rfl
      _ ≤ ρ := hsmall.le
  have hwb : FiniteAcousticWordBound J (m - 1) (lift (G δ [] t - G₀ [] t)) τ' :=
    hinterp (hword δ hδmem t ht) hbase
  refine ⟨⟨hwb.choose, hwb.choose_spec.1, hwb.choose_spec.2.trans (min_le_left _ _)⟩, ?_⟩
  intro w hwk hwm
  have hdiff_flow (v : List Letter) (hv : v.length < k) (j : Letter) (p : ℝ) :
      HasDerivAt (fun q => (G δ v t - G₀ v t).comp (flow J j q))
        ((G δ (j :: v) t - G₀ (j :: v) t).comp (flow J j p)) p :=
    (hGflow δ hδmem t ht v hv j p).sub (hG₀flow t ht v hv j p)
  have hemb := norm_word_le_of_tangentialFlow_and_wordBound hdiff_flow w hwk hwm hwb hJ
  have h1 : (536 * √(4 * Real.pi * J ^ 2)) * τ' ≤ S * τ' :=
    mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) hτ'pos.le
  have h2 : S * τ' ≤ S * (τ / S) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hSpos.le
  rw [mul_div_cancel₀ _ hSpos.ne'] at h2
  exact hemb.trans (h1.trans h2)

/-- **Pairwise L² stability with source combined with interpolation and
embedding.** Directly invokes `finite_acoustic_nonlinear_l2_stability_with_source`
(`FinitePhysicalStability.lean`) for a pair of admissible finite acoustic
solutions `(u, v)` with sources `(f, h)` on `[a, b]`. -/
theorem finiteAcoustic_pair_stability_with_source_wordBound
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    {a b J c η R τ : ℝ} {m : ℕ}
    (hab : a ≤ b) (hc : 0 < c) (hη : 0 ≤ η) (hτ : 0 < τ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B t).comp (flow J j s)) (Bx j t) 0)
    {u v ut vt f h : ℝ → C(X, Vec)} {ux vx : Letter → ℝ → C(X, Vec)}
    (hutc : ContinuousOn ut (Icc a b)) (hvtc : ContinuousOn vt (Icc a b))
    (huxc : ∀ j, ContinuousOn (ux j) (Icc a b))
    (hvxc : ∀ j, ContinuousOn (vx j) (Icc a b))
    (hut : ∀ t ∈ Icc a b, HasDerivWithinAt u (ut t) (Icc a b) t)
    (hvt : ∀ t ∈ Icc a b, HasDerivWithinAt v (vt t) (Icc a b) t)
    (hux : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (u t).comp (flow J j s)) (ux j t) 0)
    (hvx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (v t).comp (flow J j s)) (vx j t) 0)
    (hpu : ∀ t ∈ Icc a b, ∀ x, (B t x, u t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hpv : ∀ t ∈ Icc a b, ∀ x, (B t x, v t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hm : ∀ t ∈ Icc a b, ∀ x z,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z))
    (heu : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      Matrix.of (C.1 x) *ᵥ ut t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ u t x + C.2.2.2 x + f t x)
    (hev : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (v t))
      Matrix.of (C.1 x) *ᵥ vt t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => vx i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ v t x + C.2.2.2 x + h t x)
    (hsrc : ∀ t ∈ Icc a b, ‖lift (f t - h t)‖ ≤ η)
    (hword : ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (lift (u t - v t)) R) :
    ∃ K C₀ C ρ : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧ 0 ≤ C ∧ 0 < ρ ∧
      ∀ t ∈ Icc a b,
        ‖lift (u t - v t)‖ ≤
          C₀ * Real.exp (K * (t - a)) * ‖lift (u a - v a)‖ + C * η ∧
        (C₀ * Real.exp (K * (b - a)) * ‖lift (u a - v a)‖ + C * η ≤ ρ →
          FiniteAcousticWordBound J (m - 1) (lift (u t - v t)) τ) := by
  obtain ⟨K, C₀, C, hK, hC₀, hC, hstab⟩ :=
    finite_acoustic_nonlinear_l2_stability_with_source mode hε α ℓ δ γ Ω hab hc hη
      hB hBxc hBx hutc hvtc huxc hvxc hut hvt hux hvx hpu hpv hm heu hev hsrc
  obtain ⟨ρ, hρ, hinterp⟩ := exists_l2_threshold_for_finiteAcousticWordBound m R hτ
  refine ⟨K, C₀, C, ρ, hK, hC₀, hC, hρ, fun t ht => ⟨hstab t ht, fun hsmall => ?_⟩⟩
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp (K * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)
  have hbase : ‖lift (u t - v t)‖ ≤ ρ := by
    calc
      ‖lift (u t - v t)‖
          ≤ C₀ * Real.exp (K * (t - a)) * ‖lift (u a - v a)‖ + C * η := hstab t ht
      _ ≤ C₀ * Real.exp (K * (b - a)) * ‖lift (u a - v a)‖ + C * η :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC₀) (norm_nonneg _))
          le_rfl
      _ ≤ ρ := hsmall
  exact hinterp (hword t ht) hbase

end NLW
