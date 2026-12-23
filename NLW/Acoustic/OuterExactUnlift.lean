module

public import NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactFootWords
import all NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words at fixed height from words along the graphs

Section 6.2, for (6.9). The derivatives of a function at fixed height, at a point of a graph, are
recovered from the derivatives of its restriction to the moving graphs in the evolution parameter,
the angles and the rotations. The cost is a power of the bound of the derivatives of the height,
which has nonzero speed.

The results summarized here hold under the hypotheses of `exists_outerExact_unlift`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

private theorem norm_word_mul_germ_le {J : ℝ} {u v : Phys → ℝ} {n : ℕ} {e : Phys}
    (hu : ContDiffAt ℝ n u e) (hv : ContDiffAt ℝ n v e) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hua : ∀ p : List MixedLetter, p.length ≤ n → ‖dampingAmbientWord J u p e‖ ≤ a)
    (hvb : ∀ p : List MixedLetter, p.length ≤ n → ‖dampingAmbientWord J v p e‖ ≤ b)
    (w : List MixedLetter) (hw : w.length ≤ n) :
    ‖dampingAmbientWord J (fun z ↦ u z * v z) w e‖ ≤ 2 ^ n * (a * b) :=
  norm_word_smul_le hu hv ha hb hua hvb w hw

/-- The words of the inverse of a function which is at least `1 / 2` in absolute value at the
point are bounded by a power of the bound of its words. -/
private theorem exists_inv_word_le (n : ℕ) : ∃ (K : ℝ) (P : ℕ), 1 ≤ K ∧ ∀ {J H : ℝ} {f : Phys → ℝ} {e : Phys},
    1 ≤ H → ContDiff ℝ ∞ f → (∀ z, f z ≠ 0) → 1 / 2 ≤ |f e| →
    (∀ w : List MixedLetter, w.length ≤ n → ‖dampingAmbientWord J f w e‖ ≤ H) →
    ∀ w : List MixedLetter, w.length ≤ n → ‖dampingAmbientWord J (fun z ↦ (f z)⁻¹) w e‖ ≤ K * H ^ P := by
  induction n with
  | zero =>
    refine ⟨2, 0, one_le_two, fun {J H f e} _ _ _ hf _ w hw ↦ ?_⟩
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    rw [pow_zero, mul_one, dampingAmbientWord_nil, norm_inv, Real.norm_eq_abs]
    exact (inv_anti₀ (by norm_num) hf).trans_eq (by norm_num)
  | succ n ih =>
    obtain ⟨K, P, hK, h⟩ := ih
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    refine ⟨K + 2 ^ n * (2 ^ n * (K * K)), 2 * P + 1, le_add_of_le_of_nonneg hK (by positivity), ?_⟩
    intro J H f e hH hf hne hhalf hw w hlen
    have hH₀ : 0 ≤ H := zero_le_one.trans hH
    have hlow := h (J := J) hH hf hne hhalf fun w hw' ↦ hw w (by omega)
    have hpow : H ^ P ≤ H ^ (2 * P + 1) := pow_le_pow_right₀ hH (by omega)
    have hinv : ContDiff ℝ ∞ (fun z ↦ (f z)⁻¹) := hf.inv hne
    rcases w.eq_nil_or_concat with rfl | ⟨w, j, rfl⟩
    · refine (hlow [] (Nat.zero_le _)).trans ?_
      calc K * H ^ P ≤ K * H ^ (2 * P + 1) := mul_le_mul_of_nonneg_left hpow hK₀
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · rw [List.concat_eq_append] at hlen ⊢
      have hwn : w.length ≤ n := by simpa using hlen
      have hderiv : dampingAmbientWord J (fun z ↦ (f z)⁻¹) [j] = fun z ↦
          ((f z)⁻¹ * (f z)⁻¹) * (-dampingAmbientWord J f [j] z) := by
        funext z
        have hl := (hasDerivAt_line (Q := J) (hf.differentiable (by simp) z) j).fun_inv
          (by simpa using hne z)
        have hu := hasDerivAt_line_eq (Q := J) (f := fun z ↦ (f z)⁻¹)
          (hinv.differentiable (by simp) z) j hl
        rw [hu]
        simp only [zero_smul, add_zero]
        rw [div_eq_mul_inv, ← inv_pow]
        ring
      have hcn {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiffAt ℝ n g e :=
        (hg.of_le (by exact_mod_cast le_top)).contDiffAt
      rw [outerExactWord_append, hderiv]
      have hfj : ContDiff ℝ ∞ (fun z ↦ -dampingAmbientWord J f [j] z) := (contDiff_outerExactWord hf [j]).neg
      have hsq := fun p hp ↦ norm_word_mul_germ_le (J := J) (hcn hinv) (hcn hinv)
        (by positivity : 0 ≤ K * H ^ P) (by positivity : 0 ≤ K * H ^ P) hlow hlow p hp
      have hneg (p : List MixedLetter) (hp : p.length ≤ n) :
          ‖dampingAmbientWord J (fun z ↦ -dampingAmbientWord J f [j] z) p e‖ ≤ H := by
        have := congrFun (outerExactWord_clm (J := J) (-ContinuousLinearMap.id ℝ ℝ)
          (contDiff_outerExactWord (J := J) hf [j]) p) e
        have h' : dampingAmbientWord J (fun z ↦ -dampingAmbientWord J f [j] z) p e =
          -dampingAmbientWord J (dampingAmbientWord J f [j]) p e := this
        rw [h', norm_neg, ← outerExactWord_append]
        exact hw _ (by simp; omega)
      refine (norm_word_mul_germ_le (J := J) (hcn (hinv.mul hinv)) (hcn hfj) (by positivity) hH₀ hsq
        hneg w hwn).trans ?_
      calc 2 ^ n * (2 ^ n * (K * H ^ P * (K * H ^ P)) * H) =
            2 ^ n * (2 ^ n * (K * K)) * H ^ (2 * P + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₀) (by positivity)

/-- Section 6.2: the words through order `N` at fixed height of a function of class `C ^ N`, at the
point of the graph over `e`, are bounded by the words of its restriction to the graphs at `e`. The
speed of the graphs is at least `1 / 2` in absolute value at `e`, it vanishes nowhere, and `H ≥ 1`
bounds the words of the height of positive order. The cost is a power of `H`. -/
theorem exists_outerExact_unlift (N : ℕ) : ∃ (K : ℝ) (P : ℕ), 1 ≤ K ∧ ∀ {J H B : ℝ} {h d : Phys → ℝ}
    {e : Phys}, 1 ≤ H → ContDiff ℝ ∞ h → (∀ z, dampingAmbientWord J h [none] z ≠ 0) →
    1 / 2 ≤ |dampingAmbientWord J h [none] e| →
    (∀ w : List MixedLetter, 0 < w.length → w.length ≤ N + 1 → ‖dampingAmbientWord J h w e‖ ≤ H) →
    ContDiff ℝ N d →
    (∀ w : List MixedLetter, w.length ≤ N →
      ‖dampingAmbientWord J (fun z ↦ d (outerExactLift h z)) w e‖ ≤ B) →
    ∀ w : List MixedLetter, w.length ≤ N → ‖dampingAmbientWord J d w (outerExactLift h e)‖ ≤ K * H ^ P * B := by
  obtain ⟨K₀, P₀, hK₀, hinv⟩ := exists_inv_word_le N
  have hK₀' : 0 ≤ K₀ := zero_le_one.trans hK₀
  -- All words along the graphs of the words at fixed height.
  have key (k : ℕ) : ∃ (K : ℝ) (P : ℕ), 1 ≤ K ∧ ∀ {J H B : ℝ} {h d : Phys → ℝ} {e : Phys}, 1 ≤ H →
      ContDiff ℝ ∞ h → (∀ z, dampingAmbientWord J h [none] z ≠ 0) →
      1 / 2 ≤ |dampingAmbientWord J h [none] e| →
      (∀ w : List MixedLetter, 0 < w.length → w.length ≤ N + 1 → ‖dampingAmbientWord J h w e‖ ≤ H) →
      ContDiff ℝ N d →
      (∀ w : List MixedLetter, w.length ≤ N →
        ‖dampingAmbientWord J (fun z ↦ d (outerExactLift h z)) w e‖ ≤ B) →
      ∀ v w : List MixedLetter, v.length = k → v.length + w.length ≤ N →
        ‖dampingAmbientWord J (fun z ↦ dampingAmbientWord J d v (outerExactLift h z)) w e‖ ≤ K * H ^ P * B := by
    induction k with
    | zero =>
      refine ⟨1, 0, le_rfl, fun {J H B h d e} _ _ _ _ _ _ hB v w hv hw ↦ ?_⟩
      obtain rfl : v = [] := List.length_eq_zero_iff.mp hv
      rw [pow_zero, one_mul, one_mul]
      exact hB w (by simpa using hw)
    | succ k ih =>
      obtain ⟨K, P, hK, hrec⟩ := ih
      have hK' : 0 ≤ K := zero_le_one.trans hK
      refine ⟨K + 2 ^ N * (2 ^ N * K₀) * K, P + P₀ + 1, le_add_of_le_of_nonneg hK (by positivity), ?_⟩
      intro J H B h d e hH hh hne hhalf hw hd hB v w hv hlen
      obtain ⟨j, v, rfl⟩ : ∃ j u, v = j :: u := by
        cases v with
        | nil => simp at hv
        | cons j u => exact ⟨j, u, rfl⟩
      have hvk : v.length = k := by simpa using hv
      simp only [List.length_cons] at hlen
      have hH₀ : 0 ≤ H := zero_le_one.trans hH
      have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
      let n := w.length
      let g : Phys → ℝ := fun z ↦ dampingAmbientWord J d v (outerExactLift h z)
      let ψ : Phys → ℝ := fun z ↦ (dampingAmbientWord J h [none] z)⁻¹
      have hht : ContDiff ℝ ∞ (dampingAmbientWord J h [none]) := contDiff_outerExactWord hh [none]
      have hψ : ContDiff ℝ ∞ ψ := hht.inv hne
      have hf : ContDiff ℝ (n + 1 : ℕ) (dampingAmbientWord J d v) :=
        contDiff_dampingAmbientWord J hd v (by omega)
      have hhn {m : ℕ} : ContDiff ℝ m h := hh.of_le (by exact_mod_cast le_top)
      have hg : ContDiff ℝ (n + 1 : ℕ) g := hf.comp (contDiff_outerExactLift hhn)
      have hgn (j : MixedLetter) : ContDiffAt ℝ n (dampingAmbientWord J g [j]) e :=
        (contDiff_dampingAmbientWord J hg [j] (by simp [Nat.add_comm])).contDiffAt
      have hf₁ : ContDiff ℝ 1 (dampingAmbientWord J d v) := hf.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
      have hh₁ : ContDiff ℝ 1 h := hh.of_le (by simp)
      have hcn {f : Phys → ℝ} (hg : ContDiff ℝ ∞ f) : ContDiffAt ℝ n f e :=
        (hg.of_le (by exact_mod_cast le_top)).contDiffAt
      -- The height derivative along the graphs.
      have hnone (z : Phys) : dampingAmbientWord J d (none :: v) (outerExactLift h z) =
          ψ z * dampingAmbientWord J g [none] z := by
        have h₁ : dampingAmbientWord J g [none] z = _ := lift_time (Q := J) hh₁ hf₁ z
        rw [h₁]
        exact (inv_mul_cancel_left₀ (hne z) _).symm
      have hrecg (u : List MixedLetter) (hu : u.length ≤ n + 1) : ‖dampingAmbientWord J g u e‖ ≤ K * H ^ P * B :=
        hrec hH hh hne hhalf hw hd hB v u hvk (by omega)
      have hψw (u : List MixedLetter) (hu : u.length ≤ n) : ‖dampingAmbientWord J ψ u e‖ ≤ K₀ * H ^ P₀ :=
        hinv hH hht hne hhalf (fun w hw' ↦ by
          rw [← outerExactWord_append]
          exact hw _ (by simp) (by simp; omega)) u (by omega)
      have hgj (j : MixedLetter) (u : List MixedLetter) (hu : u.length ≤ n) :
          ‖dampingAmbientWord J (dampingAmbientWord J g [j]) u e‖ ≤ K * H ^ P * B := by
        rw [← outerExactWord_append]
        exact hrecg _ (by simp; omega)
      have hnN : n ≤ N := by omega
      have h2 : (2 : ℝ) ^ n ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hnN
      have hKHB : 0 ≤ K * H ^ P * B := by positivity
      have hpow₁ : H ^ (P₀ + P) ≤ H ^ (P + P₀ + 1) := pow_le_pow_right₀ hH (by omega)
      have hpow₂ : H ^ P ≤ H ^ (P + P₀ + 1) := pow_le_pow_right₀ hH (by omega)
      cases j with
      | none =>
        rw [show (fun z ↦ dampingAmbientWord J d (none :: v) (outerExactLift h z)) =
          fun z ↦ ψ z * dampingAmbientWord J g [none] z from funext hnone]
        refine (norm_word_mul_germ_le (hcn hψ) (hgn none) (by positivity) hKHB hψw (hgj none) w le_rfl).trans ?_
        have hone : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
        calc 2 ^ n * (K₀ * H ^ P₀ * (K * H ^ P * B)) = 2 ^ n * (K₀ * K) * H ^ (P₀ + P) * B := by ring
          _ ≤ 2 ^ N * (K₀ * K) * H ^ (P + P₀ + 1) * B := by gcongr
          _ ≤ 2 ^ N * (2 ^ N * (K₀ * K)) * H ^ (P + P₀ + 1) * B := by
            have : K₀ * K ≤ 2 ^ N * (K₀ * K) := le_mul_of_one_le_left (by positivity) hone
            gcongr
          _ ≤ (K + 2 ^ N * (2 ^ N * K₀) * K) * H ^ (P + P₀ + 1) * B := by
            have : 0 ≤ K * H ^ (P + P₀ + 1) * B := by positivity
            linarith only [this]
      | some l =>
        have hsome (z : Phys) : dampingAmbientWord J d (some l :: v) (outerExactLift h z) =
            dampingAmbientWord J g [some l] z +
              (-dampingAmbientWord J h [some l] z * ψ z) * dampingAmbientWord J g [none] z := by
          have h₁ : dampingAmbientWord J g [some l] z = _ := lift_letter (Q := J) hh₁ hf₁ l z
          have h₂ : dampingAmbientWord J (dampingAmbientWord J d v) [none] (outerExactLift h z) =
            ψ z * dampingAmbientWord J g [none] z := hnone z
          rw [h₁, h₂]
          change dampingAmbientWord J (dampingAmbientWord J d v) [some l] (outerExactLift h z) = _
          ring
        have hhl : ContDiff ℝ ∞ (fun z ↦ -dampingAmbientWord J h [some l] z) :=
          (contDiff_outerExactWord hh [some l]).neg
        have hhw (u : List MixedLetter) (hu : u.length ≤ n) :
            ‖dampingAmbientWord J (fun z ↦ -dampingAmbientWord J h [some l] z) u e‖ ≤ H := by
          have := congrFun (outerExactWord_clm (J := J) (-ContinuousLinearMap.id ℝ ℝ)
            (contDiff_outerExactWord (J := J) hh [some l]) u) e
          have h' : dampingAmbientWord J (fun z ↦ -dampingAmbientWord J h [some l] z) u e =
            -dampingAmbientWord J (dampingAmbientWord J h [some l]) u e := this
          rw [h', norm_neg, ← outerExactWord_append]
          exact hw _ (by simp) (by simp; omega)
        have hprod := fun u hu ↦ norm_word_mul_germ_le (J := J) (hcn hhl) (hcn hψ) hH₀
          (by positivity : 0 ≤ K₀ * H ^ P₀) hhw hψw u hu
        have hq := norm_word_mul_germ_le (hcn (hhl.mul hψ)) (hgn none) (by positivity) hKHB hprod
          (hgj none) w le_rfl
        rw [show (fun z ↦ dampingAmbientWord J d (some l :: v) (outerExactLift h z)) = fun z ↦
          dampingAmbientWord J g [some l] z +
            (-dampingAmbientWord J h [some l] z * ψ z) * dampingAmbientWord J g [none] z from funext hsome]
        have hsum := (outerExactWord_add_germ (J := J) (hgn (some l))
          ((hcn (hhl.mul hψ)).mul (hgn none)) w le_rfl).self_of_nhds
        refine (congrArg norm hsum).trans_le ((norm_add_le _ _).trans ((add_le_add (hgj (some l) w le_rfl) hq).trans ?_))
        calc K * H ^ P * B + 2 ^ n * (2 ^ n * (H * (K₀ * H ^ P₀)) * (K * H ^ P * B)) =
              K * H ^ P * B + 2 ^ n * (2 ^ n * (K₀ * K)) * H ^ (P + P₀ + 1) * B := by ring
          _ ≤ K * H ^ (P + P₀ + 1) * B + 2 ^ N * (2 ^ N * (K₀ * K)) * H ^ (P + P₀ + 1) * B := by gcongr
          _ = _ := by ring
  choose K P hK hkey using key
  let Kt := ∑ k ∈ Finset.range (N + 1), K k
  let Pt := ∑ k ∈ Finset.range (N + 1), P k
  have hKk (k : ℕ) (hk : k ≤ N) : K k ≤ Kt :=
    Finset.single_le_sum (f := K) (fun k _ ↦ zero_le_one.trans (hK k)) (Finset.mem_range.mpr (by omega))
  have hPk (k : ℕ) (hk : k ≤ N) : P k ≤ Pt :=
    Finset.single_le_sum (f := P) (fun k _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  refine ⟨Kt, Pt, (hK 0).trans (hKk 0 (Nat.zero_le _)), ?_⟩
  intro J H B h d e hH hh hne hhalf hw hd hB w hlen
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  refine (hkey w.length hH hh hne hhalf hw hd hB w [] rfl (by simpa using hlen)).trans ?_
  have h₁ := hKk _ hlen
  have h₂ : H ^ P w.length ≤ H ^ Pt := pow_le_pow_right₀ hH (hPk _ hlen)
  have h₃ : 0 ≤ Kt := (zero_le_one.trans (hK _)).trans h₁
  gcongr

end NLW
