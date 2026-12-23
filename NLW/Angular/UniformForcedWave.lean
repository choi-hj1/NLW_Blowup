module

public import NLW.Angular.ForcedWave
public import NLW.Angular.ProfileJets

import NLW.Angular.CharacteristicJets
import NLW.Angular.CharacteristicWeight
import NLW.Angular.ForcedRapid
import NLW.Angular.InverseLabelJets
import NLW.Angular.UniformCharacteristics
import NLW.Angular.UniformLabelIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform weighted jets of the forced Burgers wave

Forward and inverse characteristic translations each cost extra time decay.
The Jacobian factors and fixed-label damping preserve the linear forcing loss.
-/

public section

open Set
open scoped BigOperators ContDiff Nat

namespace NLW

local notation "WavePoint" => ℝ × (ℝ × ℝ) × ℝ
local notation "D[" a "]" => Set.prod (Ici a) (univ : Set ((ℝ × ℝ) × ℝ))

private theorem uniqueDiffOn_slab (a : ℝ) : UniqueDiffOn ℝ D[a] :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

/-- The angular Jacobian inherits uniform jets from the next order of the
forward characteristic, by differentiation in the angular label. -/
theorem exists_uniform_bound_iteratedFDerivWithin_burgJacobian
    {b n : ℝ} (hb : 0 < b) (v : ℝ × ℝ) (B : ℕ → ℝ) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : ℝ) (A : ℝ × ℝ → ℝ), 1 / 2 ≤ a →
      ContDiff ℝ ∞ A → (∀ j y, ‖iteratedFDeriv ℝ j A y‖ ≤ B j) →
      ∀ p ∈ D[a],
        ‖iteratedFDerivWithin ℝ m
          (fun q : WavePoint ↦ burgJacobian b n (A q.2.1) q.2.2 q.1) D[a] p‖ ≤ C := by
  obtain ⟨C, hC, hjet⟩ :=
    exists_uniform_bound_iteratedFDerivWithin_burgCharacteristic (n := n)
      hb v B (m + 1) (Nat.succ_pos m)
  let P : WavePoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ))
  let e : WavePoint := (0, 0, 1)
  let T : (WavePoint →L[ℝ] WavePoint) →L[ℝ] ℝ := P.comp (ContinuousLinearMap.apply ℝ WavePoint e)
  refine ⟨‖T‖ * C, mul_nonneg (norm_nonneg T) hC, ?_⟩
  intro a A ha hA hAB p hp
  let X : WavePoint → WavePoint := fun q ↦ burgCharacteristic b n (A q.2.1) v q.2.1 q.2.2 q.1
  have hX : ContDiff ℝ ∞ X := contDiff_burgCharacteristic_labels hA
  have hd := uniqueDiffOn_slab a
  have hEq : EqOn (fun q : WavePoint ↦ burgJacobian b n (A q.2.1) q.2.2 q.1)
      (T ∘ fderivWithin ℝ X D[a]) D[a] := by
    intro q hq
    have hcurve : HasDerivAt (fun θ : ℝ ↦ (q.1, q.2.1, θ)) e q.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have hproj := P.hasFDerivAt.comp q (hX.differentiable (by simp) q).hasFDerivAt
    have hder := hproj.comp_hasDerivAt q.2.2 hcurve
    have hangle := hasDerivAt_burgCharacteristic_angle b n (A q.2.1) v q.2.1 q.2.2 q.1
    change _ = P (fderivWithin ℝ X D[a] q e)
    rw [DifferentiableAt.fderivWithin (hX.differentiable (by simp) q) (hd q hq)]
    exact hangle.unique hder
  rw [iteratedFDerivWithin_congr hEq hp]
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ X D[a]) D[a] :=
    hX.contDiffOn.fderivWithin hd (by simp)
  calc
    _ ≤ ‖T‖ * ‖iteratedFDerivWithin ℝ m (fderivWithin ℝ X D[a]) D[a] p‖ :=
      T.norm_iteratedFDerivWithin_comp_left (hD p hp) hd hp (by simp)
    _ ≤ ‖T‖ * C := by
      rw [norm_iteratedFDerivWithin_fderivWithin hd hp]
      exact mul_le_mul_of_nonneg_left (hjet a A ha hA hAB p hp) (norm_nonneg T)

private theorem exists_bound_through {P : ℕ → ℝ → Prop}
    (hmono : ∀ k x y, x ≤ y → P k x → P k y)
    (hP : ∀ k, ∃ C : ℝ, P k C) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ k ≤ m, P k C := by
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := hP 0
    refine ⟨max 1 C, le_max_left _ _, fun k hk ↦ ?_⟩
    rw [Nat.eq_zero_of_le_zero hk]
    exact hmono 0 _ _ (le_max_right _ _) hC
  | succ m ih =>
    obtain ⟨D, hD, hd⟩ := ih
    obtain ⟨C, hC⟩ := hP (m + 1)
    refine ⟨max D C, hD.trans (le_max_left _ _), fun k hk ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · exact hmono _ _ _ (le_max_right _ _) hC
    · exact hmono _ _ _ (le_max_left _ _) (hd k (Nat.le_of_lt_succ hk))

private theorem weighted_comp_jet_le {a M K : ℝ} {S : Set (ℝ × ℝ)} {v : ℝ × ℝ}
    {f : WavePoint → ℝ} {X : WavePoint → WavePoint} {m j c : ℕ}
    (hf : ContDiffOn ℝ ∞ f D[a]) (hX : ContDiffOn ℝ ∞ X D[a])
    (htime : ∀ p ∈ D[a], (X p).1 = p.1)
    (hspace : ∀ p ∈ D[a], (X p).2.1 = p.2.1 + (p.1 - 1) • v ∨
      (X p).2.1 = p.2.1 - (p.1 - 1) • v)
    (hM : 0 ≤ M) (hK : 1 ≤ K)
    (hfJet : ∀ k ≤ m, ∀ p ∈ D[a], profileSlowWeight S (j + c) c (p.1, p.2.1) *
      ‖iteratedFDerivWithin ℝ k f D[a] p‖ ≤ M)
    (hXJet : ∀ k ≤ m, 0 < k → ∀ p ∈ D[a], ‖iteratedFDerivWithin ℝ k X D[a] p‖ ≤ K)
    {k : ℕ} (hk : k ≤ m) {p : WavePoint} (hp : p ∈ D[a]) :
    profileSlowWeight S j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ k (f ∘ X) D[a] p‖ ≤
      ((1 + ‖v‖) ^ c * (m.factorial * K ^ m)) * M := by
  have hmap : MapsTo X D[a] D[a] := fun q hq ↦ ⟨(htime q hq).symm ▸ hq.1, mem_univ _⟩
  let W := profileSlowWeight S (j + c) c ((X p).1, (X p).2.1)
  have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight ..)
  have hweight : profileSlowWeight S j c (p.1, p.2.1) ≤ (1 + ‖v‖) ^ c * W := by
    unfold W
    rw [htime p hp]
    rcases hspace p hp with h | h
    · rw [h]
      exact profile_slow_weight_le_translate_add S j c p.1 p.2.1 v
    · rw [h]
      exact profile_slow_weight_le_translate_sub S j c p.1 p.2.1 v
  have hd := uniqueDiffOn_slab a
  have hjet := norm_iteratedFDerivWithin_comp_le hf hX (by simp : (k : ℕ∞ω) ≤ ∞)
    hd hd hmap hp (C := M / W) (D := K)
    (fun i hi ↦ (le_div_iff₀ hW).mpr (by
      rw [mul_comm]
      exact hfJet i (hi.trans hk) (X p) (hmap hp)))
    (fun i hi him ↦ (hXJet i (him.trans hk) hi p hp).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hK hi))
  have hfactor : (k.factorial : ℝ) * K ^ k ≤ m.factorial * K ^ m :=
    mul_le_mul (Nat.cast_le.mpr (Nat.monotone_factorial hk)) (pow_le_pow_right₀ hK hk)
      (pow_nonneg (zero_le_one.trans hK) _) (Nat.cast_nonneg _)
  have hcoeff : 0 ≤ (1 + ‖v‖) ^ c := pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  calc
    _ ≤ ((1 + ‖v‖) ^ c * W) * _ := mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ ≤ ((1 + ‖v‖) ^ c * W) * (k.factorial * (M / W) * K ^ k) :=
      mul_le_mul_of_nonneg_left hjet (mul_nonneg hcoeff hW.le)
    _ = (1 + ‖v‖) ^ c * ((k.factorial * K ^ k) * M) := by
      rw [div_eq_mul_inv]
      calc
        _ = (1 + ‖v‖) ^ c * ((k.factorial * K ^ k) * M) * (W * W⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hW.ne', mul_one]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor hM) hcoeff

private theorem weighted_mul_jet_le {a M K : ℝ} {S : Set (ℝ × ℝ)} {f J : WavePoint → ℝ}
    {m j c : ℕ} (hf : ContDiffOn ℝ ∞ f D[a]) (hJ : ContDiffOn ℝ ∞ J D[a])
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hfJet : ∀ k ≤ m, ∀ p ∈ D[a], profileSlowWeight S j c (p.1, p.2.1) *
      ‖iteratedFDerivWithin ℝ k f D[a] p‖ ≤ M)
    (hJJet : ∀ k ≤ m, ∀ p ∈ D[a], ‖iteratedFDerivWithin ℝ k J D[a] p‖ ≤ K)
    {k : ℕ} (hk : k ≤ m) {p : WavePoint} (hp : p ∈ D[a]) :
    profileSlowWeight S j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ k (fun q ↦ f q * J q) D[a] p‖ ≤ (2 ^ m * K) * M := by
  let W := profileSlowWeight S j c (p.1, p.2.1)
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight ..)
  change W * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDerivWithin_mul_le hf hJ (uniqueDiffOn_slab a) hp (n := k) (by simp)) hW).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (M * K) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        _ = (k.choose i : ℝ) * ((W * ‖iteratedFDerivWithin ℝ i f D[a] p‖) *
            ‖iteratedFDerivWithin ℝ (k - i) J D[a] p‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul (hfJet i (hik.trans hk) p hp) (hJJet (k - i) ((Nat.sub_le _ _).trans hk) p hp)
            (norm_nonneg _) hM) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ k * (M * K) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      rw [mul_comm M K, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hK hM)

/-- For fixed Burgers coefficients, envelope jet majorants, and output orders,
one constant controls the forced wave for all initial times in `[1/2, 1]`.
The estimate needs source derivatives only through the output order. It retains
the spatial decay exponent `c` and spends `2 * c` additional time powers in the
source. The scalar source loss `L` appears linearly in the output. -/
theorem exists_uniform_weighted_iteratedFDerivWithin_forcedBurgWave_le
    {b n : ℝ} (hb : 0 < b) (v : ℝ × ℝ) (B : ℕ → ℝ) (m j c : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a L : ℝ} {A : ℝ × ℝ → ℝ} {g : WavePoint → ℝ} {S : Set (ℝ × ℝ)},
      a ∈ Icc (1 / 2 : ℝ) 1 → 1 ≤ L → ContDiff ℝ ∞ A →
      (∀ k y, ‖iteratedFDeriv ℝ k A y‖ ≤ B k) →
      (∀ t ≥ a, ∀ y, |n * A y * burgIntegral b t| ≤ 1 / 4) →
      ContDiffOn ℝ ∞ g D[a] →
      (∀ k ≤ m, ∀ p ∈ D[a], profileSlowWeight S (j + c + c) c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ k g D[a] p‖ ≤ L) →
      ∀ p ∈ D[a], profileSlowWeight S j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ m (forcedBurgWave b n a v A g) D[a] p‖ ≤ C * L := by
  choose KX hKX hXJet using fun k : ℕ ↦
    exists_uniform_bound_iteratedFDerivWithin_burgCharacteristic (n := n)
      hb v B (k + 1) (Nat.succ_pos k)
  choose KQ hKQ hQJet using fun k : ℕ ↦
    exists_uniform_bound_iteratedFDerivWithin_burgCharacteristicLabel_with_time (n := n)
      hb v B (k + 1) (Nat.succ_pos k)
  choose KJ hKJ hJJet using exists_uniform_bound_iteratedFDerivWithin_burgJacobian (n := n) hb v B
  choose KR hKR hRJet using
    exists_uniform_bound_iteratedFDerivWithin_inv_burgJacobian (n := n) hb B
  choose KI hKI hIJet using
    exists_uniform_norm_iteratedFDerivWithin_labelDampedIntegral_le
      (E := (ℝ × ℝ) × ℝ) hb (j + c)
  let H (k : ℕ) := max (max (KX k) (KQ k)) (max (KJ k) (max (KR k) (KI k)))
  obtain ⟨K, hK, hKbound⟩ := exists_bound_through (P := fun k C ↦ H k ≤ C)
    (fun _ _ _ h₁ h₂ ↦ h₂.trans h₁) (fun k ↦ ⟨H k, le_rfl⟩) m
  have hXK {k : ℕ} (hk : k ≤ m) : KX k ≤ K :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (hKbound k hk))
  have hQK {k : ℕ} (hk : k ≤ m) : KQ k ≤ K :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (hKbound k hk))
  have hJK {k : ℕ} (hk : k ≤ m) : KJ k ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hKbound k hk))
  have hRK {k : ℕ} (hk : k ≤ m) : KR k ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hKbound k hk)))
  have hIK {k : ℕ} (hk : k ≤ m) : KI k ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hKbound k hk)))
  let C₁ : ℝ := (1 + ‖v‖) ^ c * (m.factorial * K ^ m)
  let C₂ : ℝ := 2 ^ m * K
  have hK₀ := zero_le_one.trans hK
  have hC₁ : 0 ≤ C₁ := mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hK₀ _))
  have hC₂ : 0 ≤ C₂ := mul_nonneg (pow_nonneg (by norm_num) _) hK₀
  refine ⟨C₁ * (C₂ * (K * (C₂ * C₁))),
    mul_nonneg hC₁ (mul_nonneg hC₂ (mul_nonneg hK₀ (mul_nonneg hC₂ hC₁))), ?_⟩
  intro a L A g S ha hL hA hAB hsmall hg hgJet p hp
  let X : WavePoint → WavePoint := fun q ↦ burgCharacteristic b n (A q.2.1) v q.2.1 q.2.2 q.1
  let J : WavePoint → ℝ := fun q ↦ burgJacobian b n (A q.2.1) q.2.2 q.1
  let Q : WavePoint → WavePoint := fun q ↦ (q.1, burgCharacteristicLabel b n v A q)
  let G := forcedBurgCharacteristicSource b n v A g
  let U := labelDampedIntegral b a G
  let R : WavePoint → ℝ := fun q ↦ (J q)⁻¹
  have hL₀ := zero_le_one.trans hL
  have hX : ContDiffOn ℝ ∞ X D[a] := (contDiff_burgCharacteristic_labels hA).contDiffOn
  have hJ : ContDiffOn ℝ ∞ J D[a] := (contDiff_burgJacobian_labels hA).contDiffOn
  have hR : ContDiffOn ℝ ∞ R D[a] := contDiffOn_inv_burgJacobian_labels hA
    (fun q hq ↦ hsmall q.1 hq.1 q.2.1)
  have hQ : ContDiffOn ℝ ∞ Q D[a] := contDiffOn_burgCharacteristicLabel_with_time hA
    (fun q hq ↦ (hsmall q.1 hq _).trans_lt (by norm_num))
  have hXtime : ∀ q ∈ D[a], (X q).1 = q.1 := fun _ _ ↦ rfl
  have hXspace : ∀ q ∈ D[a], (X q).2.1 = q.2.1 + (q.1 - 1) • v ∨
      (X q).2.1 = q.2.1 - (q.1 - 1) • v := fun _ _ ↦ Or.inl rfl
  have hQtime : ∀ q ∈ D[a], (Q q).1 = q.1 := fun _ _ ↦ rfl
  have hQspace : ∀ q ∈ D[a], (Q q).2.1 = q.2.1 + (q.1 - 1) • v ∨
      (Q q).2.1 = q.2.1 - (q.1 - 1) • v := fun _ _ ↦ Or.inr rfl
  have hXbound (k : ℕ) (hk : k ≤ m) (hk₀ : 0 < k) (q : WavePoint) (hq : q ∈ D[a]) :
      ‖iteratedFDerivWithin ℝ k X D[a] q‖ ≤ K := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    exact (hXJet i a A ha.1 hA hAB q hq).trans (hXK ((Nat.le_succ i).trans hk))
  have hQbound (k : ℕ) (hk : k ≤ m) (hk₀ : 0 < k) (q : WavePoint) (hq : q ∈ D[a]) :
      ‖iteratedFDerivWithin ℝ k Q D[a] q‖ ≤ K := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    exact (hQJet i a A ha.1 hA hAB hsmall q hq).trans (hQK ((Nat.le_succ i).trans hk))
  have hPullback : ContDiffOn ℝ ∞ (g ∘ X) D[a] :=
    hg.comp hX (mapsTo_burgCharacteristic_labels a b n v A)
  have hG_eq : G = fun q ↦ (g ∘ X) q * J q := funext fun _ ↦ mul_comm _ _
  have hG : ContDiffOn ℝ ∞ G D[a] := hG_eq.symm ▸ (hPullback.mul hJ)
  have hGbound (k : ℕ) (hk : k ≤ m) (q : WavePoint) (hq : q ∈ D[a]) :
      profileSlowWeight S (j + c) c (q.1, q.2.1) *
        ‖iteratedFDerivWithin ℝ k G D[a] q‖ ≤ C₂ * (C₁ * L) := by
    rw [hG_eq]
    exact weighted_mul_jet_le hPullback hJ (mul_nonneg hC₁ hL₀) hK₀
      (fun i hi r hr ↦ weighted_comp_jet_le hg hX hXtime hXspace hL₀ hK hgJet hXbound hi hr)
      (fun i hi r hr ↦ (hJJet i a A ha.1 hA hAB r hr).trans (hJK hi)) hk hq
  have hU : ContDiffOn ℝ ∞ U D[a] := contDiffOn_labelDampedIntegral hG
  have hG₀ := mul_nonneg hC₂ (mul_nonneg hC₁ hL₀)
  have hUbound (k : ℕ) (hk : k ≤ m) (q : WavePoint) (hq : q ∈ D[a]) :
      profileSlowWeight S (j + c) c (q.1, q.2.1) *
        ‖iteratedFDerivWithin ℝ k U D[a] q‖ ≤ K * (C₂ * (C₁ * L)) := by
    let W (z : (ℝ × ℝ) × ℝ) := (1 + Metric.infDist z.1 S) ^ c
    have hW (z : (ℝ × ℝ) × ℝ) : 0 ≤ W z :=
      pow_nonneg (add_nonneg zero_le_one Metric.infDist_nonneg) _
    have hweight (r : WavePoint) : W r.2 * (1 + |r.1|) ^ (j + c) =
        profileSlowWeight S (j + c) c (r.1, r.2.1) := mul_comm _ _
    have ha' : a ∈ Icc (0 : ℝ) 1 :=
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1, ha.2⟩
    rw [← hweight]
    exact (hIJet k ha' hG hW hG₀ (fun i hi r hr ↦ hweight r ▸ hGbound i (hi.trans hk) r hr)
      q hq).trans (mul_le_mul_of_nonneg_right (hIK hk) hG₀)
  have hwave : forcedBurgWave b n a v A g = (fun q ↦ U q * R q) ∘ Q := by
    funext q
    simp only [forcedBurgWave, forcedBurgCharacteristic_eq_labelDampedIntegral_div,
      Function.comp_apply, U, R, J, Q, G, div_eq_mul_inv]
  rw [hwave]
  have hout := weighted_comp_jet_le (hU.mul hR) hQ hQtime hQspace
    (mul_nonneg hC₂ (mul_nonneg hK₀ hG₀)) hK
    (fun k hk q hq ↦ weighted_mul_jet_le hU hR (mul_nonneg hK₀ hG₀) hK₀ hUbound
      (fun i hi r hr ↦ (hRJet i a A ha.1 hA hAB hsmall r hr).trans (hRK hi)) hk hq)
    hQbound (le_refl m) hp (j := j) (c := c)
  exact hout.trans_eq (by change C₁ * (C₂ * (K * (C₂ * (C₁ * L)))) = _; ring)


/-- A family of smooth scalar sources with common rapid time and spatial-distance
bounds gives smooth forced Burgers waves with common bounds for all joint within
jets. Initial times, envelopes, and reference sets may vary. The constants
depend on the common envelope and source majorants and the fixed Burgers
coefficients, with the same single scalar loss for each member. -/
theorem uniform_profile_rapid_forcedBurgWave {ι : Type*} {b n : ℝ} (hb : 0 < b)
    (v : ℝ × ℝ) (B : ℕ → ℝ) {a L : ι → ℝ} {A : ι → ℝ × ℝ → ℝ}
    {g : ι → WavePoint → ℝ} {S : ι → Set (ℝ × ℝ)}
    (ha : ∀ i, a i ∈ Icc (1 / 2 : ℝ) 1) (hL : ∀ i, 1 ≤ L i)
    (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hAB : ∀ i k y, ‖iteratedFDeriv ℝ k (A i) y‖ ≤ B k)
    (hsmall : ∀ i, ∀ t ≥ a i, ∀ y, |n * A i y * burgIntegral b t| ≤ 1 / 4)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) D[a i])
    (hsource : ∀ m j c : ℕ, ∃ M : ℝ, ∀ i, ∀ p ∈ D[a i],
      profileSlowWeight (S i) j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ m (g i) D[a i] p‖ ≤ M * L i) :
    (∀ i, ContDiffOn ℝ ∞ (forcedBurgWave b n (a i) v (A i) (g i)) D[a i]) ∧
      ∀ m j c : ℕ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ p ∈ D[a i],
        profileSlowWeight (S i) j c (p.1, p.2.1) *
          ‖iteratedFDerivWithin ℝ m (forcedBurgWave b n (a i) v (A i) (g i))
            D[a i] p‖ ≤ C * L i := by
  refine ⟨fun i ↦ ?_, fun m j c ↦ ?_⟩
  · exact (profile_rapid_forcedBurgWave (n := n) (v := v) (S := S i) hb (hA i)
      (fun k ↦ ⟨max 0 (B k), le_max_left _ _, fun y ↦ (hAB i k y).trans (le_max_right _ _)⟩)
      (hsmall i) (hg i) (fun k j c ↦ by
        obtain ⟨M, hM⟩ := hsource k j c
        exact ⟨M * L i, hM i⟩)).1
  · obtain ⟨M, hM, hbound⟩ := exists_bound_through
      (P := fun k M ↦ ∀ i, ∀ p ∈ D[a i], profileSlowWeight (S i) (j + c + c) c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ k (g i) D[a i] p‖ ≤ M * L i)
      (fun k x y hxy hx i p hp ↦
        (hx i p hp).trans (mul_le_mul_of_nonneg_right hxy (zero_le_one.trans (hL i))))
      (fun k ↦ hsource k (j + c + c) c) m
    obtain ⟨C, hC, hwave⟩ :=
      exists_uniform_weighted_iteratedFDerivWithin_forcedBurgWave_le (n := n) hb v B m j c
    refine ⟨C * M, mul_nonneg hC (zero_le_one.trans hM), fun i p hp ↦ ?_⟩
    have hML : 1 ≤ M * L i :=
      (hL i).trans (le_mul_of_one_le_left (zero_le_one.trans (hL i)) hM)
    exact (hwave (ha i) hML (hA i) (hAB i) (hsmall i) (hg i)
      (fun k hk ↦ hbound k hk i) p hp).trans_eq (mul_assoc C M (L i)).symm

end NLW
