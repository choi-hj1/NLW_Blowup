module

public import NLW.Acoustic.OuterExactJetWords
import all NLW.Acoustic.OuterExactJetWords
import all NLW.Acoustic.OuterExactJetFrame
import all NLW.Acoustic.OuterExactTwoJet
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scaled two-jet is bounded by words at fixed height

Section 6.2, for (6.9). The words through order `n` of the scaled two-jet of a function in a cap are
at most `K (1 + ‖Ω‖)² ε⁻² Hⁿ` times the bound of its words through order `n + 2` at fixed height, at
the same point of the moving graph. The constant `K` depends on the retraction to the cap and on `n`
only, not on `J ≥ 1`.

The results summarized here hold under the hypotheses of `exists_outerExactTwoJet_word_le`.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

private theorem norm_word_mul_le {J : ℝ} {u v : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {e : ℝ × E} {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hua : ∀ p : List MixedLetter, p.length ≤ n → ‖dampingAmbientWord J u p e‖ ≤ a)
    (hvb : ∀ p : List MixedLetter, p.length ≤ n → ‖dampingAmbientWord J v p e‖ ≤ b)
    (w : List MixedLetter) (hw : w.length ≤ n) :
    ‖dampingAmbientWord J (fun z ↦ u z * v z) w e‖ ≤ 2 ^ n * (a * b) := by
  have h := norm_outerExactWord_bilin_le (ContinuousLinearMap.mul ℝ ℝ) hu hv ha hua hvb w hw
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_of_le_one_left (mul_nonneg ha hb) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

private theorem norm_word_const_mul {J c : ℝ} {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u) (e : ℝ × E)
    (w : List MixedLetter) : ‖dampingAmbientWord J (fun z ↦ c * u z) w e‖ =
      |c| * ‖dampingAmbientWord J u w e‖ := by
  have h := congrFun (outerExactWord_clm (J := J) (c • ContinuousLinearMap.id ℝ ℝ) hu w) e
  have h' : dampingAmbientWord J (fun z ↦ c * u z) w e = c * dampingAmbientWord J u w e := h
  rw [h', norm_mul, Real.norm_eq_abs c]

private theorem norm_word_sum_le {J : ℝ} {ι : Type} [Fintype ι] {F : ι → ℝ × E → ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (e : ℝ × E) (w : List MixedLetter) {b : ℝ}
    (h : ∀ i, ‖dampingAmbientWord J (F i) w e‖ ≤ b) :
    ‖dampingAmbientWord J (fun z ↦ ∑ i, F i z) w e‖ ≤ Fintype.card ι * b := by
  rw [outerExactWord_sum _ (fun i _ ↦ hF i) w]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

private theorem abs_jetScale_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (i : Fin 4) :
    |outerExactJetScale ε i| ≤ ε⁻¹ := by
  have h := (one_le_inv₀ hε).mpr hε₁
  unfold outerExactJetScale
  split_ifs
  · rwa [abs_one]
  · rw [abs_of_nonneg (inv_nonneg.mpr hε.le)]

variable {p : UnitSphere} {ρ : Space → UnitSphere} {r : ℝ}

/-- The words of the first scaled derivatives. -/
private theorem norm_word_differential_le {n : ℕ} {ε J a G : ℝ} {Ω : Angles} {height w : Phys → ℝ}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hh : ContDiff ℝ ∞ height) (hw : ContDiff ℝ ∞ w) (ha : 0 ≤ a) (hG : 0 ≤ G) {e : ℝ × E}
    (hc : ∀ i j (q : List MixedLetter), q.length ≤ n →
      ‖dampingAmbientWord J (fun z : ℝ × E ↦ outerExactJetCoeff Ω p i j (ρ z.2.2)) q e‖ ≤ a)
    (hg : ∀ (j : MixedLetter) (q : List MixedLetter), q.length ≤ n →
      ‖dampingAmbientWord J (fun z ↦ dampingAmbientWord J w [j] (outerExactFoot height ρ z)) q e‖ ≤ G)
    (i : Fin 4) (q : List MixedLetter) (hq : q.length ≤ n) :
    ‖dampingAmbientWord J (fun z : ℝ × E ↦ acousticPhysicalProfileDifferential ε J Ω w
      (outerExactFoot height ρ z) (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)) q e‖ ≤
        6 * (2 ^ n * ((ε⁻¹ * a) * G)) := by
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  have hcs (j : MixedLetter) := contDiff_jetCoeff hρ hcap Ω i j
  have hsc (j : MixedLetter) : ContDiff ℝ ∞ (fun z : ℝ × E ↦
      outerExactJetScale ε i * outerExactJetCoeff Ω p i j (ρ z.2.2)) := contDiff_const.mul (hcs j)
  have hgs (j : MixedLetter) : ContDiff ℝ ∞ (fun z ↦
      dampingAmbientWord J w [j] (outerExactFoot height ρ z)) :=
    (contDiff_outerExactWord hw [j]).comp (contDiff_outerExactFoot hh hρ)
  have hfun : (fun z : ℝ × E ↦ acousticPhysicalProfileDifferential ε J Ω w
      (outerExactFoot height ρ z) (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)) =
        fun z ↦ ∑ j : MixedLetter, (outerExactJetScale ε i * outerExactJetCoeff Ω p i j (ρ z.2.2)) *
          dampingAmbientWord J w [j] (outerExactFoot height ρ z) :=
    funext fun z ↦ outerExactDifferential_eq _ _ (ρ z.2.2) (hcap _) i
  rw [hfun]
  refine norm_word_sum_le (fun j ↦ (hsc j).mul (hgs j)) e q fun j ↦ ?_
  refine norm_word_mul_le (hsc j) (hgs j) (mul_nonneg hεi ha) hG (fun p hp ↦ ?_) (hg j) q hq
  rw [norm_word_const_mul (hcs j)]
  exact mul_le_mul (abs_jetScale_le hε hε₁ i) (hc i j p hp) (norm_nonneg _) hεi

/-- The words of the second scaled derivatives. -/
private theorem norm_word_hessian_le {n : ℕ} {ε J a b G : ℝ} {Ω : Angles} {height w : Phys → ℝ}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hJ : 1 ≤ J)
    (hh : ContDiff ℝ ∞ height) (hw : ContDiff ℝ ∞ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G)
    {e : ℝ × E}
    (hc : ∀ i j (q : List MixedLetter), q.length ≤ n →
      ‖dampingAmbientWord J (fun z : ℝ × E ↦ outerExactJetCoeff Ω p i j (ρ z.2.2)) q e‖ ≤ a)
    (hbr : ∀ l l' m (q : List MixedLetter), q.length ≤ n →
      ‖dampingAmbientWord J (fun z : ℝ × E ↦ outerExactJetBracket l l' m (ρ z.2.2)) q e‖ ≤ b)
    (hg : ∀ (v : List MixedLetter) (q : List MixedLetter), v.length ≤ 2 → q.length ≤ n →
      ‖dampingAmbientWord J (fun z ↦ dampingAmbientWord J w v (outerExactFoot height ρ z)) q e‖ ≤ G)
    (i k : Fin 4) (q : List MixedLetter) (hq : q.length ≤ n) :
    ‖dampingAmbientWord J (fun z : ℝ × E ↦ acousticPhysicalProfileHessian ε J Ω w
      (outerExactFoot height ρ z) (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)
        (acousticCapPhysicalDirections p (ρ z.2.2 : Space) k)) q e‖ ≤
          (36 + 27 * b) * (8 ^ n * ((ε⁻¹ * a) ^ 2 * G)) := by
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  let s := ε⁻¹ * a
  have hs : 0 ≤ s := mul_nonneg hεi ha
  let c (i : Fin 4) (j : MixedLetter) (z : ℝ × E) : ℝ :=
    outerExactJetScale ε i * outerExactJetCoeff Ω p i j (ρ z.2.2)
  let g (v : List MixedLetter) (z : ℝ × E) : ℝ := dampingAmbientWord J w v (outerExactFoot height ρ z)
  let β (l l' m : Fin 3) (z : ℝ × E) : ℝ := J⁻¹ * outerExactJetBracket l l' m (ρ z.2.2)
  have hcs (i : Fin 4) (j : MixedLetter) : ContDiff ℝ ∞ (c i j) :=
    contDiff_const.mul (contDiff_jetCoeff hρ hcap Ω i j)
  have hgs (v : List MixedLetter) : ContDiff ℝ ∞ (g v) :=
    (contDiff_outerExactWord hw v).comp (contDiff_outerExactFoot hh hρ)
  have hβ₀ (l l' m : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ × E ↦ outerExactJetBracket l l' m (ρ z.2.2)) :=
    (contDiff_jetBracket hρ l l' m).comp contDiff_snd.snd
  have hβs (l l' m : Fin 3) : ContDiff ℝ ∞ (β l l' m) := contDiff_const.mul (hβ₀ l l' m)
  have hcw (i : Fin 4) (j : MixedLetter) (q : List MixedLetter) (hq : q.length ≤ n) :
      ‖dampingAmbientWord J (c i j) q e‖ ≤ s := by
    rw [norm_word_const_mul (contDiff_jetCoeff hρ hcap Ω i j)]
    exact mul_le_mul (abs_jetScale_le hε hε₁ i) (hc i j q hq) (norm_nonneg _) hεi
  have hβw (l l' m : Fin 3) (q : List MixedLetter) (hq : q.length ≤ n) :
      ‖dampingAmbientWord J (β l l' m) q e‖ ≤ b := by
    rw [norm_word_const_mul (hβ₀ l l' m), abs_of_nonneg (inv_nonneg.mpr hJ₀.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hJ)).trans (hbr l l' m q hq)
  have hcc (i k : Fin 4) (j l : MixedLetter) (q : List MixedLetter) (hq : q.length ≤ n) :
      ‖dampingAmbientWord J (fun z ↦ c i j z * c k l z) q e‖ ≤ 2 ^ n * (s * s) :=
    norm_word_mul_le (hcs i j) (hcs k l) hs hs (hcw i j) (hcw k l) q hq
  have hA (j l : MixedLetter) : ContDiff ℝ ∞ (fun z ↦ (c i j z * c k l z) * g [j, l] z) :=
    ((hcs i j).mul (hcs k l)).mul (hgs _)
  have hB (l' l m : Fin 3) : ContDiff ℝ ∞ (fun z ↦
      (c k (some (.inr l)) z * c i (some (.inr m)) z) * β l' l m z) :=
    ((hcs k _).mul (hcs i _)).mul (hβs _ _ _)
  have hB' (l' : Fin 3) : ContDiff ℝ ∞ (fun z ↦ ∑ l, ∑ m,
      (c k (some (.inr l)) z * c i (some (.inr m)) z) * β l' l m z) :=
    ContDiff.sum fun l _ ↦ ContDiff.sum fun m _ ↦ hB l' l m
  have hfun : (fun z : ℝ × E ↦ acousticPhysicalProfileHessian ε J Ω w (outerExactFoot height ρ z)
      (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)
        (acousticCapPhysicalDirections p (ρ z.2.2 : Space) k)) = fun z ↦
          (∑ j : MixedLetter, ∑ l : MixedLetter, (c i j z * c k l z) * g [j, l] z) +
            (-1) * ∑ l', (∑ l, ∑ m, (c k (some (.inr l)) z * c i (some (.inr m)) z) * β l' l m z) *
              g [some (.inr l')] z := by
    funext z
    have h := outerExactHessian_eq (ε := ε) (J := J) (Ω := Ω) (f := w) hJ₀.ne'
      (height (z.1, z.2.1, (ρ z.2.2 : Space))) z.2.1 (ρ z.2.2) (hcap _)
      (hw.contDiffAt.of_le (by simp)) i k
    refine h.trans ?_
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  have h₁ : ‖dampingAmbientWord J (fun z ↦ ∑ j : MixedLetter, ∑ l : MixedLetter,
      (c i j z * c k l z) * g [j, l] z) q e‖ ≤ 6 * (6 * (2 ^ n * ((2 ^ n * (s * s)) * G))) :=
    norm_word_sum_le (fun j ↦ ContDiff.sum fun l _ ↦ hA j l) e q fun j ↦
      norm_word_sum_le (fun l ↦ hA j l) e q fun l ↦
        norm_word_mul_le ((hcs i j).mul (hcs k l)) (hgs _) (by positivity) hG (hcc i k j l)
          (fun v hv ↦ hg _ v le_rfl hv) q hq
  have h₂ : ‖dampingAmbientWord J (fun z ↦ ∑ l', (∑ l, ∑ m,
      (c k (some (.inr l)) z * c i (some (.inr m)) z) * β l' l m z) * g [some (.inr l')] z) q e‖ ≤
        3 * (2 ^ n * ((3 * (3 * (2 ^ n * ((2 ^ n * (s * s)) * b)))) * G)) :=
    norm_word_sum_le (fun l' ↦ (hB' l').mul (hgs _)) e q fun l' ↦
      norm_word_mul_le (hB' l') (hgs _) (by positivity) hG
        (fun v hv ↦ norm_word_sum_le (fun l ↦ ContDiff.sum fun m _ ↦ hB l' l m) e v fun l ↦
          norm_word_sum_le (fun m ↦ hB l' l m) e v fun m ↦
            norm_word_mul_le ((hcs k _).mul (hcs i _)) (hβs _ _ _) (by positivity) hb
              (hcc k i _ _) (hβw _ _ _) v hv)
        (fun v hv ↦ hg _ v one_le_two hv) q hq
  have hs₁ : ContDiff ℝ ∞ (fun z ↦ ∑ j : MixedLetter, ∑ l : MixedLetter,
      (c i j z * c k l z) * g [j, l] z) := ContDiff.sum fun j _ ↦ ContDiff.sum fun l _ ↦ hA j l
  have hs₂ : ContDiff ℝ ∞ (fun z ↦ ∑ l', (∑ l, ∑ m,
      (c k (some (.inr l)) z * c i (some (.inr m)) z) * β l' l m z) * g [some (.inr l')] z) :=
    ContDiff.sum fun l' _ ↦ (hB' l').mul (hgs _)
  rw [hfun, congrFun (outerExactWord_add hs₁ (contDiff_const.mul hs₂) q) e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_word_const_mul hs₂, abs_neg, abs_one, one_mul]
  refine (add_le_add h₁ h₂).trans ?_
  have h48 : (4 : ℝ) ^ n ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h22 : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  have h222 : (2 : ℝ) ^ n * (2 ^ n * 2 ^ n) = 8 ^ n := by rw [h22, ← mul_pow]; norm_num
  have hsG : 0 ≤ s ^ 2 * G := by positivity
  calc _ = 36 * ((2 ^ n * 2 ^ n) * (s ^ 2 * G)) +
        27 * b * ((2 ^ n * (2 ^ n * 2 ^ n)) * (s ^ 2 * G)) := by ring
    _ ≤ 36 * (8 ^ n * (s ^ 2 * G)) + 27 * b * (8 ^ n * (s ^ 2 * G)) := by
      rw [h222, h22]
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h48 hsG)
        (by norm_num)) le_rfl
    _ = _ := by ring

/-- The entries of the second derivatives of the scalar jet. -/
private theorem comparisonSecond_entry (k : Fin 10) : ∃ (i j : Fin 4) (c : ℝ), |c| ≤ 2 ∧
    ∀ (y : Space) (H : AcousticPhysicalDirection →L[ℝ] AcousticPhysicalDirection →L[ℝ] ℝ),
      acousticCapComparisonSecond p y H k =
        c * H (acousticCapPhysicalDirections p y i) (acousticCapPhysicalDirections p y j) := by
  have h2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have h1 : |(1 : ℝ)| ≤ 2 := by norm_num
  fin_cases k
  · exact ⟨0, 0, 2, h2, fun _ _ ↦ rfl⟩
  · exact ⟨1, 0, 2, h2, fun _ _ ↦ rfl⟩
  · exact ⟨1, 1, 1, h1, fun _ _ ↦ (one_mul _).symm⟩
  · exact ⟨0, 2, 1, h1, fun _ _ ↦ (one_mul _).symm⟩
  · exact ⟨0, 3, 1, h1, fun _ _ ↦ (one_mul _).symm⟩
  · exact ⟨1, 2, 1, h1, fun _ _ ↦ (one_mul _).symm⟩
  · exact ⟨1, 3, 1, h1, fun _ _ ↦ (one_mul _).symm⟩
  · exact ⟨2, 2, 1, h1, fun _ _ ↦ (one_mul _).symm⟩
  · exact ⟨2, 3, 1, h1, fun _ _ ↦ (one_mul _).symm⟩
  · exact ⟨3, 3, 1, h1, fun _ _ ↦ (one_mul _).symm⟩

/-- Section 6.2: the words through order `n` of the scaled two-jet of a smooth function `w` in a
cap, for `0 < ε ≤ 1`, `J ≥ 1`, `H ≥ 1` and a smooth height with nonzero speed. If the words of the
height of positive order through `n` are at most `H` and the words of `w` through order `n + 2` at
fixed height are at most `B` at the foot of the point, those of the two-jet are at most `K (1 +
‖Ω‖)² ε⁻² Hⁿ B`. The constant `K` depends on the retraction and on `n` only. -/
theorem exists_outerExactTwoJet_word_le (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap p r) (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ε J H B : ℝ} {Ω : Angles} {height w : Phys → ℝ},
      0 < ε → ε ≤ 1 → 1 ≤ J → 1 ≤ H → ContDiff ℝ ∞ height →
      (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) → ContDiff ℝ ∞ w →
      ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      (∀ q : List MixedLetter, 0 < q.length → q.length ≤ n →
        ‖dampingAmbientWord J height q (t, (θ, (ρ (y : Space) : Space)))‖ ≤ H) →
      (∀ q : List MixedLetter, q.length ≤ n + 2 →
        ‖dampingAmbientWord J w q (outerExactFoot height ρ (t, (θ, (y : Space))))‖ ≤ B) →
      ∀ q : List MixedLetter, q.length ≤ n →
        ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height p ρ w) q (t, (θ, (y : Space)))‖ ≤
          K * (1 + ‖Ω‖) ^ 2 * (ε ^ 2)⁻¹ * H ^ n * B := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_jetCoeff_word hρ hcap n
  obtain ⟨K₂, hK₂, h₂⟩ := exists_jetBracket_word hρ n
  obtain ⟨K₃, hK₃, h₃⟩ := exists_outerExactFoot_word_le hρ n
  have hK₁₀ : 0 ≤ K₁ := zero_le_one.trans hK₁
  have hK₂₀ : 0 ≤ K₂ := zero_le_one.trans hK₂
  have hK₃₀ : 0 ≤ K₃ := zero_le_one.trans hK₃
  let K := 2 * ((36 + 27 * K₂) * (8 ^ n * (K₁ ^ 2 * K₃)))
  have h8 : (1 : ℝ) ≤ 8 ^ n := one_le_pow₀ (by norm_num)
  have hKK : K₃ ≤ 8 ^ n * (K₁ ^ 2 * K₃) := by
    have h : 1 ≤ 8 ^ n * K₁ ^ 2 := one_le_mul_of_one_le_of_one_le h8 (one_le_pow₀ hK₁)
    calc K₃ ≤ (8 ^ n * K₁ ^ 2) * K₃ := le_mul_of_one_le_left hK₃₀ h
      _ = _ := by ring
  have hK : 1 ≤ K := by
    have h := mul_nonneg hK₂₀ (hK₃₀.trans hKK)
    simp only [K]
    nlinarith only [hK₃, hKK, h]
  refine ⟨K, hK, ?_⟩
  intro ε J H B Ω height w hε hε₁ hJ hH hh hrate hw t θ y hheight hB q hq
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  let e : ℝ × E := (t, (θ, (y : Space)))
  let a := K₁ * (1 + ‖Ω‖)
  let G := K₃ * H ^ n * B
  have hΩ : 0 ≤ ‖Ω‖ := norm_nonneg _
  have ha₁ : 1 ≤ a := one_le_mul_of_one_le_of_one_le hK₁ (le_add_of_nonneg_right hΩ)
  have ha : 0 ≤ a := zero_le_one.trans ha₁
  have hG : 0 ≤ G := by positivity
  have hsa : 1 ≤ ε⁻¹ * a := one_le_mul_of_one_le_of_one_le hεi ha₁
  have hg (v q : List MixedLetter) (hv : v.length ≤ 2) (hq : q.length ≤ n) :
      ‖dampingAmbientWord J (fun z ↦ dampingAmbientWord J w v (outerExactFoot height ρ z)) q e‖ ≤ G :=
    h₃ hJ hH hh (contDiff_outerExactWord hw v) t θ y hheight (fun p hp ↦ by
      rw [← outerExactWord_append]
      exact hB _ (by simp; omega)) q hq
  -- The bound of all entries.
  let M := (36 + 27 * K₂) * (8 ^ n * ((ε⁻¹ * a) ^ 2 * G))
  have hM : 0 ≤ M := by positivity
  have hfin : K * (1 + ‖Ω‖) ^ 2 * (ε ^ 2)⁻¹ * H ^ n * B = 2 * M := by
    simp only [K, M, a, G]
    rw [← inv_pow]
    ring
  have hsq : 1 ≤ (ε⁻¹ * a) ^ 2 := one_le_pow₀ hsa
  have hGM : 2 * G ≤ 2 * M := by
    have h : G ≤ 8 ^ n * ((ε⁻¹ * a) ^ 2 * G) := by
      calc G ≤ (8 ^ n * (ε⁻¹ * a) ^ 2) * G :=
            le_mul_of_one_le_left hG (one_le_mul_of_one_le_of_one_le h8 hsq)
        _ = _ := by ring
    have h' := mul_nonneg hK₂₀ (hG.trans h)
    simp only [M]
    nlinarith only [h, h', hG]
  have hD (i : Fin 4) : ‖dampingAmbientWord J (fun z : ℝ × E ↦ acousticPhysicalProfileDifferential ε J
      Ω w (outerExactFoot height ρ z) (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)) q e‖ ≤ M := by
    refine (norm_word_differential_le hρ hcap hε hε₁ hh hw ha hG
      (fun i j q hq ↦ h₁ hJ Ω i j t θ y q hq) (fun j q hq ↦ hg [j] q one_le_two hq) i q hq).trans ?_
    have h28 : (2 : ℝ) ^ n ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h' : 2 ^ n * ((ε⁻¹ * a) * G) ≤ 8 ^ n * ((ε⁻¹ * a) ^ 2 * G) :=
      mul_le_mul h28 (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hsa two_ne_zero) hG) (by positivity) (by positivity)
    have h'' := mul_nonneg hK₂₀ ((by positivity : (0 : ℝ) ≤ 2 ^ n * ((ε⁻¹ * a) * G)).trans h')
    simp only [M]
    nlinarith only [h', h'', (by positivity : (0 : ℝ) ≤ 2 ^ n * ((ε⁻¹ * a) * G))]
  have hS (i k : Fin 4) : ‖dampingAmbientWord J (fun z : ℝ × E ↦ acousticPhysicalProfileHessian ε J Ω w
      (outerExactFoot height ρ z) (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)
        (acousticCapPhysicalDirections p (ρ z.2.2 : Space) k)) q e‖ ≤ M :=
    norm_word_hessian_le hρ hcap hε hε₁ hJ hh hw ha hK₂₀ hG
      (fun i j q hq ↦ h₁ hJ Ω i j t θ y q hq) (fun l l' m q hq ↦ h₂ hJ l l' m t θ y q hq) hg i k q hq
  have hTs := contDiff_outerExactTwoJet (J := J) (Ω := Ω) (ρ := ρ) hε.ne' hh hrate hρ hcap hw
  -- Every coordinate of a word is the word of the coordinate.
  let x := dampingAmbientWord J (outerExactTwoJet ε J Ω height p ρ w) q e
  have hread (T : OuterExactJetSpace →L[ℝ] ℝ) :
      T x = dampingAmbientWord J (fun z ↦ T (outerExactTwoJet ε J Ω height p ρ w z)) q e :=
    (congrFun (outerExactWord_clm T hTs q) e).symm
  let F₁ := ContinuousLinearMap.fst ℝ ℝ (AcousticOuterFirstJet × AcousticOuterSecondJet)
  let S₁ := ContinuousLinearMap.snd ℝ ℝ (AcousticOuterFirstJet × AcousticOuterSecondJet)
  let P₁ := (ContinuousLinearMap.fst ℝ AcousticOuterFirstJet AcousticOuterSecondJet).comp S₁
  let P₂ := (ContinuousLinearMap.snd ℝ AcousticOuterFirstJet AcousticOuterSecondJet).comp S₁
  let f₀ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp P₁
  let r₀ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp P₁
  let f₁ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp r₀
  let r₁ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp r₀
  let f₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp r₁
  let f₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp r₁
  have hDs (i : Fin 4) : ContDiff ℝ ∞ (fun z : ℝ × E ↦ acousticPhysicalProfileDifferential ε J
      Ω w (outerExactFoot height ρ z) (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)) := by
    have h : (fun z : ℝ × E ↦ acousticPhysicalProfileDifferential ε J Ω w
        (outerExactFoot height ρ z) (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)) =
          fun z ↦ ∑ j : MixedLetter, (outerExactJetScale ε i * outerExactJetCoeff Ω p i j (ρ z.2.2)) *
            dampingAmbientWord J w [j] (outerExactFoot height ρ z) :=
      funext fun z ↦ outerExactDifferential_eq _ _ (ρ z.2.2) (hcap _) i
    rw [h]
    exact ContDiff.sum fun j _ ↦ (contDiff_const.mul (contDiff_jetCoeff hρ hcap Ω i j)).mul
      ((contDiff_outerExactWord hw [j]).comp (contDiff_outerExactFoot hh hρ))
  have h2M : M ≤ 2 * M := by linarith only [hM]
  have b₀ : ‖F₁ x‖ ≤ 2 * M := by
    rw [hread]
    exact (hg [] q (Nat.zero_le _) hq).trans (by linarith only [hGM, hG])
  have b₁ : ‖f₀ x‖ ≤ 2 * M := by
    rw [hread]
    refine (norm_word_const_mul (c := 2) (hDs 0) e q).trans_le ?_
    rw [abs_two]
    exact mul_le_mul_of_nonneg_left (hD 0) zero_le_two
  have b₂ : ‖f₁ x‖ ≤ 2 * M := by
    rw [hread]
    exact (hD 1).trans h2M
  have b₃ : ‖f₂ x‖ ≤ 2 * M := by
    rw [hread]
    exact (hD 2).trans h2M
  have b₄ : ‖f₃ x‖ ≤ 2 * M := by
    rw [hread]
    exact (hD 3).trans h2M
  have b₅ (k : Fin 10) : ‖(P₂ x) k‖ ≤ 2 * M := by
    obtain ⟨i, j, c, hc, h⟩ := comparisonSecond_entry (p := p) k
    let T : OuterExactJetSpace →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) k).comp P₂
    have hT : (fun z ↦ T (outerExactTwoJet ε J Ω height p ρ w z)) = fun z : ℝ × E ↦
        c * acousticPhysicalProfileHessian ε J Ω w (outerExactFoot height ρ z)
          (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)
            (acousticCapPhysicalDirections p (ρ z.2.2 : Space) j) := funext fun z ↦ h _ _
    change ‖T x‖ ≤ _
    rw [hread, hT]
    by_cases hc₀ : c = 0
    · simp only [hc₀, zero_mul]
      refine (abs_word_const_le J 0 q e).trans ?_
      rw [abs_zero]
      linarith only [hM]
    have hTsm : ContDiff ℝ ∞ (fun z ↦ T (outerExactTwoJet ε J Ω height p ρ w z)) := T.contDiff.comp hTs
    have hHs : ContDiff ℝ ∞ (fun z : ℝ × E ↦ acousticPhysicalProfileHessian ε J Ω w
        (outerExactFoot height ρ z) (acousticCapPhysicalDirections p (ρ z.2.2 : Space) i)
          (acousticCapPhysicalDirections p (ρ z.2.2 : Space) j)) := by
      rw [hT] at hTsm
      have := (contDiff_const (c := c⁻¹)).mul hTsm
      simpa only [inv_mul_cancel_left₀ hc₀] using this
    rw [norm_word_const_mul hHs]
    exact mul_le_mul hc (hS i j) (norm_nonneg _) zero_le_two
  rw [hfin]
  change ‖x‖ ≤ 2 * M
  have h2 : 0 ≤ 2 * M := mul_nonneg zero_le_two hM
  refine norm_prod_le_iff.mpr ⟨b₀, norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨b₁,
    norm_prod_le_iff.mpr ⟨b₂, norm_prod_le_iff.mpr ⟨b₃, b₄⟩⟩⟩, (pi_norm_le_iff_of_nonneg h2).mpr b₅⟩⟩

end NLW
