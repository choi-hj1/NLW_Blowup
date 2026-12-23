module

public import NLW.Acoustic.OuterSlowGraphFlat
public import NLW.Acoustic.OuterExactSlowReference
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.OuterSlowFlatJet
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterSlowGraphConnection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nearly simple graphs are flat up to a power of `ε`

Section 6.3, for the proof of (6.9). If the words through order `M + 2` of the difference between
the graph and `κ = 1 + ε² c₀ - s` are at most `ε ^ (N + 7)` at a point, and `J ≥ ε ^ (-N - 7)`, then
the background of the graph agrees with the background of the simple graph up to `ε ^ N` in all
words through order `M`, the connection included.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter

/-- The words of the evolution parameter. -/
theorem OuterSlowWordLe.time {J a : ℝ} {M : ℕ} {e : ℝ × E} (ha : 1 ≤ a) (he : |e.1| ≤ a) :
    OuterSlowWordLe J M e a (fun z ↦ z.1) := by
  refine ⟨contDiff_fst, fun w _ ↦ ?_⟩
  have h (j : MixedLetter) (w : List MixedLetter) : ∃ c : ℝ, |c| ≤ 1 ∧
      dampingAmbientWord J (fun z : ℝ × E ↦ z.1) (w ++ [j]) = fun _ ↦ c := by
    induction w with
    | nil =>
      refine ⟨if j = none then 1 else 0, by split_ifs <;> simp, funext fun z ↦ ?_⟩
      change fderiv ℝ (fun z : ℝ × E ↦ z.1) z (dampingVelocity J j z) = _
      rw [fderiv_fst]
      rcases j with _ | l
      · rfl
      · rfl
    | cons i w ih =>
      obtain ⟨c, -, hc⟩ := ih
      refine ⟨0, by simp, funext fun z ↦ ?_⟩
      simp only [List.cons_append, dampingAmbientWord, hc]
      simp
  rcases List.eq_nil_or_concat w with rfl | ⟨v, j, rfl⟩
  · exact he
  · obtain ⟨c, hc, hw⟩ := h j v
    rw [List.concat_eq_append, hw]
    exact hc.trans ha

/-- The background of the zero reference has no comparison jet. -/
private theorem capBackground_zero (ε J : ℝ) (Ω : Angles) (height : Phys → ℝ) (pole : UnitSphere)
    (ρ : Space → UnitSphere) (z : ℝ × E) :
    (outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ z).2 = ((0, 0), 1) := by
  have h₁ : acousticPhysicalProfileDifferential ε J Ω (fun _ ↦ 0)
      (height (z.1, z.2.1, (ρ z.2.2 : Space)), (z.2.1, (ρ z.2.2 : Space))) = 0 := by
    simp [acousticPhysicalProfileDifferential]
  have h₂ : acousticPhysicalProfileHessian ε J Ω (fun _ ↦ 0)
      (height (z.1, z.2.1, (ρ z.2.2 : Space)), (z.2.1, (ρ z.2.2 : Space))) = 0 := by
    have h : fderiv ℝ (fun _ : Phys ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      funext x
      simp
    have h' : fderiv ℝ (fderiv ℝ (fun _ : Phys ↦ (0 : ℝ))) = fun _ ↦ 0 := by
      rw [h]
      funext x
      simp
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simp [acousticPhysicalProfileHessian, h]
  change ((acousticCapComparisonFirst pole (ρ z.2.2 : Space) (acousticPhysicalProfileDifferential ε J Ω
    (fun _ ↦ 0) (height (z.1, z.2.1, (ρ z.2.2 : Space)), (z.2.1, (ρ z.2.2 : Space)))),
      acousticCapComparisonSecond pole (ρ z.2.2 : Space) (acousticPhysicalProfileHessian ε J Ω
        (fun _ ↦ 0) (height (z.1, z.2.1, (ρ z.2.2 : Space)), (z.2.1, (ρ z.2.2 : Space))))), (1 : ℝ)) = _
  rw [h₁, h₂]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · simp [acousticCapComparisonFirst]
  · funext k
    fin_cases k <;> simp [acousticCapComparisonSecond, acousticComparisonSecondEntries]

/-- The words of the background with the geometry of the simple graph and the zero reference. -/
private theorem flat_word_le {ε J c₀ K a : ℝ} {Ω : Angles} {M : ℕ} {height : Phys → ℝ} {pole : UnitSphere}
    {ρ : Space → UnitSphere} {e : ℝ × E} (ht : |e.1| ≤ 2) (hc : |ε ^ 2 * c₀| ≤ 1) (hK : 1 ≤ K)
    (ha : a ≤ 1)
    (hδ : OuterSlowWordLe J M e a (fun z ↦ outerSlowDefect ε c₀ height (outerSlowRetract ρ z)))
    (h₁ : ∀ j k, OuterSlowWordLe J M e K (fun z ↦ outerSlowTangent k (ρ z.2.2 : Space)
      (acousticCapPhysicalDirections pole (ρ z.2.2 : Space) j)))
    (h₂ : OuterSlowWordLe J M e K (fun z ↦ (ρ z.2.2 : Space))) :
    OuterSlowWordLe J M e (5 * K) (fun z ↦ outerSlowFlatten
      (outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ z)) := by
  have hA : 0 ≤ 5 * K := by linarith only [hK]
  have hKA : K ≤ 5 * K := by linarith only [hK]
  have h1A : (1 : ℝ) ≤ 5 * K := by linarith only [hK]
  have hheight : OuterSlowWordLe J M e (5 * K) (fun z ↦ height (outerSlowRetract ρ z)) := by
    have hconst : OuterSlowWordLe J M e 2 (fun _ ↦ 1 + ε ^ 2 * c₀) := OuterSlowWordLe.const _ (by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      linarith only [hc])
    refine (((hconst.sub (OuterSlowWordLe.time one_le_two ht)).sub hδ).mono ?_).congr fun z ↦ ?_
    · linarith only [ha, hK]
    · change height (outerSlowRetract ρ z) = 1 + ε ^ 2 * c₀ - z.1 -
        (1 + ε ^ 2 * c₀ - z.1 - height (outerSlowRetract ρ z))
      ring
  have hzero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] :
      OuterSlowWordLe J M e (5 * K) (fun _ ↦ (0 : W)) := OuterSlowWordLe.zero hA
  have hentry (i : Fin 2) (j : Fin 3) : OuterSlowWordLe J M e (5 * K)
      (fun z ↦ acousticCapRotationCoordinates pole (ρ z.2.2 : Space) i j) :=
    ((h₁ i.succ.succ j.succ).mono hKA).congr fun z ↦ rfl
  have hcoord : OuterSlowWordLe (W := Fin 2 → Fin 3 → ℝ) J M e (5 * K)
      (fun z i j ↦ acousticCapRotationCoordinates pole (ρ z.2.2 : Space) i j) :=
    OuterSlowWordLe.pi (fun i ↦ OuterSlowWordLe.pi (fun j ↦ hentry i j) hA) hA
  refine ((((((OuterSlowWordLe.const (1 : ℝ) (norm_one.le.trans h1A)).prodMk hheight).prodMk
    ((hzero (W := Fin 4 → ℝ)).prodMk hcoord)).prodMk
      ((hzero (W := (Fin 4 → ℝ) × ℝ)).prodMk
        ((hzero (W := Fin 4 → Fin 4 → Fin 5 → ℝ)).prodMk (h₂.mono hKA)))).prodMk
          ((hzero (W := AcousticOuterFirstJet × AcousticOuterSecondJet)).prodMk
            (OuterSlowWordLe.const (1 : ℝ) (norm_one.le.trans h1A))))).congr fun z ↦ ?_
  have h := capBackground_zero ε J Ω height pole ρ z
  set B := outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ z with hB
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
  · exact zero_add _
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _
  · exact (add_zero _).trans h

/-- (6.9) on the slow disks, the geometry. For a cap with its retraction, the frequencies `Ω` and
the order `M`, for all `N`, `q ≥ 1` and all bounds `c` of `|c₀|`, for all small `ε`: if `J ≥ ε ^ (-N
- 7)`, `|t| ≤ 2` and the words through order `M + 2` of `1 + ε² c₀ - s - height` are at most `ε ^ (N
+ 7)` at the retracted point `(t, θ, ρ y)`, then the graph `κ = height` is flat up to `ε ^ N` there
in the sense of `OuterExactFlatGraph`. The height is smooth and its derivative along `s` does not
vanish. -/
theorem eventually_outerExactFlatGraph {pole : UnitSphere} {ρ : Space → UnitSphere} {r : ℝ}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M N q : ℕ) (hq : 1 ≤ q)
    (c : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J c₀ : ℝ} {height : Phys → ℝ}, |c₀| ≤ c → (ε ^ (N + 7))⁻¹ ≤ J →
      ContDiff ℝ ∞ height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
      ∀ (t : ℝ) (θ : Angles) (y : UnitSphere), |t| ≤ 2 →
      (∀ w : List MixedLetter, w.length ≤ M + 2 →
        |dampingAmbientWord J (outerSlowDefect ε c₀ height) w (t, (θ, (ρ (y : Space) : Space)))| ≤
          ε ^ (N + 7)) →
      OuterExactFlatGraph ε J c₀ Ω height M N q pole ρ t θ y := by
  obtain ⟨K₁, hK₁, hwords⟩ := exists_outerSlow_graphWords hρ hcap Ω M
  obtain ⟨K₂, hK₂, hcoeff⟩ := exists_outerSlow_graph_coeff hρ hcap M
  obtain ⟨K₃, hK₃, hdef⟩ := exists_outerSlowWordLe_defect hρ M
  let C := 325 * (2 ^ M) ^ 7 * K₁ ^ 5 * (2 * K₁)
  have hK₁₀ : 0 ≤ K₁ := zero_le_one.trans hK₁
  have hC : 0 ≤ C := by positivity
  have hsmall (A : ℝ) (hA : 0 ≤ A) : ∀ᶠ ε : ℝ in 𝓝[>] 0, A * ε ≤ 1 := by
    have h : Tendsto (fun ε : ℝ ↦ A * ε) (𝓝[>] 0) (𝓝 (A * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (h.eventually_lt_const (by rw [mul_zero]; exact zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [hsmall C hC, hsmall (2 * K₁) (by positivity), hsmall K₃ (by linarith only [hK₃]),
    hsmall (5 * K₂ + 6) (by linarith only [hK₂]), hsmall |c| (abs_nonneg c),
    Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε e₁ e₂ e₃ e₄ e₅ hε
  intro J c₀ height hc₀ hJ hh hrate t θ y ht hw
  have hε₀ := hε.1
  have hε₁ := hε.2.le
  have hp (k : ℕ) : 0 < ε ^ k := pow_pos hε₀ k
  have hp₁ (k : ℕ) : ε ^ k ≤ 1 := pow_le_one₀ hε₀.le hε₁
  have hJ₁ : 1 ≤ J := ((one_le_inv₀ (hp _)).mpr (hp₁ _)).trans hJ
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ₁
  have hJi : J⁻¹ ≤ ε ^ (N + 7) := inv_le_of_inv_le₀ (hp _) hJ
  have hεc : |ε ^ 2 * c₀| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hp 2)]
    calc ε ^ 2 * |c₀| ≤ ε * |c| := mul_le_mul (pow_le_of_le_one hε₀.le hε₁ two_ne_zero)
          (hc₀.trans (le_abs_self c)) (abs_nonneg _) hε₀.le
      _ ≤ 1 := by rw [mul_comm]; exact e₅
  let e : ℝ × E := (t, (θ, (y : Space)))
  -- The small quantity.
  have hη : ε ^ (N + 7) + J⁻¹ * ε⁻¹ ≤ 2 * ε ^ (N + 6) := by
    have h₁ : ε ^ (N + 7) = ε ^ (N + 6) * ε := pow_succ _ _
    have h₂ : J⁻¹ * ε⁻¹ ≤ ε ^ (N + 6) := by
      refine (mul_le_mul_of_nonneg_right hJi (inv_nonneg.mpr hε₀.le)).trans_eq ?_
      rw [h₁, mul_assoc, mul_inv_cancel₀ hε₀.ne', mul_one]
    have h₃ : ε ^ (N + 7) ≤ ε ^ (N + 6) := by
      rw [h₁]
      exact mul_le_of_le_one_right (hp _).le hε₁
    linarith only [h₂, h₃]
  have hη₁ : K₁ * (ε ^ (N + 7) + J⁻¹ * ε⁻¹) ≤ 2 * K₁ * ε ^ (N + 6) :=
    (mul_le_mul_of_nonneg_left hη hK₁₀).trans_eq (by ring)
  have hone : K₁ * (ε ^ (N + 7) + J⁻¹ * ε⁻¹) ≤ 1 := by
    refine hη₁.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans e₂)
    calc ε ^ (N + 6) = ε ^ (N + 5) * ε := pow_succ _ _
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hp₁ _) hε₀.le
      _ = ε := one_mul _
  have hG := hwords hε₀ hε₁ hJ₁ hone hh hrate t θ y hw
  have hsub := (hG.flat_sub hh hrate (fun _ ↦ 0)).mono (b := ε ^ N) (by
    refine (mul_le_mul_of_nonneg_left hη₁ (by positivity)).trans ?_
    have h₁ : 325 * (2 ^ M) ^ 7 * (K₁ * ε⁻¹) ^ 5 * (2 * K₁ * ε ^ (N + 6)) = C * ε * ε ^ N := by
      simp only [C]
      rw [mul_pow, inv_pow, pow_add ε N 6]
      field_simp
    rw [h₁]
    exact mul_le_of_le_one_left (hp N).le e₁)
  have hδ := hdef hJ₁ (contDiff_outerSlowDefect ε c₀ hh) t θ y hw [] (by simp)
  have hδN : K₃ * ε ^ (N + 7) ≤ ε ^ N := by
    calc K₃ * ε ^ (N + 7) = K₃ * ε * ε ^ (N + 6) := by ring
      _ ≤ 1 * ε ^ (N + 6) := mul_le_mul_of_nonneg_right e₃ (hp _).le
      _ ≤ ε ^ N := by rw [one_mul]; exact pow_le_pow_of_le_one hε₀.le hε₁ (by omega)
  have hflat := flat_word_le (Ω := Ω) (pole := pole) (e := e) ht hεc hK₂
    (hδN.trans (hp₁ N)) hδ (hcoeff hJ₁ t θ y).1 (hcoeff hJ₁ t θ y).2.2
  -- The words of the difference.
  have hB : ContDiff ℝ ∞ (outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ) :=
    contDiff_outerExactCapBackground hε₀.ne' hh contDiff_const hrate hρ hcap
  have hdiff (w : List MixedLetter) (hwM : w.length ≤ M) :
      ‖outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e w - outerSlowFlatWord
        (outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e) w‖ ≤ ε ^ N := by
    have h₁ := congrFun (outerExactWord_add (J := J) hsub.smooth
      (contDiff_outerSlowFlatten.comp hB) w) e
    have h₂ : (fun z ↦ outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ z -
        outerSlowFlatten (outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ z) +
          (outerSlowFlatten ∘ outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ) z) =
        outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ :=
      funext fun z ↦ sub_add_cancel _ _
    rw [h₂] at h₁
    have h₃ := outerSlowWord_flatten hB J w e
    have h₄ : outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e w - outerSlowFlatWord
        (outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e) w = dampingAmbientWord J (fun z ↦
          outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ z -
            outerSlowFlatten (outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ z)) w e := by
      change dampingAmbientWord J _ w e - outerSlowFlatWord (fun p ↦ dampingAmbientWord J _ p e) w = _
      rw [← h₃, h₁]
      exact add_sub_cancel_right _ _
    rw [h₄]
    exact hsub.word_le w hwM
  have hfin : 5 * K₂ + 6 ≤ (ε ^ q)⁻¹ := by
    have h₁ : 5 * K₂ + 6 ≤ ε⁻¹ := by rwa [le_inv_comm₀ (by positivity) hε₀, ← one_div, le_div_iff₀' (by positivity)]
    exact h₁.trans (inv_anti₀ (hp q) (pow_le_of_le_one hε₀.le hε₁ (by omega)))
  refine ⟨fun w hwM ↦ ?_, hdiff, fun v _ hv ↦ ?_, fun w hwM ↦ ?_⟩
  · have h₁ := hflat.word_le w hwM
    rw [outerSlowWord_flatten hB J w e] at h₁
    have h₂ := norm_add_le (outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e w -
      outerSlowFlatWord (outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e) w)
        (outerSlowFlatWord (outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e) w)
    rw [sub_add_cancel] at h₂
    refine h₂.trans (le_trans (add_le_add ((hdiff w hwM).trans (hp₁ N)) h₁) ?_)
    linarith only [hfin]
  · let e' : ℝ × E := (t, (θ, (ρ (y : Space) : Space)))
    have h₁ : OuterSlowWordLe J M e' (ε ^ (N + 7)) (outerSlowDefect ε c₀ height) :=
      ⟨contDiff_outerSlowDefect ε c₀ hh, fun w hw' ↦ hw w (by omega)⟩
    have h₂ : OuterSlowWordLe J M e' 2 (fun _ ↦ 1 + ε ^ 2 * c₀) := OuterSlowWordLe.const _ (by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      linarith only [hεc])
    have h₃ := ((h₂.sub (OuterSlowWordLe.time (e := e') one_le_two ht)).sub h₁).congr (v := height)
      fun z ↦ by
        change height z = 1 + ε ^ 2 * c₀ - z.1 - (1 + ε ^ 2 * c₀ - z.1 - height z)
        ring
    refine (h₃.word_le v hv).trans (le_trans ?_ hfin)
    linarith only [hp₁ (N + 7), hK₂]
  · exact ((hδ.mono hδN).word_le w hwM)

end NLW
