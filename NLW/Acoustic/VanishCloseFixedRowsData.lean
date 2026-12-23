module

public import NLW.Acoustic.VanishCloseFixedRowsRelations
public import NLW.Acoustic.VanishCloseFixedRowsWeight

import NLW.Acoustic.VanishCloseSlotCovProduct
import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The amplitudes of the localized weight

Lemma 8.8. For a smooth metric `b` and a symbol `φ` supported in a compact part of the carrier
slots, the amplitudes of `φ s ^ a`, of its products with the frequency and its reciprocal, and of
its products with the entries of `b - 1` satisfy the relations required on a time slice, with
constants which are uniform for phases on the torus and scales in `(0, 1]`.

* `FixedRowsFrame`: the comparison metric of the slots.
* `FixedRowsSmoothMetric`: the smooth metric.
* `exists_fixedRowsWeight`: the amplitudes satisfy `FixedRowsWeight`.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- The comparison metric of the carrier slots: smooth, and elliptic with constants `κ` and `β` on the
torus of phases. -/
structure FixedRowsFrame (outer κ β : ℝ) (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) :
    Prop where
  outer_pos : 0 < outer
  pos : 0 < κ
  le_one : κ ≤ 1
  one_le : 1 ≤ β
  smooth : ContDiff ℝ ∞ B
  lower : ∀ p ∈ weylPhaseTorus, ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ
  upper : ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) (outer + 1), ∀ v,
    ⟪v, B (p, y) v⟫_ℝ ≤ β * ‖v‖ ^ 2

/-- The Fourier transform of an entry of the metric perturbation. -/
@[expose] def fixedRowsPotential (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (p : WeylPhaseAmbient) (i j : Fin 3) (z : Space) : ℂ :=
  𝓕 (fun y ↦ (fixedRowsEntry (b (p, y)) i j : ℂ)) z

/-- A smooth metric, elliptic with constant `κ / 2` on the torus of phases, equal to the identity off a
compact set, whose entries have Fourier transforms with a uniform decay. -/
structure FixedRowsSmoothMetric (κ C : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) :
    Prop where
  smooth : ContDiff ℝ ∞ b
  lower : ∀ p ∈ weylPhaseTorus, ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ
  compact : ∀ p i j, HasCompactSupport fun y ↦ (fixedRowsEntry (b (p, y)) i j : ℂ)
  amp : ∀ p ∈ weylPhaseTorus, ∀ i j, FixedRowsAmp C fun z _ ↦ fixedRowsPotential b p i j z

section Families

variable (κ : ℝ) (B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (φ : WeylTestAmbient → ℝ)

/-- The symbol `φ s ^ a`. -/
@[expose] def fixedRowsSymE (a : ℕ) (x : WeylTestAmbient) : ℝ := φ x * fixedRowsRatio κ b x ^ a

/-- The symbol `φ s ^ a k` for the frequency `k = s (2 π m) / ⟨B d, d⟩ ^ (1 / 2)`. -/
@[expose] def fixedRowsSymK (a : ℕ) (x : WeylTestAmbient) : ℝ :=
  φ x * (fixedRowsRatio κ b x ^ (a + 1) * fixedRowsBase κ B x)

/-- The symbol `φ s ^ (a + 1) / k`. -/
@[expose] def fixedRowsSymI (a : ℕ) (x : WeylTestAmbient) : ℝ :=
  φ x * (fixedRowsRatio κ b x ^ a * (fixedRowsBase κ B x)⁻¹)

/-- The symbol `φ s ^ a (b - 1)_ij`. -/
@[expose] def fixedRowsSymM (a : ℕ) (i j : Fin 3) (x : WeylTestAmbient) : ℝ :=
  φ x * (fixedRowsRatio κ b x ^ a * fixedRowsEntry (b (x.1, x.2.1)) i j)

end Families

theorem contDiff_fixedRowsEntry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Space →L[ℝ] Space} {n : ℕ∞ω} (hA : ContDiff ℝ n A) (i j : Fin 3) :
    ContDiff ℝ n fun x ↦ fixedRowsEntry (A x) i j :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hA.clm_apply contDiff_const)).sub contDiff_const

theorem FixedRowsSym.mono {q : Space → Space → ℂ} {C D H c₁ c₂ : ℝ} (hq : FixedRowsSym C H c₁ c₂ q)
    (hH : 0 ≤ H) (h : C ≤ D) : FixedRowsSym D H c₁ c₂ q :=
  ⟨hq.toFixedRowsAmp.mono h, fun z ξ η ↦ (hq.lipschitz z ξ η).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hH) (norm_nonneg _))
      (fixedRows_inv_nonneg z 8)), hq.support⟩

variable {outer κ β a₀ a b₁ : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ}

/-- Localized amplitudes for a finite family of factors, with one constant. -/
private theorem exists_fixedRowsSym_family (hB : FixedRowsFrame outer κ β B) (ha₀ : 0 < a₀)
    (ha : a₀ ≤ a) (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁)
    {ι : Type*} [Fintype ι] {G : ι → ℝ × WeylTestAmbient → ℝ}
    (hG : ∀ i, ∀ w : ℝ × WeylTestAmbient, w.2 ∈ fixedRowsSlots a b₁ → ContDiffAt ℝ ∞ (G i) w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
      FixedRowsSym C H (a₀ / Real.sqrt β) (b₁ / (1 - b₁) / Real.sqrt κ)
        (fixedRowsAmplitude hB.outer_pos B (fun x ↦ φ x * G i (H, x)) p H) := by
  choose C hC h using fun i ↦ exists_fixedRowsSym hB.outer_pos hB.pos hB.le_one hB.smooth hB.lower
    hB.one_le hB.upper ha₀ ha hb₁ (fixedRows_contDiff_mul hφ hφs (hG i))
    (fun w hw ↦ hφs _ (left_ne_zero_of_mul hw))
  exact ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i, fun i H hH p hp ↦ (h i H hH p hp).mono hH.1.le
    (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ i))⟩

/-- The product of an amplitude with an entry of the metric is the amplitude of the product. -/
private theorem fixedRows_product {C Cp H c₁ c₂ : ℝ} (hB : FixedRowsFrame outer κ β B)
    (hb : FixedRowsSmoothMetric κ Cp b) {F : WeylTestAmbient → ℝ} (hF : ContDiff ℝ ∞ F) (hH : 0 ≤ H)
    (hc₂ : 0 ≤ c₂) {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus)
    (hs : FixedRowsSym C H c₁ c₂ (fixedRowsAmplitude hB.outer_pos B F p H)) (i j : Fin 3)
    {f : Space → ℂ} (hf : Measurable f) {D : ℝ} (hD : ∀ x, ‖f x‖ ≤ D) (x : Space) :
    weylPairIntegral volume volume (fun w ξ ↦ fixedRowsFreq H i
        (fixedRowsAmplitude hB.outer_pos B F p H) w.1 ξ * fixedRowsPotential b p i j w.2) f x =
      weylFourierOp volume (fixedRowsFreq H i (fixedRowsAmplitude hB.outer_pos B
        (fun x ↦ F x * fixedRowsEntry (b (x.1, x.2.1)) i j) p H)) f x := by
  let c (ξ : Space) : ℂ := ((H * (2 * Real.pi * ξ i) : ℝ) : ℂ)
  let a₁ (ξ y : Space) : ℂ := c ξ • fixedRowsTest hB.outer_pos B F p H ξ y
  let a₂ (_ : Space) (y : Space) : ℂ := (fixedRowsEntry (b (p, y)) i j : ℂ)
  have hT := slotCovTest_fixedRowsTest hB.outer_pos hB.pos hB.smooth (hB.lower p hp) hF hH
  have hfour (ξ : Space) (g : Space → ℂ) (z : Space) : 𝓕 (fun y ↦ c ξ • g y) z = c ξ * 𝓕 g z := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    exact mul_left_comm _ _ _
  have hJ : Integrable fun z : Space ↦ (J z ^ (8 : ℕ))⁻¹ := by
    refine integrable_fixedRows_weight.mono'
      (measurable_fixedRows_japaneseBracket.pow_const 8).inv.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (fixedRows_inv_nonneg z 8)]
    simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)
  have hfr := (hs.freq hH hc₂ i).toFixedRowsAmp
  have hpot := hb.amp p hp i j
  have hb₂ : ContDiff ℝ ∞ fun y ↦ (fixedRowsEntry (b (p, y)) i j : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fixedRowsEntry
      (hb.smooth.comp (contDiff_const.prodMk contDiff_id)) i j)
  have h := weylPairIntegral_fourier_eq_weylFourierOp_mul (a := a₁) (b := a₂) (u := f)
    (fun ξ ↦ (hT.contDiff ξ).const_smul (c ξ)) (fun ξ ↦ (hT.hasCompactSupport ξ).mono fun y hy h ↦ hy (by simp only [a₁, h, smul_zero]))
    (fun _ ↦ hb₂) (fun _ ↦ hb.compact p i j)
    (by
      have e : (uncurry fun z ξ ↦ 𝓕 (a₁ ξ) z) =
          uncurry (fixedRowsFreq H i (fixedRowsAmplitude hB.outer_pos B F p H)) :=
        funext fun w ↦ hfour w.2 _ w.1
      rw [e]
      exact hfr.measurable)
    hpot.measurable (hJ.const_mul _) (hJ.const_mul _)
    (fun z ξ ↦ by
      rw [show 𝓕 (a₁ ξ) z = _ from hfour ξ _ z]
      exact hfr.norm_le z ξ)
    hpot.norm_le hf hD x
  have e₁ : (fun (w : Space × Space) ξ ↦ 𝓕 (a₁ ξ) w.1 * 𝓕 (a₂ ξ) w.2) = fun w ξ ↦ fixedRowsFreq H i
      (fixedRowsAmplitude hB.outer_pos B F p H) w.1 ξ * fixedRowsPotential b p i j w.2 :=
    funext₂ fun w ξ ↦ congrArg (· * _) (hfour ξ _ w.1)
  have e₂ : (fun z ξ ↦ 𝓕 (fun y ↦ a₁ ξ y * a₂ ξ y) z) = fixedRowsFreq H i
      (fixedRowsAmplitude hB.outer_pos B (fun x ↦ F x * fixedRowsEntry (b (x.1, x.2.1)) i j) p H) := by
    funext z ξ
    rw [fixedRowsFreq]
    refine Eq.trans (congrArg (fun g : Space → ℂ ↦ 𝓕 g z) (funext fun y ↦ ?_)) (hfour ξ _ z)
    simp only [a₁, a₂, fixedRowsTest_apply, smul_eq_mul, c]
    rw [show fixedRowsEntry (b (p, y)) i j = fixedRowsEntry (b ((fixedRowsPoint B p H ξ y).1,
      (fixedRowsPoint B p H ξ y).2.1)) i j from rfl]
    push_cast
    ring
  rw [e₁, e₂] at h
  exact h

/-- Lemma 8.8: the amplitudes of the localized weight satisfy the exact relations of the rows, with
constants uniform in the phase and in the scale. The constant `C₀` of the weight itself is kept
separate. -/
theorem exists_fixedRowsWeight (hB : FixedRowsFrame outer κ β B) {Cp : ℝ}
    (hb : FixedRowsSmoothMetric κ Cp b) (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hab : a ≤ b₁) (hb₁ : b₁ < 1)
    (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁) :
    ∃ C C₁ : ℝ, 0 ≤ C ∧ 0 ≤ C₁ ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, ∀ {C₀ : ℝ},
      (∀ n ≤ 1, FixedRowsAmp C₀ (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymE κ b φ n) p H)) →
      FixedRowsWeight C C₀ C₁ H (a₀ / Real.sqrt β) (b₁ / (1 - b₁) / Real.sqrt κ)
        (fun n ↦ fixedRowsAmplitude hB.outer_pos B (fixedRowsSymE κ b φ n) p H)
        (fun n ↦ fixedRowsAmplitude hB.outer_pos B (fixedRowsSymK κ B b φ n) p H)
        (fun n ↦ fixedRowsAmplitude hB.outer_pos B (fixedRowsSymK κ B b φ (n + 1)) p H)
        (fun n ↦ fixedRowsAmplitude hB.outer_pos B (fixedRowsSymI κ B b φ n) p H)
        (fixedRowsPotential b p)
        (fun n i j ↦ fixedRowsAmplitude hB.outer_pos B (fixedRowsSymM κ b φ n i j) p H) := by
  have hκ := hB.pos
  have ha' := ha₀.trans_le ha
  have hβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr (zero_lt_one.trans_le hB.one_le)
  let c := a₀ / Real.sqrt β
  have hc : 0 < c := div_pos ha₀ hβ
  have hc₂ : 0 ≤ b₁ / (1 - b₁) / Real.sqrt κ :=
    div_nonneg (div_nonneg (ha'.le.trans hab) (by linarith)) (Real.sqrt_nonneg _)
  have hr : ContDiff ℝ ∞ fun w : ℝ × WeylTestAmbient ↦ fixedRowsRatio κ b w.2 :=
    (contDiff_fixedRowsRatio hκ hb.smooth).comp contDiff_snd
  have hbs {w : ℝ × WeylTestAmbient} (hw : w.2 ∈ fixedRowsSlots a b₁) :
      ContDiffAt ℝ ∞ (fun w : ℝ × WeylTestAmbient ↦ fixedRowsBase κ B w.2) w :=
    (contDiffAt_fixedRowsBase hκ hb₁ hB.smooth hw).comp w contDiffAt_snd
  have hbs₀ {w : ℝ × WeylTestAmbient} (hw : w.2 ∈ fixedRowsSlots a b₁) :
      fixedRowsBase κ B w.2 ≠ 0 := (fixedRowsBase_pos hκ ha' hb₁ B hw).ne'
  have hgap {w : ℝ × WeylTestAmbient} (hw : w.2 ∈ fixedRowsSlots a b₁) :
      ContDiffAt ℝ ∞ (fixedRowsGap κ c B) w := contDiffAt_fixedRowsGap hκ hc ha' hb₁ hB.smooth hw
  have hlen {w : ℝ × WeylTestAmbient} (hw : w.2 ∈ fixedRowsSlots a b₁) :
      ContDiffAt ℝ ∞ (fun w ↦ (fixedRowsLength κ c B w)⁻¹) w :=
    (contDiffAt_fixedRowsLength hκ hc hb₁ hB.smooth hw).inv (fixedRowsLength_pos hc κ B w).ne'
  -- the families of amplitudes
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fixedRowsSym_family hB ha₀ ha hb₁ hφ hφs (ι := Fin 3)
    (G := fun n w ↦ fixedRowsRatio κ b w.2 ^ (n : ℕ)) fun n w _ ↦ (hr.pow _).contDiffAt
  obtain ⟨C₂, hC₂, h₂⟩ := exists_fixedRowsSym_family hB ha₀ ha hb₁ hφ hφs (ι := Fin 3)
    (G := fun n w ↦ fixedRowsRatio κ b w.2 ^ ((n : ℕ) + 1) * fixedRowsBase κ B w.2)
    fun n w hw ↦ (hr.pow _).contDiffAt.mul (hbs hw)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_fixedRowsSym_family hB ha₀ ha hb₁ hφ hφs (ι := Fin 2)
    (G := fun n w ↦ fixedRowsRatio κ b w.2 ^ (n : ℕ) * (fixedRowsBase κ B w.2)⁻¹)
    fun n w hw ↦ (hr.pow _).contDiffAt.mul ((hbs hw).inv (hbs₀ hw))
  obtain ⟨C₄, hC₄, h₄⟩ := exists_fixedRowsSym_family hB ha₀ ha hb₁ hφ hφs (ι := Fin 2 × Fin 3 × Fin 3)
    (G := fun n w ↦ fixedRowsRatio κ b w.2 ^ (n.1 : ℕ) *
      fixedRowsEntry (b (w.2.1, w.2.2.1)) n.2.1 n.2.2)
    fun n w _ ↦ ((hr.pow _).mul (contDiff_fixedRowsEntry (hb.smooth.comp
      (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)) _ _)).contDiffAt
  obtain ⟨D₁, hD₁, g₁⟩ := exists_fixedRowsSym_family hB ha₀ ha hb₁ hφ hφs (ι := Fin 2)
    (G := fun n w ↦ fixedRowsRatio κ b w.2 ^ ((n : ℕ) + 1) * fixedRowsGap κ c B w)
    fun n w hw ↦ (hr.pow _).contDiffAt.mul (hgap hw)
  obtain ⟨D₂, hD₂, g₂⟩ := exists_fixedRowsSym_family hB ha₀ ha hb₁ hφ hφs (ι := Fin 2)
    (G := fun n w ↦ -(fixedRowsRatio κ b w.2 ^ (n : ℕ) * (fixedRowsGap κ c B w *
      ((fixedRowsLength κ c B w)⁻¹ * (fixedRowsBase κ B w.2)⁻¹))))
    fun n w hw ↦ ((hr.pow _).contDiffAt.mul ((hgap hw).mul ((hlen hw).mul
      ((hbs hw).inv (hbs₀ hw))))).neg
  obtain ⟨D₃, hD₃, g₃⟩ := exists_fixedRowsSym_family hB ha₀ ha hb₁ hφ hφs (ι := Fin 2)
    (G := fun n w ↦ fixedRowsRatio κ b w.2 ^ ((n : ℕ) + 2) *
      (fixedRowsGap κ c B w - (fixedRowsLength κ c B w)⁻¹))
    fun n w hw ↦ (hr.pow _).contDiffAt.mul ((hgap hw).sub (hlen hw))
  let C := C₁ + C₂ + C₃ + C₄ + |Cp|
  have hCp := abs_nonneg Cp
  refine ⟨C, D₁ + D₂ + D₃, by positivity, by positivity, ?_⟩
  intro H hH p hp C₀ hC₀
  have hH₀ := hH.1.le
  -- smoothness of the symbols
  have sm {G : WeylTestAmbient → ℝ} (hG : ∀ w : ℝ × WeylTestAmbient, w.2 ∈ fixedRowsSlots a b₁ →
      ContDiffAt ℝ ∞ (fun w : ℝ × WeylTestAmbient ↦ G w.2) w) : ContDiff ℝ ∞ fun x ↦ φ x * G x :=
    (fixedRows_contDiff_mul hφ hφs hG).comp ((contDiff_const (c := H)).prodMk contDiff_id)
  have smE (n : ℕ) : ContDiff ℝ ∞ (fixedRowsSymE κ b φ n) := sm fun w _ ↦ (hr.pow n).contDiffAt
  have smK (n : ℕ) : ContDiff ℝ ∞ (fixedRowsSymK κ B b φ n) :=
    sm fun w hw ↦ (hr.pow (n + 1)).contDiffAt.mul (hbs hw)
  have smI (n : ℕ) : ContDiff ℝ ∞ (fixedRowsSymI κ B b φ n) :=
    sm fun w hw ↦ (hr.pow n).contDiffAt.mul ((hbs hw).inv (hbs₀ hw))
  have smM (n : ℕ) (i j : Fin 3) : ContDiff ℝ ∞ (fixedRowsSymM κ b φ n i j) :=
    sm fun w _ ↦ ((hr.pow n).mul (contDiff_fixedRowsEntry (hb.smooth.comp
      (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)) i j)).contDiffAt
  -- the localized amplitudes
  have sE (n : ℕ) (hn : n ≤ 2) : FixedRowsSym C H (a₀ / Real.sqrt β) (b₁ / (1 - b₁) / Real.sqrt κ)
      (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymE κ b φ n) p H) :=
    (h₁ ⟨n, by omega⟩ H hH p hp).mono hH₀ (by simp only [C]; linarith)
  have sK (n : ℕ) (hn : n ≤ 2) : FixedRowsSym C H (a₀ / Real.sqrt β) (b₁ / (1 - b₁) / Real.sqrt κ)
      (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymK κ B b φ n) p H) :=
    (h₂ ⟨n, by omega⟩ H hH p hp).mono hH₀ (by simp only [C]; linarith)
  have sI (n : ℕ) (hn : n ≤ 1) : FixedRowsSym C H (a₀ / Real.sqrt β) (b₁ / (1 - b₁) / Real.sqrt κ)
      (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymI κ B b φ n) p H) :=
    (h₃ ⟨n, by omega⟩ H hH p hp).mono hH₀ (by simp only [C]; linarith)
  have sM (n : ℕ) (hn : n ≤ 1) (i j : Fin 3) : FixedRowsSym C H (a₀ / Real.sqrt β)
      (b₁ / (1 - b₁) / Real.sqrt κ)
      (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymM κ b φ n i j) p H) :=
    (h₄ (⟨n, by omega⟩, i, j) H hH p hp).mono hH₀ (by simp only [C]; linarith)
  -- the point of phase space on the support
  have hpt {ξ y : Space} (hy : y ∈ closedBall (0 : Space) (outer + 1))
      (hx : φ (fixedRowsPoint B p H ξ y) ≠ 0) : c ≤ H * J ξ :=
    (fixedRowsPoint_frequency hκ hB.le_one hB.one_le (hB.lower p hp y) (hB.upper p hp y hy) hH₀ ha ha'
      hb₁ (hφs _ hx)).1
  have hξ₀ {ξ : Space} (hξ : fixedRowsLow ξ ≠ 0) : ξ ≠ 0 := by
    rintro rfl
    exact hξ (fixedRowsLow_eq_zero (by rw [norm_zero]; exact zero_lt_one))
  have hsmall {D : ℝ} (hD : 0 ≤ D) (hle : D ≤ D₁ + D₂ + D₃) {q : Space → Space → ℂ}
      (hq : FixedRowsAmp D q) (z ξ : Space) :
      ‖((H ^ 2 : ℝ) : ℂ) * q z ξ‖ ≤ (D₁ + D₂ + D₃) * H * (J z ^ (8 : ℕ))⁻¹ := by
    have hw := fixedRows_inv_nonneg z 8
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ H * 1 * ((D₁ + D₂ + D₃) * (J z ^ (8 : ℕ))⁻¹) := by
        refine mul_le_mul ?_ ((hq.norm_le z ξ).trans (mul_le_mul_of_nonneg_right hle hw))
          (norm_nonneg _) (by positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_left hH.2 hH₀
      _ = _ := by ring
  refine ⟨fun n hn ↦ ⟨sE n (by omega), (sK (n + 1) (by omega)).toFixedRowsAmp, fun i j ↦
    (hb.amp p hp i j).mono (by simp only [C]; linarith [le_abs_self Cp]), sM n hn, ?_, fun z ξ ↦ ?_⟩,
    sE, fun n _ z ξ ↦ conj_fixedRowsAmplitude _ _ _ _ z ξ, hC₀,
    fun n hn ↦ (sK n (by omega)).toFixedRowsAmp, fun n hn ↦ (sI n hn).toFixedRowsAmp,
    fun n hn z ξ ↦ ?_, fun n hn z ξ ↦ ?_⟩
  · rintro i j f hf ⟨D, hD⟩ x
    have h := fixedRows_product hB hb (smE n) hH₀ hc₂ hp (sE n (by omega)) i j hf hD x
    simp only [fixedRowsSymE, mul_assoc] at h
    exact h
  · -- the quadratic form
    let F : Fin 2 ⊕ (Fin 3 × Fin 3) → WeylTestAmbient → ℝ := Sum.elim
      (fun k ↦ if k = 0 then fixedRowsSymE κ b φ n else fixedRowsSymK κ B b φ (n + 1))
      fun k ↦ fixedRowsSymM κ b φ n k.1 k.2
    let d : Fin 2 ⊕ (Fin 3 × Fin 3) → ℝ := Sum.elim (fun k ↦ if k = 0 then H * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 / Λ ξ else -1)
      fun k ↦ H * (2 * Real.pi) ^ 2 * (ξ k.1 * ξ k.2) / Λ ξ
    have hF (k : Fin 2 ⊕ (Fin 3 × Fin 3)) : ContDiff ℝ ∞ (F k) := by
      rcases k with k | k
      · by_cases hk : k = 0
        · simpa only [F, Sum.elim_inl, hk, ite_true] using smE n
        · simpa only [F, Sum.elim_inl, hk, ite_false] using smK (n + 1)
      · exact smM n k.1 k.2
    have hlin := fixedRowsAmplitude_linear hB.outer_pos hκ hB.smooth (hB.lower p hp) hF (F₀ := fun x ↦
      φ x * (fixedRowsRatio κ b x ^ (n + 2) * (fixedRowsGap κ c B (H, x) -
        (fixedRowsLength κ c B (H, x))⁻¹))) hH₀ (ξ := ξ) (c := d) (c₀ := H ^ 2) (fun hξ y hy ↦ ?_) z
    · have e : (∑ i, (fixedRowsDir i (fixedRowsFreq H i
          (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymE κ b φ n) p H)) z ξ +
          ∑ j, fixedRowsDir j (fixedRowsFreq H i
            (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymM κ b φ n i j) p H)) z ξ)) -
          fixedRowsAmplitude hB.outer_pos B (fixedRowsSymK κ B b φ (n + 1)) p H z ξ =
          ∑ k, (d k : ℂ) * fixedRowsAmplitude hB.outer_pos B (F k) p H z ξ := by
        have hn : ‖ξ‖ ^ 2 = ∑ i, ξ i * ξ i := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ ↦ sq _
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, d, F, Sum.elim_inl,
          Sum.elim_inr, ite_true, one_ne_zero, ite_false, hn, Finset.mul_sum, Finset.sum_div,
          Finset.sum_mul, Complex.ofReal_sum, Finset.sum_add_distrib, fixedRowsDir, fixedRowsFreq]
        have t₁ (i j : Fin 3) (q : ℂ) : ((2 * Real.pi * ξ j / Λ ξ : ℝ) : ℂ) *
            (((H * (2 * Real.pi * ξ i) : ℝ) : ℂ) * q) =
            ((H * (2 * Real.pi) ^ 2 * (ξ i * ξ j) / Λ ξ : ℝ) : ℂ) * q := by
          rw [← mul_assoc, ← Complex.ofReal_mul]
          congr 2
          ring
        simp only [t₁]
        push_cast
        ring
      rw [e, hlin]
      exact hsmall hD₃ (by linarith) (g₃ ⟨n, by omega⟩ H hH p hp).toFixedRowsAmp z ξ
    · -- the relation at a point
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, d, F, Sum.elim_inl,
        Sum.elim_inr, ite_true, one_ne_zero, ite_false]
      by_cases hx : φ (fixedRowsPoint B p H ξ y) = 0
      · simp only [fixedRowsSymE, fixedRowsSymK, fixedRowsSymM, hx, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
      have hξ' := hξ₀ hξ
      have hcξ := hpt hy hx
      have hbase := fixedRowsBase_pos hκ ha' hb₁ B (hφs _ hx)
      have r₁ := fixedRowsPoint_quadratic (B := B) (b := b) (y := y) hκ hH.1 hξ' (hb.lower p hp y)
      have r₂ := fixedRowsPoint_gap hκ hc hH₀ hξ' (hB.lower p hp y) hcξ hbase
      have r₃ := fixedRowsPoint_length hκ hc hH₀ hξ' (hB.lower p hp y) hcξ
      have r₄ : H * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 / Λ ξ * fixedRowsSymE κ b φ n (fixedRowsPoint B p H ξ y) +
          ∑ i, ∑ j, H * (2 * Real.pi) ^ 2 * (ξ i * ξ j) / Λ ξ *
            fixedRowsSymM κ b φ n i j (fixedRowsPoint B p H ξ y) =
          φ (fixedRowsPoint B p H ξ y) * fixedRowsRatio κ b (fixedRowsPoint B p H ξ y) ^ n *
            (H * (2 * Real.pi) ^ 2 * ⟪b (p, y) ξ, ξ⟫_ℝ / Λ ξ) := by
        rw [fixedRows_inner_eq, mul_add, add_div, mul_add, Finset.mul_sum, Finset.sum_div,
          Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
        · rw [fixedRowsSymE]
          ring
        · rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [fixedRowsSymM, show fixedRowsEntry (b ((fixedRowsPoint B p H ξ y).1,
            (fixedRowsPoint B p H ξ y).2.1)) i j = fixedRowsEntry (b (p, y)) i j from rfl]
          ring
      rw [r₁] at r₄
      rw [r₃]
      rw [fixedRowsSymK]
      linear_combination r₄ + φ (fixedRowsPoint B p H ξ y) *
        fixedRowsRatio κ b (fixedRowsPoint B p H ξ y) ^ (n + 2) * r₂
  · -- the frequency
    have hlin := fixedRowsAmplitude_linear hB.outer_pos hκ hB.smooth (hB.lower p hp)
      (F := fun k : Fin 2 ↦ if k = 0 then fixedRowsSymE κ b φ (n + 1) else fixedRowsSymK κ B b φ n)
      (fun k ↦ by
        by_cases hk : k = 0
        · simpa only [hk, ite_true] using smE (n + 1)
        · simpa only [hk, ite_false] using smK n)
      (F₀ := fun x ↦ φ x * (fixedRowsRatio κ b x ^ (n + 1) * fixedRowsGap κ c B (H, x))) hH₀ (ξ := ξ)
      (c := fun k ↦ if k = 0 then H * Λ ξ else -1) (c₀ := H ^ 2) (fun hξ y hy ↦ ?_) z
    · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false] at hlin
      have e : fixedRowsAmplitude hB.outer_pos B (fixedRowsSymE κ b φ (n + 1)) p H z ξ *
          ((H * Λ ξ : ℝ) : ℂ) - fixedRowsAmplitude hB.outer_pos B (fixedRowsSymK κ B b φ n) p H z ξ =
          ((H ^ 2 : ℝ) : ℂ) * fixedRowsAmplitude hB.outer_pos B (fun x ↦ φ x *
            (fixedRowsRatio κ b x ^ (n + 1) * fixedRowsGap κ c B (H, x))) p H z ξ := by
        rw [← hlin]
        push_cast
        ring
      rw [e]
      exact hsmall hD₁ (by linarith) (g₁ ⟨n, by omega⟩ H hH p hp).toFixedRowsAmp z ξ
    · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, fixedRowsSymE, fixedRowsSymK]
      by_cases hx : φ (fixedRowsPoint B p H ξ y) = 0
      · simp only [hx, zero_mul, mul_zero, add_zero]
      have r₂ := fixedRowsPoint_gap hκ hc hH₀ (hξ₀ hξ) (hB.lower p hp y) (hpt hy hx)
        (fixedRowsBase_pos hκ ha' hb₁ B (hφs _ hx))
      linear_combination φ (fixedRowsPoint B p H ξ y) *
        fixedRowsRatio κ b (fixedRowsPoint B p H ξ y) ^ (n + 1) * r₂
  · -- the reciprocal of the frequency
    have hlin := fixedRowsAmplitude_linear hB.outer_pos hκ hB.smooth (hB.lower p hp)
      (F := fun k : Fin 2 ↦ if k = 0 then fixedRowsSymE κ b φ n else fixedRowsSymI κ B b φ n)
      (fun k ↦ by
        by_cases hk : k = 0
        · simpa only [hk, ite_true] using smE n
        · simpa only [hk, ite_false] using smI n)
      (F₀ := fun x ↦ φ x * -(fixedRowsRatio κ b x ^ n * (fixedRowsGap κ c B (H, x) *
        ((fixedRowsLength κ c B (H, x))⁻¹ * (fixedRowsBase κ B x)⁻¹)))) hH₀ (ξ := ξ)
      (c := fun k ↦ if k = 0 then (H * Λ ξ)⁻¹ else -1) (c₀ := H ^ 2) (fun hξ y hy ↦ ?_) z
    · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false] at hlin
      have e : fixedRowsAmplitude hB.outer_pos B (fixedRowsSymE κ b φ n) p H z ξ *
          (((H * Λ ξ)⁻¹ : ℝ) : ℂ) - fixedRowsAmplitude hB.outer_pos B (fixedRowsSymI κ B b φ n) p H z ξ =
          ((H ^ 2 : ℝ) : ℂ) * fixedRowsAmplitude hB.outer_pos B (fun x ↦ φ x *
            -(fixedRowsRatio κ b x ^ n * (fixedRowsGap κ c B (H, x) *
              ((fixedRowsLength κ c B (H, x))⁻¹ * (fixedRowsBase κ B x)⁻¹)))) p H z ξ := by
        rw [← hlin]
        push_cast
        ring
      rw [e]
      exact hsmall hD₂ (by linarith) (g₂ ⟨n, by omega⟩ H hH p hp).toFixedRowsAmp z ξ
    · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, fixedRowsSymE, fixedRowsSymI]
      by_cases hx : φ (fixedRowsPoint B p H ξ y) = 0
      · simp only [hx, zero_mul, mul_zero, add_zero]
      have hbase := fixedRowsBase_pos hκ ha' hb₁ B (hφs _ hx)
      have r₂ := fixedRowsPoint_gap hκ hc hH₀ (hξ₀ hξ) (hB.lower p hp y) (hpt hy hx) hbase
      have r₃ := fixedRowsPoint_length hκ hc hH₀ (hξ₀ hξ) (hB.lower p hp y) (hpt hy hx)
      have hl : H * Λ ξ ≠ 0 := (mul_pos hH.1 (fixedRows_bracket_pos ξ)).ne'
      have r₄ : (H * Λ ξ)⁻¹ - (fixedRowsBase κ B (fixedRowsPoint B p H ξ y))⁻¹ =
          -(H ^ 2 * fixedRowsGap κ c B (H, fixedRowsPoint B p H ξ y)) *
            ((H * Λ ξ)⁻¹ * (fixedRowsBase κ B (fixedRowsPoint B p H ξ y))⁻¹) := by
        rw [← r₂, inv_sub_inv hl hbase.ne', ← mul_inv, div_eq_mul_inv]
        ring
      rw [r₃]
      linear_combination φ (fixedRowsPoint B p H ξ y) *
        fixedRowsRatio κ b (fixedRowsPoint B p H ξ y) ^ n * r₄

end NLW
