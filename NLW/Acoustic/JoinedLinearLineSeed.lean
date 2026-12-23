module

public import NLW.Acoustic.JoinedLinearLineContinuity
public import NLW.Acoustic.JoinedLinearLineInverse
public import NLW.Acoustic.JoinedLinearLinePeriodic
import all NLW.Acoustic.TimeLineOutwardExtTorusJet
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The extended coefficients as limits of smooth joined operators

Section 6.5. The seed has finite regularity, so the linearization at the seed is a limit of
operators with smooth coefficients. If the symmetrized coefficients of a sequence of smooth joined
operators in the physical representation, divided by smooth positive periodic factors, form a
uniform Cauchy sequence on the torus times the unit ball and converge along the orbit of the time to
the true linearization for `|y| < r`, and if the further hypotheses of `lineExtensionData_of_cauchy`
hold, then their limit is a continuous family of coefficients on the torus times space which
satisfies the hypotheses `LineTrue` and `LineSeed`. The continuity, also across the interface, and
the periodicity of the coefficients of the smooth operators are proved in
`JoinedLinearLineContinuity` and `JoinedLinearLinePeriodic`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

variable {q : JoinedParams}

/-- The normalized symmetrized coefficients of a smooth joined operator in the physical
representation. -/
@[expose] noncomputable def lineNormal (c : LineChart q) (P₁ : Smooth) (E : JoinedSmallOperator)
    (M : Ball) (a : Q) (y : Cell) : ℝ := lineSym (c.physical P₁ E) a y / (M : Cell → ℝ) y

/-- The coefficients in the physical representation are periodic. -/
theorem lineSym_physical_periodic (c : LineChart q) {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
    {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic)) (a : Q) (n : Fin 2) (y : Cell) :
    lineSym (c.physical P₁ E) a (y + joinedLinearTorusUnit n) = lineSym (c.physical P₁ E) a y := by
  have hb := linePhysBall_periodic q hE'
  have ho := c.physOuter_periodic hP hE
  have h₁ : (y + joinedLinearTorusUnit n).2 = y.2 := add_zero _
  have h₂ : lineBallInverse (y + joinedLinearTorusUnit n) =
      lineBallInverse y + joinedLinearTorusUnit n := by
    refine Prod.ext rfl ?_
    change (Real.sqrt (1 - ‖(y + joinedLinearTorusUnit n).2‖ ^ 2))⁻¹ •
      (y + joinedLinearTorusUnit n).2 = _ + 0
    rw [h₁, add_zero]
    rfl
  have h₃ := c.outerInverse_add_unit n y
  have hbd {d : Ball} (hd : d ∈ joinedLinearBallPeriodic) :
      (d : Cell → ℝ) (lineBallInverse (y + joinedLinearTorusUnit n)) =
        (d : Cell → ℝ) (lineBallInverse y) := by rw [h₂, hd n]
  have hod {d : Smooth} (hd : d ∈ smallPeriodic) :
      (d : Outer → ℝ) (c.outerInverse (y + joinedLinearTorusUnit n)) =
        (d : Outer → ℝ) (c.outerInverse y) := by rw [h₃, hd n]
  rcases a with _ | i | ⟨i, j⟩
  · simp only [lineSym, LineChart.physical, h₁, hbd hb.2.2, hod ho.2.2]
  · simp only [lineSym, LineChart.physical, h₁, hbd (hb.2.1 i), hod (ho.2.1 i)]
  · simp only [lineSym, LineChart.physical, h₁, hbd (hb.1 i j), hbd (hb.1 j i), hod (ho.1 i j),
      hod (ho.1 j i)]

/-- The retraction of space onto the closed unit ball. -/
private noncomputable def retract (y : Cell) : Cell := (y.1, (max 1 ‖y.2‖)⁻¹ • y.2)

private theorem continuous_retract : Continuous retract := by
  have h : Continuous fun y : Cell => (max 1 ‖y.2‖)⁻¹ :=
    (continuous_const.max (continuous_norm.comp continuous_snd)).inv₀ fun y =>
      (lt_max_of_lt_left one_pos).ne'
  exact continuous_fst.prodMk (h.smul continuous_snd)

private theorem norm_retract_le (y : Cell) : ‖(retract y).2‖ ≤ 1 := by
  have h : 0 < max 1 ‖y.2‖ := lt_max_of_lt_left one_pos
  change ‖(max 1 ‖y.2‖)⁻¹ • y.2‖ ≤ 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

private theorem retract_eq {y : Cell} (hy : ‖y.2‖ ≤ 1) : retract y = y := by
  refine Prod.ext rfl ?_
  change (max 1 ‖y.2‖)⁻¹ • y.2 = y.2
  rw [max_eq_left hy, inv_one, one_smul]

/-- A function on the torus times space is continuous if its pullback to the cover is. -/
private theorem continuous_of_torusPoint {f : Circle₂ × Space → ℝ}
    (h : Continuous (f ∘ lineTorusPoint)) : Continuous f := by
  refine isOpenQuotientMap_cover.isQuotientMap.continuous_iff.mpr ?_
  have h₁ : f ∘ timeLineOutwardExtCover = (f ∘ lineTorusPoint) ∘
      fun w : Cell => ((2 * Real.pi)⁻¹ • w.1, w.2) := by
    funext w
    change f _ = f (lineTorusPoint _)
    rw [lineTorusPoint, smul_inv_smul₀ (by positivity)]
  rw [h₁]
  exact h.comp ((continuous_fst.const_smul (2 * Real.pi)⁻¹).prodMk continuous_snd)

/-- An inequality between continuous functions on the open unit ball holds on the closed ball. -/
private theorem le_of_open {f : Cell → ℝ} (hf : Continuous f) {δ : ℝ}
    (h : ∀ y : Cell, ‖y.2‖ < 1 → f y ≤ δ) {y : Cell} (hy : ‖y.2‖ ≤ 1) : f y ≤ δ := by
  have hc : Continuous fun s : ℝ => f (y.1, s • y.2) :=
    hf.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
  have ht : Tendsto (fun s : ℝ => f (y.1, s • y.2)) (𝓝[<] 1) (𝓝 (f y)) := by
    have h₁ := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa only [one_smul] using h₁
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with s hs
  refine h _ ?_
  change ‖s • y.2‖ < 1
  rw [norm_smul, Real.norm_of_nonneg hs.1.le]
  exact (mul_le_of_le_one_right hs.1.le hy).trans_lt hs.2

private theorem lineSym_swap (e : LineCoefficients (Fin 4) (Cell → ℝ)) (i j : Fin 4) (y : Cell) :
    lineSym e (some (.inr (i, j))) y = lineSym e (some (.inr (j, i))) y := by
  change (_ + _) / 2 = (_ + _) / 2
  rw [add_comm]

/-- The limit of a uniform Cauchy sequence of continuous functions on the cover. -/
private theorem exists_uniform_limit {F : ℕ → Q → Cell → ℝ} (hFc : ∀ n a, Continuous (F n a))
    (hF : ∀ δ > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ (a : Q) (y : Cell), |F n a y - F m a y| ≤ δ) :
    ∃ G : Q → Cell → ℝ, (∀ a, Continuous (G a)) ∧
      (∀ a y, Tendsto (fun n => F n a y) atTop (𝓝 (G a y))) ∧
        ∀ δ > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ (a : Q) (y : Cell), |F n a y - G a y| ≤ δ := by
  have hlim (a : Q) (y : Cell) : ∃ g, Tendsto (fun n => F n a y) atTop (𝓝 g) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun δ hδ => ?_)
    obtain ⟨n₀, h⟩ := hF (δ / 2) (half_pos hδ)
    refine ⟨n₀, fun n hn m hm => ?_⟩
    rw [Real.dist_eq]
    exact (h n hn m hm a y).trans_lt (half_lt_self hδ)
  choose G hG using hlim
  have hFG (δ : ℝ) (hδ : 0 < δ) : ∃ n₀, ∀ n ≥ n₀, ∀ (a : Q) (y : Cell), |F n a y - G a y| ≤ δ := by
    obtain ⟨n₀, h⟩ := hF δ hδ
    refine ⟨n₀, fun n hn a y => ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub (hG a y)).abs) ?_
    exact (eventually_ge_atTop n₀).mono fun m hm => h n hn m hm a y
  refine ⟨G, fun a => ?_, hG, hFG⟩
  have hu : TendstoUniformly (fun n => F n a) (G a) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun δ hδ => ?_
    obtain ⟨n₀, h⟩ := hFG (δ / 2) (half_pos hδ)
    refine (eventually_ge_atTop n₀).mono fun n hn y => ?_
    rw [dist_comm, Real.dist_eq]
    exact (h n hn a y).trans_lt (half_lt_self hδ)
  exact hu.continuous (Eventually.of_forall fun n => hFc n a).frequently

/-- A continuous periodic symmetric family on the cover comes from the torus. -/
private theorem exists_torus_family {G : Q → Cell → ℝ} (hGc : ∀ a, Continuous (G a))
    (hGp : ∀ a (k : Fin 2) (y : Cell), G a (y + joinedLinearTorusUnit k) = G a y)
    (hGs : ∀ i j y, G (some (.inr (i, j))) y = G (some (.inr (j, i))) y) :
    ∃ A : Q → Circle₂ × Space → ℝ, (∀ a, Continuous (A a)) ∧
      ∀ a y, lineSymm A a (lineTorusPoint y) = G a y := by
  let A : Q → Circle₂ × Space → ℝ := fun a p => G a (lineTorusRep p)
  have hAG (a : Q) (y : Cell) : A a (lineTorusPoint y) = G a y :=
    line_eq_of_torusPoint_eq (fun y => hGp a 0 y) (fun y => hGp a 1 y) (lineTorusPoint_rep _)
  refine ⟨A, fun a => ?_, fun a y => ?_⟩
  · refine continuous_of_torusPoint ?_
    rw [show A a ∘ lineTorusPoint = G a from funext fun y => hAG a y]
    exact hGc a
  · rcases a with _ | i | ⟨i, j⟩
    · exact hAG _ y
    · exact hAG _ y
    · change (A (some (.inr (i, j))) _ + A (some (.inr (j, i))) _) / 2 = _
      rw [hAG, hAG, ← hGs i j, add_self_div_two]

private theorem retract_add_unit (k : Fin 2) (y : Cell) :
    retract (y + joinedLinearTorusUnit k) = retract y + joinedLinearTorusUnit k := by
  have h₂ : (y + joinedLinearTorusUnit k).2 = y.2 := add_zero _
  refine Prod.ext rfl ?_
  change (max 1 ‖(y + joinedLinearTorusUnit k).2‖)⁻¹ • (y + joinedLinearTorusUnit k).2 = _ + 0
  rw [h₂, add_zero]
  rfl

/-- The points of the orbit of the time through the origin of the torus. -/
theorem torusTube_eq_lineTorusPoint (q : JoinedParams) (e : ℝ × ℝ) (t : ℝ) (y : Space) :
    ((torusTube q.lineDirection e (t, 0), y) : Circle₂ × Space) =
      lineTorusPoint (t • q.ε⁻¹ • q.Ω, y) := by
  have h := lineTorusPoint_orbit q e 0 y t
  rw [zero_add] at h
  rw [h]
  refine Prod.ext ?_ rfl
  have h₀ : (lineTorusPoint ((0 : ℝ × ℝ), y)).1 = 0 := by
    refine Prod.ext ?_ ?_ <;>
    · change ((2 * Real.pi * (0 : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0
      rw [mul_zero]
      rfl
  change _ = (lineTorusPoint ((0 : ℝ × ℝ), y)).1 + _
  rw [h₀, zero_add]

/-- The coefficients are close to the factor times the limit. -/
private theorem closeAt_of_limit {c : LineChart q} {P₁ : Smooth} {E : JoinedSmallOperator} {M : Ball}
    {A : Q → Circle₂ × Space → ℝ} {δ Λ : ℝ} (hδ : 0 < δ) {y : Cell} (hM₀ : 0 < (M : Cell → ℝ) y)
    (hMb : smallJet (joinedLinearPoint y) q.linePhys 44 M ≤ Λ)
    (h : ∀ a, |lineNormal c P₁ E M a y - lineSymm A a (lineTorusPoint y)| ≤ δ / (Λ + 1)) :
    LineCloseAt (c.physical P₁ E) M A δ y := by
  have hMΛ : (M : Cell → ℝ) y ≤ Λ := (le_abs_self _).trans
    ((le_smallJet (joinedLinearPoint y) q.linePhys 44 M).trans hMb)
  have hΛ : 0 < Λ := hM₀.trans_le hMΛ
  have key (a : Q) : |(M : Cell → ℝ) y * lineSymm A a (lineTorusPoint y) -
      lineSym (c.physical P₁ E) a y| ≤ δ := by
    have h₃ : (M : Cell → ℝ) y * lineSymm A a (lineTorusPoint y) - lineSym (c.physical P₁ E) a y =
        -((M : Cell → ℝ) y * (lineNormal c P₁ E M a y - lineSymm A a (lineTorusPoint y))) := by
      rw [lineNormal, mul_sub, mul_div_cancel₀ _ hM₀.ne']
      ring
    rw [h₃, abs_neg, abs_mul, abs_of_pos hM₀]
    refine (mul_le_mul hMΛ (h a) (abs_nonneg _) hΛ.le).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨fun i j => key (some (.inr (i, j))), fun i => key (some (.inl i)), key none⟩

/-- Section 6.5: the data `LineExtensionData` from a sequence of smooth joined operators.
Hypotheses: the operators `E n` have size `η` in the directional sense through order `44`; the
factors `M n` are periodic, at least `m₀ > 0`, and bounded by `Λ` with their derivatives of order at
most `44` along `∂_τ` and in space; the normalized symmetrized coefficients form a uniform Cauchy
sequence on the torus times the open unit ball, and converge along the orbit of the time to those of
the linearization at `φ` for `|y| < r`, where `S < r ≤ 1 ≤ R` and `S` is less than the radius of `κ
= 1/2`; `Ω.1 ≠ 0`; and `P₁` is periodic and vanishes for `κ > K / 2`. The continuity and the
periodicity of the limit are conclusions. The existence of such a sequence for the seed is not
proved here. -/
theorem lineExtensionData_of_cauchy (c : LineChart q) {P₁ : Smooth} (hΩ : q.Ω.1 ≠ 0)
    (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    {E : ℕ → JoinedSmallOperator} {M : ℕ → Ball} {η Λ m₀ : ℝ} (hE : ∀ n, (E n).LineSmall q 44 η)
    (hM : ∀ n, M n ∈ joinedLinearBallPeriodic) (hm₀ : 0 < m₀)
    (hMl : ∀ n (y : Cell), m₀ ≤ (M n : Cell → ℝ) y)
    (hMb : ∀ n (y : Cell), smallJet (joinedLinearPoint y) q.linePhys 44 (M n) ≤ Λ)
    (hcauchy : ∀ δ > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ (a : Q) (y : Cell), ‖y.2‖ < 1 →
      |lineNormal c P₁ (E n) (M n) a y - lineNormal c P₁ (E m) (M m) a y| ≤ δ)
    {e : ℝ × ℝ} {α S r R : ℝ} {φ : ST → ℝ} (hSr : S < r) (hr₁ : r ≤ 1) (hR : 1 ≤ R)
    (hSc : S < c.rad (-(1 / 2) / q.ε))
    (htrue : ∀ (a : Q) (t : ℝ) (y : Space), ‖y‖ < r →
      Tendsto (fun n => lineNormal c P₁ (E n) (M n) a (t • q.ε⁻¹ • q.Ω, y)) atTop
        (𝓝 (lineSymm (graphTrialTimeLineCoefficient α 0 0 φ) a (t, y)))) :
    LineExtensionData q P₁ e α S R φ η := by
  have hMpos (n : ℕ) (y : Cell) : 0 < (M n : Cell → ℝ) y := hm₀.trans_le (hMl n y)
  have hNc (n : ℕ) (a : Q) : Continuous (lineNormal c P₁ (E n) (M n) a) :=
    (c.continuous_physical hΩ hP' (hE n).transition a).div
      (joinedSmoothAlgebra_contDiff (M n)).continuous fun y => (hMpos n y).ne'
  obtain ⟨G, hGc, hG, hFG⟩ := exists_uniform_limit
    (F := fun n a y => lineNormal c P₁ (E n) (M n) a (retract y))
    (fun n a => (hNc n a).comp continuous_retract) fun δ hδ => by
      obtain ⟨n₀, h⟩ := hcauchy δ hδ
      exact ⟨n₀, fun n hn m hm a y => le_of_open ((hNc n a).sub (hNc m a)).abs
        (fun y hy => h n hn m hm a y hy) (norm_retract_le y)⟩
  have hGp (a : Q) (k : Fin 2) (y : Cell) : G a (y + joinedLinearTorusUnit k) = G a y := by
    refine tendsto_nhds_unique (hG a _) ((hG a y).congr fun n => ?_)
    rw [retract_add_unit, lineNormal, lineNormal, hM n k, lineSym_physical_periodic c hP
      (hE n).outer_periodic (hE n).ball_periodic]
  have hGs (i j : Fin 4) (y : Cell) : G (some (.inr (i, j))) y = G (some (.inr (j, i))) y := by
    refine tendsto_nhds_unique (hG _ y) ((hG _ y).congr fun n => ?_)
    rw [lineNormal, lineNormal, lineSym_swap]
  obtain ⟨A, hA, hAG⟩ := exists_torus_family hGc hGp hGs
  refine ⟨c, A, r, Λ, m₀, hSr, hr₁.trans hR, hSc, hm₀, hA, fun a t y hy => ?_, fun δ hδ => ?_⟩
  · rw [torusTube_eq_lineTorusPoint, hAG]
    refine tendsto_nhds_unique (hG a _) ((htrue a t y hy).congr fun n => ?_)
    rw [retract_eq (y := (t • q.ε⁻¹ • q.Ω, y)) (hy.le.trans hr₁)]
  · have hΛ : 0 ≤ Λ := (smallJet_nonneg _ _ _ _).trans (hMb 0 0)
    obtain ⟨n₀, h⟩ := hFG (δ / (Λ + 1)) (by positivity)
    refine ⟨E n₀, M n₀, hE n₀, hM n₀, hMl n₀, hMb n₀, fun y hy => ?_⟩
    refine closeAt_of_limit hδ (hMpos n₀ y) (hMb n₀ y) fun a => ?_
    have h₁ := h n₀ le_rfl a y
    rw [retract_eq hy.le] at h₁
    rwa [hAG]

end NLW
