module

public import NLW.Acoustic.VanishCloseLowActualSigned

import all NLW.Acoustic.VanishCloseLowActualSystem
import all NLW.Acoustic.VanishCloseLowActualForcing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rows of the signed low fields

Lemmas 8.7 and 8.11. For a pair `(U, V)` which solves the two low equations up to errors, the signed
fields solve `∂ₐ Y = -i Op(G) Y + L` at every time and every frequency. The smallness of the terms
is `VanishCloseLowActualPair.exists_equations` in `VanishCloseLowActualBounds`.

* `VanishCloseLowActualPair`: the pair and its equations, for one member of the sequence.
* `VanishCloseLowActualSize`: the norms of the pair and of the errors.
* `VanishCloseLowActualPair.hasDerivAt_signed`: the rows.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp

/-- The pair `(U, V)` of one member of the sequence. Both fields are differentiable in the time,
vanish for `t ≤ a₀` with a positive `a₀` and for `t ≥ R`, and solve the two low equations with the
metric `A`, the drift `b`, the coefficients `c` and errors `e₁`, `e₂`. -/
structure VanishCloseLowActualPair (y₀ : Space) (A : ℝ → Space → Mat) (b : ℝ → Space → Space)
    (c : Fin 4 → ℝ → ℂ) (a₀ R : ℝ) (U V U' V' e₁ e₂ : FT → ℂ) : Prop where
  evolving₁ : VanishCloseLowActualEvolving U U'
  evolving₂ : VanishCloseLowActualEvolving V V'
  bounded₁ : VanishCloseLowActualBounded e₁
  bounded₂ : VanishCloseLowActualBounded e₂
  start_pos : 0 < a₀
  eq_zero₁ : ∀ t, t ≤ a₀ ∨ R ≤ t → ∀ ξ, U (t, ξ) = 0
  eq_zero₂ : ∀ t, t ≤ a₀ ∨ R ≤ t → ∀ ξ, V (t, ξ) = 0
  row₁ : ∀ x, U' x = -Complex.I * Op y₀ (vanishCloseLowActualDrift b) U x + V x +
    Op y₀ (vanishCloseLowActualSquare A) (fun x ↦ c 0 x.1 * U x + c 1 x.1 * V x) x + e₁ x
  row₂ : ∀ x, V' x = -Complex.I * Op y₀ (vanishCloseLowActualDrift b) V x -
    Op y₀ (vanishCloseLowActualSquare A) (fun x ↦ c 2 x.1 * U x + c 3 x.1 * V x) x + e₂ x

/-- The norms of the pair and of the errors. The energy norms of `U` and `V` are bounded by `B`, the
norms which are one order weaker are at most `ε`, the scale is at most `ε` at positive times, and
the frequencies of `V` are at most `Λ₀ / H`. -/
structure VanishCloseLowActualSize (B Λ₀ ε : ℝ) (H : ℝ → ℝ) (U V e₁ e₂ : FT → ℂ) : Prop where
  bound₁ : VanishCloseLowActualLe 1 U B
  bound₂ : VanishCloseLowActualLe 0 V B
  small₁ : VanishCloseLowActualLe 0 U ε
  small₂ : VanishCloseLowActualLe (-1) V ε
  error₁ : VanishCloseLowActualLe 0 e₁ ε
  error₂ : VanishCloseLowActualLe (-1) e₂ ε
  scale : ∀ t > 0, H t ≤ ε
  frequency : ∀ t ξ, V (t, ξ) ≠ 0 → H t * J ξ ≤ Λ₀

/-- The time derivative of the first symbol of the signed field. -/
@[expose] def vanishCloseLowActualEntryRate₁ (δ : ℝ) (c : Fin 4 → ℝ → ℂ) (i : Bool)
    (F : Fin 2 → ℝ × ℝ → ℂ) (ζ : ℝ → ℝ) (A A' : ℝ → Space → Mat) (H θ : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ vanishCloseLowActualMain₁ (lowSheetSign i) c (vanishCloseLowActualSquare A)
    (vanishCloseLowActualPhase ζ A H θ) (vanishCloseLowActualEntry₁ (F 0) A H θ)
      (vanishCloseLowActualEntry₂ (F 1) A H θ) t y ξ +
    vanishCloseLowActualRemainder₁ δ (F 0) A A' H θ t y ξ

/-- The time derivative of the second symbol of the signed field. -/
@[expose] def vanishCloseLowActualEntryRate₂ (δ : ℝ) (c : Fin 4 → ℝ → ℂ) (i : Bool)
    (F : Fin 2 → ℝ × ℝ → ℂ) (ζ : ℝ → ℝ) (A A' : ℝ → Space → Mat) (H θ : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ vanishCloseLowActualMain₂ (lowSheetSign i) c (vanishCloseLowActualSquare A)
    (vanishCloseLowActualPhase ζ A H θ) (vanishCloseLowActualEntry₁ (F 0) A H θ)
      (vanishCloseLowActualEntry₂ (F 1) A H θ) t y ξ +
    vanishCloseLowActualRemainder₂ δ (F 1) A A' H θ t y ξ

/-- The forcing of the signed row. -/
@[expose] def vanishCloseLowActualRowForcing (y₀ : Space) (δ : ℝ) (c : Fin 4 → ℝ → ℂ) (i : Bool)
    (F : Fin 2 → ℝ × ℝ → ℂ) (ζ : ℝ → ℝ) (A A' : ℝ → Space → Mat) (b : ℝ → Space → Space)
    (H θ : ℝ → ℝ) (U V U' V' : FT → ℂ) : FT → ℂ :=
  vanishCloseLowActualForcing y₀ (lowSheetSign i) (vanishCloseLowActualDrift b)
    (vanishCloseLowActualPhase ζ A H θ) (vanishCloseLowActualEntry₁ (F 0) A H θ)
    (vanishCloseLowActualEntry₂ (F 1) A H θ) (vanishCloseLowActualEntryRate₁ δ c i F ζ A A' H θ)
    (vanishCloseLowActualEntryRate₂ δ c i F ζ A A' H θ) U V U' V'

/-- The operators of the pair vanish at times at which the pair vanishes. -/
theorem vanishCloseLowActualSigned_eq_zero {y₀ : Space} {A : ℝ → Space → Mat} {H θ : ℝ → ℝ}
    {U V : FT → ℂ} {F : Fin 2 → ℝ × ℝ → ℂ} {t : ℝ}
    (hU : ∀ ξ, U (t, ξ) = 0) (hV : ∀ ξ, V (t, ξ) = 0) (ξ : Space) :
    vanishCloseLowActualSigned y₀ F A H θ U V (t, ξ) = 0 := by
  rw [vanishCloseLowActualSigned, vanishCloseLowActualSymbolOp_eq_zero _ hU,
    vanishCloseLowActualSymbolOp_eq_zero _ hV, add_zero]

section Smooth

variable {K : Set Space} {y₀ : Space} {κ D δ Λ : ℝ} {A A' : ℝ → Space → Mat}
  {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {G : ℝ × ℝ → ℂ}

private theorem contDiff_arg (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (ξ : Space) : ContDiff ℝ 1 fun p : ℝ × Space ↦
      (vanishCloseLowActualRoot (A p.1 p.2) ξ,
        (θ p.1, H p.1 * vanishCloseLowActualRoot (A p.1 p.2) ξ)) := by
  have hH : ContDiff ℝ 1 H := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (h.hasDerivAt_scale t).differentiableAt, ?_⟩
    rw [funext fun t ↦ (h.hasDerivAt_scale t).deriv]
    exact continuous_const.mul
      (continuous_iff_continuousAt.2 fun t ↦ (h.hasDerivAt_scale t).continuousAt)
  have hθ : ContDiff ℝ 1 θ := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (h.hasDerivAt_angle t).differentiableAt, ?_⟩
    rw [funext fun t ↦ (h.hasDerivAt_angle t).deriv]
    exact hH.continuous.inv₀ fun t ↦ (h.scale_pos t).ne'
  have hA : ContDiff ℝ 1 fun p : ℝ × Space ↦ A p.1 p.2 := h.smooth.of_le (by simp)
  have hr : ContDiff ℝ 1 fun p : ℝ × Space ↦ vanishCloseLowActualRoot (A p.1 p.2) ξ :=
    (contDiff_const.add (contDiff_const.inner ℝ (hA.clm_apply contDiff_const))).sqrt fun p ↦
      (Real.sqrt_pos.1 (vanishCloseLowActualRoot_pos hκ (h.elliptic p.1 p.2) ξ)).ne'
  exact hr.prodMk ((hθ.comp contDiff_fst).prodMk ((hH.comp contDiff_fst).mul hr))

private theorem contDiff_entry₂ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) (hG : VanishCloseLowActualPeriodic Λ G) (ξ : Space) :
    ContDiff ℝ 1 fun p : ℝ × Space ↦ vanishCloseLowActualEntry₂ G A H θ p.1 p.2 ξ :=
  (hG.smooth.of_le (by simp)).comp (contDiff_snd.comp (contDiff_arg h hκ ξ))

private theorem contDiff_entry₁ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) (hG : VanishCloseLowActualPeriodic Λ G) (ξ : Space) :
    ContDiff ℝ 1 fun p : ℝ × Space ↦ vanishCloseLowActualEntry₁ G A H θ p.1 p.2 ξ :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_arg h hκ ξ))).mul
    (contDiff_entry₂ h hκ hG ξ)

/-- The rates of the symbols are symbols of order three. -/
private theorem exists_rate_symbol {s : ℂ} {c : Fin 4 → ℝ → ℂ} {l π q₁ q₂ r₁ r₂ : Sym} {M : ℝ}
    (hl : VanishCloseLowActualSymbol K y₀ 2 M l)
    (hc : ∀ i, Measurable (c i)) (hcM : ∀ i t, ‖c i t‖ ≤ M)
    (hπ : VanishCloseLowActualSymbol K y₀ 1 M π) (hq₁ : VanishCloseLowActualSymbol K y₀ 1 M q₁)
    (hq₂ : VanishCloseLowActualSymbol K y₀ 0 M q₂) (hr₁ : VanishCloseLowActualSymbol K y₀ 1 M r₁)
    (hr₂ : VanishCloseLowActualSymbol K y₀ 0 M r₂) :
    (∃ E, VanishCloseLowActualSymbol K y₀ 3 E fun t y ξ ↦
      vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ) ∧
    ∃ E, VanishCloseLowActualSymbol K y₀ 3 E fun t y ξ ↦
      vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ := by
  have h₁ {j : ℝ} {a : Sym} (e : ℝ → ℂ) (he : Measurable e) {N C : ℝ} (hN : ∀ t, ‖e t‖ ≤ N)
      (hj : j ≤ 3) (ha : VanishCloseLowActualSymbol K y₀ j C a) :
      VanishCloseLowActualSymbol K y₀ 3 (N * C) fun t y ξ ↦ e t * a t y ξ :=
    (ha.const_mul he hN).of_le hj
  have hn (i : Fin 4) (t : ℝ) : ‖-(c i t)‖ ≤ M := (norm_neg _).trans_le (hcM i t)
  have hs : ∀ _ : ℝ, ‖Complex.I * s‖ ≤ ‖Complex.I * s‖ := fun _ ↦ le_rfl
  refine ⟨⟨_, (((h₁ _ (hc 0).neg (hn 0) (by norm_num) (hq₁.mul hl)).add
    (h₁ _ (hc 2) (hcM 2) (by norm_num) (hq₂.mul hl))).add
    (h₁ _ measurable_const hs (by norm_num) (hπ.mul hq₁))).add (hr₁.of_le (by norm_num))⟩, ?_⟩
  have h₂ := (((h₁ (fun _ ↦ -1) measurable_const (fun _ ↦ le_rfl) (by norm_num) hq₁).add
    ((h₁ _ (hc 1).neg (hn 1) (by norm_num) (hq₁.mul hl)).add
    (h₁ _ (hc 3) (hcM 3) (by norm_num) (hq₂.mul hl)))).add
    (h₁ _ measurable_const hs (by norm_num) (hπ.mul hq₂))).add (hr₂.of_le (by norm_num))
  simp only [neg_one_mul] at h₂
  exact ⟨_, h₂⟩

end Smooth

section Rows

variable {K : Set Space} {y₀ : Space} {κ D δ Λ a₀ R : ℝ} {A A' : ℝ → Space → Mat}
  {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {p : ℕ} {P g : ℝ → ℝ} {hP : Continuous P}
  {hg : Continuous g} {χ ζ : ℝ → ℝ} {U V U' V' e₁ e₂ : FT → ℂ}

local notation "Φ" => vanishCloseLowActualFrame p hP hg χ
local notation "cf" => vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g) H θ

namespace VanishCloseLowActualPair

variable {c : Fin 4 → ℝ → ℂ}

private theorem deriv_eq_zero (h : VanishCloseLowActualPair y₀ A b c a₀ R U V U' V' e₁ e₂) {t : ℝ}
    (ht : t ≤ 0) (ξ : Space) : U' (t, ξ) = 0 ∧ V' (t, ξ) = 0 := by
  have hn : ∀ᶠ s in 𝓝 t, s ≤ a₀ :=
    (eventually_lt_nhds (ht.trans_lt h.start_pos)).mono fun _ hs ↦ hs.le
  constructor
  · refine (h.evolving₁.hasDerivAt t ξ).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hn] with s hs using h.eq_zero₁ s (.inl hs) ξ
  · refine (h.evolving₂.hasDerivAt t ξ).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hn] with s hs using h.eq_zero₂ s (.inl hs) ξ

/-- The signed field solves its row at every time and every frequency. -/
theorem hasDerivAt_signed (h : VanishCloseLowActualPair y₀ A b cf a₀ R U V U' V' e₁ e₂)
    (hA : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hκ : 0 < κ) (hC : VanishCloseLowActualCutoff p hP hg χ ζ Λ) (i : Bool)
    (hcm : ∀ i, Measurable (cf i)) {M : ℝ} (hcM : ∀ i t, ‖cf i t‖ ≤ M) (t : ℝ) (ξ : Space) :
    HasDerivAt (fun s ↦ vanishCloseLowActualSigned y₀ (Φ i) A H θ U V (s, ξ))
      (-Complex.I * Op y₀ (vanishCloseLowActualGenerator ζ i A b H θ)
          (vanishCloseLowActualSigned y₀ (Φ i) A H θ U V) (t, ξ) +
        vanishCloseLowActualRowForcing y₀ δ cf i (Φ i) ζ A A' b H θ U V U' V' (t, ξ)) t := by
  rcases le_or_gt t 0 with ht | ht
  · have hn : ∀ᶠ s in 𝓝 t, s ≤ a₀ :=
      (eventually_lt_nhds (ht.trans_lt h.start_pos)).mono fun _ hs ↦ hs.le
    have hU := h.eq_zero₁ t (.inl (ht.trans h.start_pos.le))
    have hV := h.eq_zero₂ t (.inl (ht.trans h.start_pos.le))
    have hY := vanishCloseLowActualSigned_eq_zero (y₀ := y₀) (A := A) (H := H) (θ := θ) (F := Φ i) hU hV
    refine ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hn] with s hs using
        vanishCloseLowActualSigned_eq_zero (h.eq_zero₁ s (.inl hs)) (h.eq_zero₂ s (.inl hs)) ξ
    · rw [vanishCloseLowActualRowForcing, vanishCloseLowActualForcing,
        vanishCloseLowActualSymbolOp_eq_zero _ hU, vanishCloseLowActualSymbolOp_eq_zero _ hV,
        vanishCloseLowActualSymbolOp_eq_zero _ fun ξ ↦ (h.deriv_eq_zero ht ξ).1,
        vanishCloseLowActualSymbolOp_eq_zero _ fun ξ ↦ (h.deriv_eq_zero ht ξ).2,
        vanishCloseLowActualSymbolOp_eq_zero _ hY, vanishCloseLowActualSymbolOp_eq_zero
          (u := fun x ↦ Op y₀ (vanishCloseLowActualEntry₁ (Φ i 0) A H θ) U x +
            Op y₀ (vanishCloseLowActualEntry₂ (Φ i 1) A H θ) V x) _ hY]
      simp
  · obtain ⟨M₀, hM₀, s₀⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame i 0)
    obtain ⟨M₁, hM₁, s₁⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame i 1)
    obtain ⟨M₂, hM₂, s₂⟩ := exists_lowActual_symbols K y₀ D δ hκ hC.periodic_quotient
    let N := M + M₀ + M₁ + M₂
    have hM : 0 ≤ M := (norm_nonneg _).trans (hcM 0 0)
    have n₀ : M₀ ≤ N := by dsimp only [N]; linarith only [hM, hM₁, hM₂]
    have n₁ : M₁ ≤ N := by dsimp only [N]; linarith only [hM, hM₀, hM₂]
    have n₂ : M₂ ≤ N := by dsimp only [N]; linarith only [hM, hM₁, hM₀]
    have n₃ : M ≤ N := by dsimp only [N]; linarith only [hM₀, hM₁, hM₂]
    have hl := (s₀ hA).2.1.mono n₀
    have hq₁ := (s₀ hA).2.2.1.mono n₀
    have hr₁ := (s₀ hA).2.2.2.2.1.mono n₀
    have hq₂ := (s₁ hA).2.2.2.1.mono n₁
    have hr₂ := (s₁ hA).2.2.2.2.2.mono n₁
    have hπ := (s₂ hA).2.2.1.mono n₂
    obtain ⟨⟨E₁, hE₁⟩, E₂, hE₂⟩ := exists_rate_symbol (s := lowSheetSign i) hl hcm
      (fun i t ↦ (hcM i t).trans n₃) hπ hq₁ hq₂ hr₁ hr₂
    have hE₁' : VanishCloseLowActualSymbol K y₀ 3 E₁
      (vanishCloseLowActualEntryRate₁ δ cf i (Φ i) ζ A A' H θ) := hE₁
    have hE₂' : VanishCloseLowActualSymbol K y₀ 3 E₂
      (vanishCloseLowActualEntryRate₂ δ cf i (Φ i) ζ A A' H θ) := hE₂
    have d₁ := hasDerivAt_vanishCloseLowActualSymbolOp hK hy₀ hq₁ hE₁' (by norm_num) (by norm_num)
      (contDiff_entry₁ hA hκ (hC.periodic_frame i 0))
      (fun t ht y ξ ↦ hasDerivAt_vanishCloseLowActualEntry₁_main hA hκ hC i ht y ξ)
        h.evolving₁ ht ξ
    have d₂ := hasDerivAt_vanishCloseLowActualSymbolOp hK hy₀ hq₂ hE₂' (by norm_num) (by norm_num)
      (contDiff_entry₂ hA hκ (hC.periodic_frame i 1))
      (fun t ht y ξ ↦ hasDerivAt_vanishCloseLowActualEntry₂_main hA hκ hC i ht y ξ)
        h.evolving₂ ht ξ
    refine (d₁.add d₂).congr_deriv ?_
    rw [vanishCloseLowActualRowForcing, vanishCloseLowActualForcing]
    have he : Op y₀ (fun t y ξ ↦ vanishCloseLowActualDrift b t y ξ -
        lowSheetSign i * vanishCloseLowActualPhase ζ A H θ t y ξ)
        (fun x ↦ Op y₀ (vanishCloseLowActualEntry₁ (Φ i 0) A H θ) U x +
          Op y₀ (vanishCloseLowActualEntry₂ (Φ i 1) A H θ) V x) (t, ξ) =
      Op y₀ (vanishCloseLowActualGenerator ζ i A b H θ)
          (vanishCloseLowActualSigned y₀ (Φ i) A H θ U V) (t, ξ) := rfl
    rw [he]
    ring

end VanishCloseLowActualPair

end Rows

end NLW
