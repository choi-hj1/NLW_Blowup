module

public import NLW.Acoustic.VanishCloseLowActualRowTested

import all NLW.Acoustic.VanishCloseLowActualPair
import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite weighted norms of the low pair of one displacement

Lemma 8.7. On the compact time interval of one displacement the scale `H` is bounded below, so the
cut-off pair is supported in a ball of frequencies. The weighted norms of nonnegative order of the
pair and of its rate, the norm of order one of each signed field and the `L²` norm of its forcing
are finite. The bounds are not uniform; they are only used to integrate the time derivative of a
pairing.

* `VanishCloseLowActualData.exists_pair_le`: finite norms of the pair and of its time derivative.
* `VanishCloseLowActualData.exists_signed_le`: finite norms of a signed field and of its forcing.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

/-- A transform with compact time support, cut off to `H⟨ξ⟩ ≤ Λ₀`, has finite weighted norms. -/
private theorem exists_band_le {H : ℝ → ℝ} (hH : Continuous H) (hH₀ : ∀ t, 0 < H t) {Λ₀ C : ℝ}
    {m : ℝ → Space → ℂ} (hm : Measurable (uncurry m)) (hC : 0 ≤ C)
    (hmb : ∀ t ξ, ‖m t ξ‖ ≤ C ∧ (Λ₀ < H t * J ξ → m t ξ = 0)) {u : CT → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C' : ℝ, Le r (fun x ↦ m x.1 x.2 * 𝓟 u x) C' := by
  obtain ⟨h₀, hh₀, hmin⟩ : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ t ∈ Prod.fst '' tsupport u, h₀ ≤ H t := by
    rcases (Prod.fst '' tsupport u).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun t ht ↦ by rw [he] at ht; exact absurd ht (notMem_empty t)⟩
    · obtain ⟨t₀, -, ht₀⟩ := (hc.isCompact.image continuous_fst).exists_isMinOn hne hH.continuousOn
      exact ⟨H t₀, hH₀ t₀, fun t ht ↦ ht₀ ht⟩
  have hzero (x : FT) (hx : |Λ₀| / h₀ < J x.2) : m x.1 x.2 * 𝓟 u x = 0 := by
    by_cases ht : x.1 ∈ Prod.fst '' tsupport u
    · have h₁ : Λ₀ < H x.1 * J x.2 := by
        rw [div_lt_iff₀ hh₀] at hx
        calc Λ₀ ≤ |Λ₀| := le_abs_self _
          _ < J x.2 * h₀ := hx
          _ ≤ J x.2 * H x.1 := mul_le_mul_of_nonneg_left (hmin _ ht) (japaneseBracket_pos _).le
          _ = _ := mul_comm _ _
      rw [(hmb x.1 x.2).2 h₁, zero_mul]
    · have h₁ : 𝓟 u (x.1, x.2) = 0 := physicalCarrierAngularProfile_eq_zero (fun y ↦
        image_eq_zero_of_notMem_tsupport fun hy ↦ ht ⟨(x.1, y), hy, rfl⟩) x.2
      rw [show x = (x.1, x.2) from rfl, h₁, mul_zero]
  have h₀' := (physicalCarrierAngularProfile_le hu hc).mul (c := fun x ↦ m x.1 x.2) hm hC
    fun x _ ↦ (hmb x.1 x.2).1
  refine ⟨_, h₀'.of_norm_le (r' := r) (D := (|Λ₀| / h₀) ^ r) h₀'.measurable (by positivity) fun x ↦ ?_⟩
  rcases lt_or_ge (|Λ₀| / h₀) (J x.2) with hx | hx
  · rw [hzero x hx, norm_zero, mul_zero, mul_zero, mul_zero]
  · rw [Real.rpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (japaneseBracket_pos _).le hx hr) (norm_nonneg _)

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ ε Λ Λ₁ Λ₀ : ℝ} {p : ℕ} {P g χ χ₀ ζ : ℝ → ℝ}
  {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ}

namespace VanishCloseLowActualData

local notation "u₁" => vanishCloseLowActualFirst p P g H θ B c δ w
local notation "u₂" => vanishCloseLowActualSecond p P g H θ B c δ w

/-- The weighted norms of the pair of one displacement and of its time derivative are finite. -/
theorem exists_pair_le (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ₀)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, Le r (vanishCloseLowActualCarrier χ₀ H u₁) C ∧ Le r (vanishCloseLowActualCarrier χ₀ H u₂) C ∧
      Le r (vanishCloseLowActualCarrierRate δ χ₀ H u₁) C ∧
        Le r (vanishCloseLowActualCarrierRate δ χ₀ H u₂) C := by
  have hH := (contDiff_vanishCloseLowActual_scale h.geometry.hasDerivAt_scale).continuous
  have hH₀ := h.geometry.scale_pos
  obtain ⟨M, hM, hs⟩ := exists_lowActual_cutoff_le δ hχ
  obtain ⟨⟨hm, hm'⟩, hmb⟩ := hs H hH.measurable hH₀
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have key {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hus : tsupport u ⊆ tsupport w) :
      ∃ C : ℝ, Le r (vanishCloseLowActualCarrier χ₀ H u) C ∧
        Le r (vanishCloseLowActualCarrierRate δ χ₀ H u) C := by
    have hc : HasCompactSupport u := h.compact.of_isClosed_subset (isClosed_tsupport _) hus
    have hu' : ContDiff ℝ ∞ (scalarTimeDeriv u) := (hu.fderiv_right (by simp)).clm_apply contDiff_const
    have hc' : HasCompactSupport (scalarTimeDeriv u) := (hc.fderiv ℝ).comp_left
      (g := fun L : CT →L[ℝ] ℂ ↦ L _) rfl
    obtain ⟨C₁, h₁⟩ := exists_band_le hH hH₀ (Λ₀ := Λ₀) hm hM
      (fun t ξ ↦ ⟨(hmb t ξ).1, fun h ↦ ((hmb t ξ).2.2 h).1⟩) hu.continuous hc hr
    obtain ⟨C₂, h₂⟩ := exists_band_le hH hH₀ (Λ₀ := Λ₀) hm' hM
      (fun t ξ ↦ ⟨(hmb t ξ).2.1, fun h ↦ ((hmb t ξ).2.2 h).2⟩) hu.continuous hc hr
    obtain ⟨C₃, h₃⟩ := exists_band_le hH hH₀ (Λ₀ := Λ₀) hm hM
      (fun t ξ ↦ ⟨(hmb t ξ).1, fun h ↦ ((hmb t ξ).2.2 h).1⟩) hu'.continuous hc' hr
    exact ⟨C₁ + (C₂ + C₃), h₁.mono (le_add_of_nonneg_right (add_nonneg h₂.nonneg h₃.nonneg)),
      (h₂.add h₃).mono (le_add_of_nonneg_left h₁.nonneg)⟩
  obtain ⟨C₁, h₁, h₁'⟩ := key hu hus
  obtain ⟨C₂, h₂, h₂'⟩ := key hv hvs
  exact ⟨C₁ + C₂, h₁.mono (le_add_of_nonneg_right h₂.nonneg), h₂.mono (le_add_of_nonneg_left h₁.nonneg),
    h₁'.mono (le_add_of_nonneg_right h₂.nonneg), h₂'.mono (le_add_of_nonneg_left h₁.nonneg)⟩

/-- The signed fields of one displacement have finite norms with one weight, and their forcings are
square integrable. -/
theorem exists_signed_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ₀) {hPc : Continuous P} {hgc : Continuous g}
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε) (i : Bool)
    {cf : Fin 4 → ℝ → ℂ} (hcm : ∀ i, Measurable (cf i)) {M : ℝ} (hcM : ∀ i t, ‖cf i t‖ ≤ M) :
    ∃ C : ℝ, Le 1 (vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ i) A H θ
        (vanishCloseLowActualCarrier χ₀ H u₁) (vanishCloseLowActualCarrier χ₀ H u₂)) C ∧
      Le 0 (vanishCloseLowActualRowForcing y₀ δ cf i (vanishCloseLowActualFrame p hPc hgc χ i) ζ A A' b
        H θ (vanishCloseLowActualCarrier χ₀ H u₁) (vanishCloseLowActualCarrier χ₀ H u₂)
        (vanishCloseLowActualCarrierRate δ χ₀ H u₁) (vanishCloseLowActualCarrierRate δ χ₀ H u₂)) C := by
  have hA := h.geometry
  obtain ⟨C, hU, hV, hU', hV'⟩ := h.exists_pair_le hP hg hχ (r := 3) (by norm_num)
  let Φ := vanishCloseLowActualFrame p hPc hgc χ i
  obtain ⟨M₀, hM₀, s₀⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame i 0)
  obtain ⟨M₁, hM₁, s₁⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame i 1)
  obtain ⟨M₂, hM₂, s₂⟩ := exists_lowActual_symbols K y₀ D δ hκ hC.periodic_quotient
  let L := M + M₀ + M₁ + M₂
  have hM : 0 ≤ M := (norm_nonneg _).trans (hcM 0 0)
  have n₀ : M₀ ≤ L := by dsimp only [L]; linarith only [hM, hM₁, hM₂]
  have n₁ : M₁ ≤ L := by dsimp only [L]; linarith only [hM, hM₀, hM₂]
  have n₂ : M₂ ≤ L := by dsimp only [L]; linarith only [hM, hM₁, hM₀]
  have n₃ : M ≤ L := by dsimp only [L]; linarith only [hM₀, hM₁, hM₂]
  have hd := (s₀ hA).1.mono n₀
  have hl := (s₀ hA).2.1.mono n₀
  have hq₁ := (s₀ hA).2.2.1.mono n₀
  have hr₁ := (s₀ hA).2.2.2.2.1.mono n₀
  have hq₂ := (s₁ hA).2.2.2.1.mono n₁
  have hr₂ := (s₁ hA).2.2.2.2.2.mono n₁
  have hπ : VanishCloseLowActualSymbol K y₀ 1 L (vanishCloseLowActualPhase ζ A H θ) :=
    (s₂ hA).2.2.1.mono n₂
  obtain ⟨⟨E₁, hE₁⟩, E₂, hE₂⟩ := exists_rate_symbol (s := lowSheetSign i) hl hcm
    (fun i t ↦ (hcM i t).trans n₃) hπ hq₁ hq₂ hr₁ hr₂
  have op {j r r' M : ℝ} {s : Sym} {u : FT → ℂ} {C : ℝ} (hs : VanishCloseLowActualSymbol K y₀ j M s)
      (hu : Le r' u C) (hr : r' = r + j) (hrr : |r| + |r'| ≤ 8) : ∃ C', Le r (Op y₀ s u) C' := by
    obtain ⟨D, -, hD⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := j) (r := r) (r' := r') hs.nonneg
      hr hrr
    exact ⟨_, hD hs hu⟩
  obtain ⟨a₁, h₁⟩ := op (r := 1) (r' := 2) hq₁ (hU.of_le (by norm_num)) (by norm_num) (by norm_num)
  obtain ⟨a₂, h₂⟩ := op (r := 1) (r' := 1) hq₂ (hV.of_le (by norm_num)) (by norm_num) (by norm_num)
  have hY := h₁.add h₂
  have hG : VanishCloseLowActualSymbol K y₀ 1 (L + ‖(lowSheetSign i : ℂ)‖ * L) fun t y ξ ↦
      vanishCloseLowActualDrift b t y ξ - lowSheetSign i * vanishCloseLowActualPhase ζ A H θ t y ξ := by
    have h₃ := hd.add (hπ.const_mul (c := fun _ ↦ -(lowSheetSign i : ℂ)) measurable_const
      fun _ ↦ le_rfl)
    rw [norm_neg] at h₃
    refine (congrArg (VanishCloseLowActualSymbol K y₀ 1 _) (funext fun t ↦ funext fun y ↦
      funext fun ξ ↦ ?_)).mp h₃
    ring
  obtain ⟨a₃, h₃⟩ := op (r := 0) (r' := 1) hG hY (by norm_num) (by norm_num)
  obtain ⟨a₄, h₄⟩ := op (r := 0) (r' := 3) hE₁ hU (by norm_num) (by norm_num)
  obtain ⟨a₅, h₅⟩ := op (r := 0) (r' := 1) hq₁ (hU'.of_le (by norm_num)) (by norm_num) (by norm_num)
  obtain ⟨a₆, h₆⟩ := op (r := 0) (r' := 3) hE₂ hV (by norm_num) (by norm_num)
  obtain ⟨a₇, h₇⟩ := op (r := 0) (r' := 0) hq₂ (hV'.of_le (by norm_num)) (by norm_num) (by norm_num)
  have hF := ((h₄.add h₅).add (h₆.add h₇)).add (h₃.mul (measurable_const (a := Complex.I)) zero_le_one
    fun x _ ↦ Complex.norm_I.le)
  exact ⟨_, hY.mono (le_add_of_nonneg_right hF.nonneg), hF.mono (le_add_of_nonneg_left hY.nonneg)⟩

end VanishCloseLowActualData

end NLW
