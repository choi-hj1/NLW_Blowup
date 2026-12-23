module

public import NLW.Acoustic.VanishCloseLowActualBounds
public import NLW.Acoustic.VanishCloseLowActualPairing

import all NLW.Acoustic.VanishCloseLowActualSystem
import NLW.Acoustic.GraphJoinSignedComposition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rows of the actual low fields

Lemma 8.7 and Lemma 8.11. Along a sequence of pairs `(U, V)` which solve the two low equations with
vanishing errors, for metrics and drifts which depend on the member of the sequence, the signed
fields, that is the components of the pair in the frame `Ψ₀` of Lemma A.7, satisfy all conditions of
`VanishCloseLowActualRows`.

* `VanishCloseLowActualSequence`: the sequence of pairs with its metrics and drifts.
* `exists_vanishCloseLowActualRows`: the rows.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Le" => VanishCloseLowActualLe
local notation "Op" => vanishCloseLowActualSymbolOp

/-- A sequence of pairs `(U, V)` with the two low equations. The metric `A k`, its rate, the drift
`b k`, the scale and the fast angle depend on the member of the sequence, and the constants of the
geometry are common to all members. The errors, the weak norms and the scale are at most `ε k`, which
tends to zero. The fields are given at angular frequencies. -/
structure VanishCloseLowActualSequence (K : Set Space) (y₀ : Space) (κ D δ B Λ₀ : ℝ) (p : ℕ)
    (P g : ℝ → ℝ) (A A' : ℕ → ℝ → Space → Mat) (b : ℕ → ℝ → Space → Space) (H Θ : ℕ → ℝ → ℝ)
    (U V U' V' e₁ e₂ : ℕ → FT → ℂ) (ε R : ℕ → ℝ) : Prop where
  geometry : ∀ k, VanishCloseLowActualGeometry K y₀ κ D δ (A k) (A' k) (b k) (H k) (Θ k)
  pair : ∀ k, ∃ a₀, VanishCloseLowActualPair y₀ (A k) (b k)
    (vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g) (H k) (Θ k))
      a₀ (R k) (U k) (V k) (U' k) (V' k) (e₁ k) (e₂ k)
  size : ∀ k, VanishCloseLowActualSize B Λ₀ (ε k) (H k) (U k) (V k) (e₁ k) (e₂ k)
  tendsto : Tendsto ε atTop (𝓝 0)
  le_one : ∀ k, ε k ≤ 1
  radius_pos : ∀ k, 0 < R k

private theorem hermitian_of_real {y₀ : Space} {s : Space → Space → ℂ} {r : Space → Space → ℝ}
    (hs : ∀ y ξ, s y ξ = r y ξ) (z ξ : Space) :
    conj (vanishCloseLowActualAmp y₀ s (-z) ξ) = vanishCloseLowActualAmp y₀ s z ξ := by
  have h₁ : s y₀ = fun ξ ↦ (r y₀ ξ : ℂ) := funext (hs y₀)
  have h₂ : (fun y ξ ↦ s y ξ - s y₀ ξ) = fun y ξ ↦ ((r y ξ - r y₀ ξ : ℝ) : ℂ) := by
    funext y ξ
    rw [hs, hs, Complex.ofReal_sub]
  rw [vanishCloseLowActualAmp, h₁]
  have h₃ : (fun y ξ ↦ s y ξ - (r y₀ ξ : ℂ)) = fun y ξ ↦ ((r y ξ - r y₀ ξ : ℝ) : ℂ) := by
    funext y ξ
    rw [hs, Complex.ofReal_sub]
  rw [h₃]
  exact graph_join_real_symbol_hermitian (r y₀) (fun y ξ ↦ r y ξ - r y₀ ξ) z ξ

private theorem escape_of_le {u : ℕ → FT → ℂ} {C : ℝ} {ε : ℕ → ℝ} (h₀ : ∀ k, Le 0 (u k) C)
    (h₁ : ∀ k, Le (-1) (u k) (C * ε k)) (hε : Tendsto ε atTop (𝓝 0)) :
    free_of_bounded_frequencies MFT u := by
  have hw (v : FT → ℂ) : spatialFourierWeight 0 v = v := by
    funext x
    simp only [spatialFourierWeight, Real.rpow_zero, one_smul]
  refine ⟨fun k ↦ hw (u k) ▸ (h₀ k).memLp, ⟨C, fun k ↦ hw (u k) ▸ (h₀ k).le⟩, fun R ↦ ?_⟩
  have hlim : Tendsto (fun k ↦ |R| * (C * ε k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hε.const_mul C).const_mul |R|
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun k ↦ ?_) hlim
  have hS : MeasurableSet {p : FT | J p.2 ≤ R} := measurableSet_le
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) measurable_const
  have h := (h₁ k).of_norm_le (r' := 0) (v := {p : FT | J p.2 ≤ R}.indicator (u k))
    ((h₀ k).measurable.indicator hS) (abs_nonneg R) fun x ↦ by
      have hx := japaneseBracket_pos x.2
      rw [Real.rpow_zero, one_mul, Real.rpow_neg_one]
      by_cases hm : J x.2 ≤ R
      · rw [indicator_of_mem (show x ∈ {p : FT | J p.2 ≤ R} from hm), ← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        rw [← div_eq_mul_inv, one_le_div hx]
        exact hm.trans (le_abs_self R)
      · rw [indicator_of_notMem (show x ∉ {p : FT | J p.2 ≤ R} from hm), norm_zero]
        positivity
  exact hw ({p : FT | J p.2 ≤ R}.indicator (u k)) ▸ h.le

section Rows

variable {K : Set Space} {y₀ : Space} {κ D δ Λ Λ₀ C₀ : ℝ} {p : ℕ} {P g : ℝ → ℝ}
  {hP : Continuous P} {hg : Continuous g} {χ ζ : ℝ → ℝ} {A A' : ℕ → ℝ → Space → Mat}
  {b : ℕ → ℝ → Space → Space} {H Θ : ℕ → ℝ → ℝ} {U V U' V' e₁ e₂ : ℕ → FT → ℂ} {ε R : ℕ → ℝ}

local notation "Φ" => vanishCloseLowActualFrame p hP hg χ
local notation "cf" =>
  vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g)

/-- The generator of the signed field in terms of real symbols. -/
private theorem generator_real (i : Bool) (A : ℝ → Space → Mat) (b : ℝ → Space → Space)
    (H Θ : ℝ → ℝ) (t : ℝ) (y ξ : Space) : vanishCloseLowActualGenerator ζ i A b H Θ t y ξ =
      ((⟪b t y, ξ⟫_ℝ - lowSheetSign i *
        vanishCloseLowExponent ζ (H t) (vanishCloseLowActualRoot (A t y) ξ) : ℝ) : ℂ) := by
  rw [vanishCloseLowActualGenerator, vanishCloseLowActualPhase, vanishCloseLowActualEntry₁,
    vanishCloseLowActualDrift, vanishCloseLowExponent]
  push_cast
  ring

/-- The generators are symbols of order one, uniformly in the geometry. -/
private theorem exists_generator_symbol (K : Set Space) (y₀ : Space) (D δ : ℝ) (hκ : 0 < κ)
    (hC : VanishCloseLowActualCutoff p hP hg χ ζ Λ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H Θ : ℝ → ℝ},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H Θ → ∀ i,
      VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualGenerator ζ i A b H Θ) ∧
        VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualPhase ζ A H Θ) := by
  obtain ⟨M, hM, h⟩ := exists_lowActual_symbols K y₀ D δ hκ hC.periodic_quotient
  refine ⟨2 * M, by positivity, fun {A A' b H Θ} hA i ↦ ⟨?_, (h hA).2.2.1.mono (by linarith)⟩⟩
  have hs : ‖-((lowSheetSign i : ℝ) : ℂ)‖ ≤ 1 := by cases i <;> simp [lowSheetSign]
  have h₁ := (h hA).1.add ((h hA).2.2.1.const_mul (c := fun _ ↦ -((lowSheetSign i : ℝ) : ℂ))
    measurable_const fun _ ↦ hs)
  have he : vanishCloseLowActualGenerator ζ i A b H Θ = fun t y ξ ↦
      vanishCloseLowActualDrift b t y ξ +
        -((lowSheetSign i : ℝ) : ℂ) * vanishCloseLowActualEntry₁ (fun x ↦ (ζ x.2 : ℂ)) A H Θ t y ξ := by
    funext t y ξ
    rw [vanishCloseLowActualGenerator, vanishCloseLowActualPhase]
    ring
  rw [he]
  exact h₁.mono (by linarith)

/-- The symbol of the difference of the two generators. -/
private theorem symbol_generator_sub {A : ℝ → Space → Mat} {b : ℝ → Space → Space} {H Θ : ℝ → ℝ}
    {M : ℝ} (hK : IsCompact K)
    (h : ∀ i, VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualGenerator ζ i A b H Θ))
    (hπ : VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualPhase ζ A H Θ)) (i j : Bool)
    (t : ℝ) (x ξ : Space) :
    weylShiftSymbol ν₀ (fun z ξ ↦
      vanishCloseLowActualAmp y₀ (vanishCloseLowActualGenerator ζ j A b H Θ t) z ξ -
        vanishCloseLowActualAmp y₀ (vanishCloseLowActualGenerator ζ i A b H Θ t) z ξ) x ξ =
      (((lowSheetSign i - lowSheetSign j) *
        vanishCloseLowExponent ζ (H t) (vanishCloseLowActualRoot (A t x) ξ) : ℝ) : ℂ) := by
  let σ : ℂ := ((lowSheetSign i - lowSheetSign j : ℝ) : ℂ)
  have hd := hπ.const_mul (c := fun _ ↦ σ) measurable_const fun _ ↦ le_rfl
  have he : vanishCloseLowActualGenerator ζ j A b H Θ = fun t y ξ ↦
      vanishCloseLowActualGenerator ζ i A b H Θ t y ξ +
        σ * vanishCloseLowActualPhase ζ A H Θ t y ξ := by
    funext t y ξ
    simp only [vanishCloseLowActualGenerator, σ]
    push_cast
    ring
  have h₁ : (fun z ξ ↦ vanishCloseLowActualAmp y₀ (vanishCloseLowActualGenerator ζ j A b H Θ t) z ξ -
      vanishCloseLowActualAmp y₀ (vanishCloseLowActualGenerator ζ i A b H Θ t) z ξ) =
      vanishCloseLowActualAmp y₀ (fun y ξ ↦ σ * vanishCloseLowActualPhase ζ A H Θ t y ξ) := by
    funext z ξ
    rw [he, vanishCloseLowActualAmp_add (h i) hd hK, add_sub_cancel_left]
  rw [h₁, hd.symbol hK, vanishCloseLowActualPhase, vanishCloseLowActualEntry₁,
    vanishCloseLowExponent]
  simp only [σ]
  push_cast
  ring

/-- Section 8.8, Lemma 8.11. The signed fields of a sequence of pairs `(U, V)` satisfy the signed
rows, with generators, forcings and constants which are uniform along the sequence. The metric and
the drift of the rows depend on the member of the sequence; the frozen metric `B` only enters
through the class of the tests. -/
theorem exists_vanishCloseLowActualRows {outer c N : ℝ} (ho : 0 < outer) (hc : 0 < c)
    (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC : VanishCloseLowActualCutoff p hP hg χ ζ Λ)
    (Q : VanishCloseLowActualSequence K y₀ κ D δ C₀ Λ₀ p P g A A' b H Θ U V U' V' e₁ e₂ ε R) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (B : Metric₃) {phase : ℕ → ℝ → WeylPhaseAmbient} {θ : ℕ → ℝ → Circle},
      VanishCloseLowScales δ phase H θ →
      Nonempty (VanishCloseLowActualRows ho c B phase H θ A ζ
        (fun j k t ↦ vanishCloseLowActualAmp y₀
          (vanishCloseLowActualGenerator ζ j (A k) (b k) (H k) (Θ k) t))
        (fun j k ↦ vanishCloseLowActualSigned y₀ (Φ j) (A k) (H k) (Θ k) (U k) (V k))
        (fun j k ↦ vanishCloseLowActualRowForcing y₀ δ (cf (H k) (Θ k)) j (Φ j) ζ (A k) (A' k)
          (b k) (H k) (Θ k) (U k) (V k) (U' k) (V' k)) E R) := by
  obtain ⟨M, _, hM, -, heq⟩ := VanishCloseLowActualPair.exists_equations (K := K) (y₀ := y₀)
    (D := D) (δ := δ) (p := p) hP hg hN hκ hC₀ hΛ₀
  obtain ⟨C₁, hC₁, hle⟩ := exists_lowActual_signed_le (D := D) (δ := δ) hK hy₀ hN hκ hC₀ hΛ₀ hC
  obtain ⟨M', hM', hgen⟩ := exists_generator_symbol K y₀ D δ hκ hC
  obtain ⟨E, hE, hfam⟩ := exists_lowActual_family hK hy₀ (j := 1) hM'
  have hG (j : Bool) (k : ℕ) := (hgen (Q.geometry k) j).1
  have hF (j : Bool) (k : ℕ) := hfam _ (hG j k)
  choose a₀ hpair using Q.pair
  have hb (k : ℕ) := hle (Q.le_one k) (Q.geometry k) (hpair k) (Q.size k)
  have hcoef (k : ℕ) := heq (Q.le_one k) (Q.geometry k) (hpair k) (Q.size k)
  have hd (j : Bool) (k : ℕ) (t : ℝ) (ξ : Space) := (hpair k).hasDerivAt_signed (Q.geometry k)
    hK hy₀ hκ hC j (hcoef k).1 (hcoef k).2.1 t ξ
  have hε : Tendsto (fun k ↦ C₁ * ε k) atTop (𝓝 0) := by
    simpa only [mul_zero] using Q.tendsto.const_mul C₁
  refine ⟨E, hE, fun B {phase θ} hS ↦ ⟨?_⟩⟩
  exact
    { bound := fun j k t ↦ ((hF j k).bound t).choose
      bound_le := fun j k t ↦ ((hF j k).bound t).choose_spec
      real := fun j k t z ξ ↦ hermitian_of_real (generator_real j (A k) (b k) (H k) (Θ k) t) z ξ
      measurable_generator := fun j k ↦ (hF j k).measurable
      symbol := fun i j k t x ξ _ ↦ symbol_generator_sub hK (fun i ↦ hG i k)
        (hgen (Q.geometry k) j).2 i j t x ξ
      radius_pos := Q.radius_pos
      eq_zero := fun j k t ht ξ ↦ by
        have h₁ : t ≤ a₀ k ∨ R k ≤ t := by
          by_contra hcon
          push Not at hcon
          exact ht ⟨by linarith only [hcon.1, (hpair k).start_pos, Q.radius_pos k], hcon.2⟩
        exact vanishCloseLowActualSigned_eq_zero ((hpair k).eq_zero₁ t h₁) ((hpair k).eq_zero₂ t h₁) ξ
      forward := fun j k t ht ξ ↦ by
        have h₁ : t ≤ a₀ k ∨ R k ≤ t := .inl (ht.le.trans (hpair k).start_pos.le)
        exact vanishCloseLowActualSigned_eq_zero ((hpair k).eq_zero₁ t h₁) ((hpair k).eq_zero₂ t h₁) ξ
      escape := fun j ↦ escape_of_le (fun k ↦ (hb k j).1) (fun k ↦ (hb k j).2.1) Q.tendsto
      measurable_field := fun j k ↦ (hb k j).1.measurable
      measurable_forcing := fun j k ↦ (hb k j).2.2.measurable
      memLp_forcing := fun j k ↦ by
        refine (hb k j).2.2.memLp.congr_norm (((lipschitzWith_japaneseBracket (E :=
          Space)).continuous.measurable.comp measurable_snd).inv.smul
            (hb k j).2.2.measurable).aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [spatialFourierWeight, Real.rpow_neg_one]
      differentiable := fun j k ξ t ↦ (hd j k t ξ).differentiableAt
      row := fun j k t ↦ .of_forall fun ξ ↦ (hd j k t ξ).deriv
      tendsto_forcing := fun u₁ _ ↦ ⟨1, one_pos, fun B' hB' hEll _ i j n f hf _ ↦
        ⟨(tendsto_vanishCloseLowActualForcing ho hc hB' hEll hS hf n hε (fun k ↦ (hb k j).1)
          fun k ↦ (hb k i).2.2).1,
        (tendsto_vanishCloseLowActualForcing ho hc hB' hEll hS hf n hε (fun k ↦ (hb k i).1)
          fun k ↦ (hb k j).2.2).2⟩⟩ }

end Rows

end NLW
