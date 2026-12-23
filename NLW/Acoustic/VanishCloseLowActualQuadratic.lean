module

public import NLW.Acoustic.VanishCloseLowActualAdjoint
public import NLW.Acoustic.VanishCloseLowCopyMass
public import NLW.Scalar.WeylLpExtraction

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic forms of the low operators

Step 2 of the proof of Lemma 8.11: the reconstruction of the position component by the row `(g, k ℓ)
Ψ₀` is quadratic in the two low fields. The product of the symbols of the factors is the symbol of
the quadratic form up to a term which is small when the field is small in the weight of order minus
one, and the four polarizations recover the sesquilinear forms.

* `exists_lowActual_quadratic_le`: the symbol of a quadratic form.
* `sum_vanishCloseLowCross_inner`: the sesquilinear forms from the polarizations.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

section Quadratic

variable {K : Set Space} {y₀ : Space}

/-- Step 2 of the proof of Lemma 8.11. For symbols of order zero with common bounds and fields which
are bounded in `L²` and small in the weight of order minus one, the quadratic form of `a` in the
fields `Op(p) u`, `Op(q) v` is the form with the symbol `a p q̄` in `u`, `v`, up to a small term. -/
theorem exists_lowActual_quadratic_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a p q : Sym} {u v : FT → ℂ} {N ε : ℝ},
      VanishCloseLowActualSymbol K y₀ 0 M a → VanishCloseLowActualSymbol K y₀ 0 M p →
      VanishCloseLowActualSymbol K y₀ 0 M q → VanishCloseLowActualBounded u →
      Le 0 u N → Le (-1) u ε → Le 0 v N →
      ‖⟪Op y₀ a (Op y₀ p u), Op y₀ q v⟫ₗ -
        ⟪Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ * conj (q t y ξ)) u, v⟫ₗ‖ ≤ C * (ε * N) := by
  let M' := max M (2 ^ 14 * (M * M))
  have hMM : M ≤ M' := le_max_left _ _
  have hM' : 0 ≤ M' := hM.trans hMM
  obtain ⟨C₀, hC₀, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM'
    (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, hcomp⟩ := exists_lowActual_symbol_comp_bounded_le hK hy₀ (j := 0) (k := 0)
    (r := 0) (r' := -1) hM' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₀ * C₁ + C₁, by positivity, fun {a p q u v N ε} ha hp hq hub hu hu₁ hv ↦ ?_⟩
  have ha' := ha.mono hMM
  have hp' := hp.mono hMM
  have hq' := (hq.conj_symbol).mono hMM
  have hap : VanishCloseLowActualSymbol K y₀ 0 M' fun t y ξ ↦ a t y ξ * p t y ξ := by
    have h := ha.mul hp
    rw [add_zero] at h
    exact h.mono (le_max_right _ _)
  have hpu := hop hp' hu
  have hapu := hop ha' hpu
  have h₁ : ⟪Op y₀ a (Op y₀ p u), Op y₀ q v⟫ₗ =
      ⟪Op y₀ (fun t y ξ ↦ conj (q t y ξ)) (Op y₀ a (Op y₀ p u)), v⟫ₗ := by
    have h := hq.conj_symbol.inner_op hK hy₀ hapu hv
    simp only [Complex.conj_conj] at h
    exact h.symm
  have e₁ := hcomp ha' hp' hub hu₁
  have e₂ := hcomp hq' hap hub hu₁
  have e₁' := hop hq' e₁
  have hb₁ := (ha.op_bounded hK hy₀ le_rfl (hp.op_bounded hK hy₀ le_rfl hub))
  have hb₂ := hap.op_bounded hK hy₀ le_rfl hub
  have hsplit (x : FT) : Op y₀ (fun t y ξ ↦ conj (q t y ξ)) (Op y₀ a (Op y₀ p u)) x =
      Op y₀ (fun t y ξ ↦ conj (q t y ξ)) (fun x ↦ Op y₀ a (Op y₀ p u) x -
        Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ) u x) x +
      Op y₀ (fun t y ξ ↦ conj (q t y ξ)) (Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ) u) x := by
    have hd : VanishCloseLowActualBounded fun x ↦ Op y₀ a (Op y₀ p u) x -
        Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ) u x := by
      have h := hb₁.add (hb₂.smul (c := fun _ ↦ (-1 : ℂ)) measurable_const)
      refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp h
      ring
    rw [← hq'.op_add hK hy₀ (by norm_num) hd hb₂]
    refine congrArg (Op y₀ (fun t y ξ ↦ conj (q t y ξ)) · x) (funext fun x ↦ ?_)
    exact (sub_add_cancel _ _).symm
  have hs : (fun x ↦ Op y₀ (fun t y ξ ↦ conj (q t y ξ)) (Op y₀ a (Op y₀ p u)) x -
      Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ * conj (q t y ξ)) u x) = fun x ↦
      Op y₀ (fun t y ξ ↦ conj (q t y ξ)) (fun x ↦ Op y₀ a (Op y₀ p u) x -
        Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ) u x) x +
      (Op y₀ (fun t y ξ ↦ conj (q t y ξ)) (Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ) u) x -
        Op y₀ (fun t y ξ ↦ conj (q t y ξ) * (a t y ξ * p t y ξ)) u x) := by
    funext x
    rw [hsplit]
    simp only [mul_comm (conj _)]
    ring
  have htot := e₁'.add e₂
  rw [← hs] at htot
  have hfin : Le 0 (Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ * conj (q t y ξ)) u)
      (C₀ * (C₀ * (C₀ * N)) + (C₀ * (C₁ * ε) + C₁ * ε)) := by
    refine ((hop hq' hapu).sub htot).congr ?_ (.of_forall fun x ↦ sub_sub_cancel _ _)
    exact ((hap.mul hq.conj_symbol).op_bounded hK hy₀ (by norm_num) hub).measurable
  have hv' : Le (-0) v N := by rwa [neg_zero]
  rw [h₁, ← vanishCloseLowActualInner_sub_left (hop hq' hapu) hfin hv']
  refine (norm_vanishCloseLowActualInner_le htot hv').trans (le_of_eq ?_)
  ring

end Quadratic

section Polarization

variable {K : Set Space} {y₀ : Space} {M N N' : ℝ} {s : Sym} {u v : FT → ℂ}

private theorem expand (hs : VanishCloseLowActualSymbol K y₀ 0 M s) (hK : IsCompact K)
    (hy₀ : y₀ ∉ K) (hub : VanishCloseLowActualBounded u) (hvb : VanishCloseLowActualBounded v)
    (hu : Le 0 u N) (hv : Le 0 v N') (c : ℂ) :
    ⟪Op y₀ s (fun x ↦ u x + c * v x), fun x ↦ u x + c * v x⟫ₗ =
      ⟪Op y₀ s u, u⟫ₗ + c * ⟪Op y₀ s v, u⟫ₗ + conj c * ⟪Op y₀ s u, v⟫ₗ +
        c * conj c * ⟪Op y₀ s v, v⟫ₗ := by
  obtain ⟨C₀, hC₀, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hs.nonneg
    (by norm_num) (by norm_num)
  have hop' (x : FT) : Op y₀ s (fun x ↦ u x + c * v x) x = Op y₀ s u x + c * Op y₀ s v x := by
    rw [hs.op_add hK hy₀ (by norm_num) hub (hvb.smul (c := fun _ ↦ c) measurable_const)]
    exact congrArg (Op y₀ s u x + ·) (op_smul y₀ s (fun _ ↦ c) v x)
  have hi {f g : FT → ℂ} {F G : ℝ} (hf : Le 0 f F) (hg : Le 0 g G) :
      Integrable (fun x ↦ f x * conj (g x)) (Measure.prod (volume : Measure ℝ) volume) :=
    integrable_vanishCloseLowActualInner hf (by rwa [neg_zero])
  have h₁ := hi (hop hs hu) hu
  have h₂ := (hi (hop hs hv) hu).const_mul c
  have h₃ := (hi (hop hs hu) hv).const_mul (conj c)
  have h₄ := (hi (hop hs hv) hv).const_mul (c * conj c)
  have he : ⟪Op y₀ s (fun x ↦ u x + c * v x), fun x ↦ u x + c * v x⟫ₗ =
      ∫ x, (Op y₀ s u x * conj (u x) + c * (Op y₀ s v x * conj (u x)) +
        conj c * (Op y₀ s u x * conj (v x)) + c * conj c * (Op y₀ s v x * conj (v x)))
          ∂(Measure.prod (volume : Measure ℝ) volume) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hop', map_add, map_mul]
    ring
  rw [he]
  have e₁ := integral_add ((h₁.add h₂).add h₃) h₄
  have e₂ := integral_add (h₁.add h₂) h₃
  have e₃ := integral_add h₁ h₂
  simp only [Pi.add_apply] at e₁ e₂
  rw [e₁, e₂, e₃, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- The four polarizations of two fields recover the sesquilinear forms of an operator of order
zero. -/
theorem sum_vanishCloseLowCross_inner (hs : VanishCloseLowActualSymbol K y₀ 0 M s) (hK : IsCompact K)
    (hy₀ : y₀ ∉ K) (hub : VanishCloseLowActualBounded u) (hvb : VanishCloseLowActualBounded v)
    (hu : Le 0 u N) (hv : Le 0 v N') :
    ∑ j, vanishCloseLowCross j *
        ⟪Op y₀ s (weylLpPolarization u v j), weylLpPolarization u v j⟫ₗ = ⟪Op y₀ s u, v⟫ₗ ∧
      ∑ j, conj (vanishCloseLowCross j) *
        ⟪Op y₀ s (weylLpPolarization u v j), weylLpPolarization u v j⟫ₗ = ⟪Op y₀ s v, u⟫ₗ := by
  have h₂ := expand hs hK hy₀ hub hvb hu hv 1
  have h₃ := expand hs hK hy₀ hub hvb hu hv (-Complex.I)
  simp only [one_mul, map_one] at h₂
  have e₂ : weylLpPolarization u v 2 = fun x ↦ u x + v x := rfl
  have e₃ : weylLpPolarization u v 3 = fun x ↦ u x + -Complex.I * v x := rfl
  have e₀ : weylLpPolarization u v 0 = u := rfl
  have e₁ : weylLpPolarization u v 1 = v := rfl
  constructor <;>
  · simp only [Fin.sum_univ_four, e₀, e₁, e₂, e₃, h₂, h₃]
    simp [vanishCloseLowCross, Complex.conj_ofNat]
    ring_nf
    simp only [Complex.I_sq]
    ring

end Polarization

end NLW
