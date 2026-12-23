module

public import NLW.Acoustic.VanishCloseLowActualQuadratic
public import NLW.Acoustic.VanishCloseLowActualSigned
public import NLW.Acoustic.VanishCloseLowActualDecay

import all NLW.Acoustic.VanishCloseLowActualSystem
import all NLW.Acoustic.VanishCloseLowActualForcing
import NLW.Acoustic.VanishCloseLowActualCoordinate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The position component from the two low fields

(8.17): at low scaled frequencies the displacement is `w = g U + H ℓ V`, and the row `(g, k ℓ) Ψ₀`
recovers the position component `Op(λ) w` from the two fields `Y_±`. The symbols of the row are
localized in the band where the frame is not cut off.

* `exists_lowActual_reconstruction_le`: the reconstruction up to a small error.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

/-- The symbol `λ` of the root of the metric. -/
@[expose] def vanishCloseLowActualLength (A : ℝ → Space → Mat) : Sym :=
  fun t y ξ ↦ (vanishCloseLowActualRoot (A t y) ξ : ℂ)

variable {K : Set Space} {y₀ : Space} {κ D δ Λ M : ℝ}

private theorem op_pair {j k M M' : ℝ} {a b : Sym} {u v : FT → ℂ}
    (ha : VanishCloseLowActualSymbol K y₀ j M a) (hb : VanishCloseLowActualSymbol K y₀ k M' b)
    (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hj : |j| ≤ 4) (hk : |k| ≤ 4)
    (hu : VanishCloseLowActualDecay u) (hv : VanishCloseLowActualDecay v) :
    VanishCloseLowActualBounded (Op y₀ a u) ∧ VanishCloseLowActualBounded (Op y₀ b v) := by
  obtain ⟨_, _, hA⟩ := exists_lowActual_family hK hy₀ (j := j) ha.nonneg
  obtain ⟨_, _, hB⟩ := exists_lowActual_family hK hy₀ (j := k) hb.nonneg
  exact ⟨hu.op (hA _ ha) hj, hv.op (hB _ hb) hk⟩

/-- (8.17). Let the displacement `w` satisfy `m w = c₁ U + c₂ V` with the cutoff `m`, and let the
symbols `s i` of order zero satisfy `∑ s_i Φ_{i0} = c₁ a λ` and `∑ s_i Φ_{i1} = c₂ a λ`, where the
`Φ_{ij}` are the entries at the frequency `H λ` and `a m = a`. Then `∑ Op(s_i) Y_i` is `Op(a) Op(λ)
w` up to an error which is small in `L²`. The fields `U`, `w` are small in `L²` and `V` in the
weight of order minus one. -/
theorem exists_lowActual_reconstruction_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hM : 0 ≤ M) {Φ : Bool → Fin 2 → ℝ × ℝ → ℂ}
    (hΦ : ∀ i j, VanishCloseLowActualPeriodic Λ (Φ i j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {U V W : FT → ℂ} {m : ℝ → Space → ℂ} {s : Bool → Sym} {a : Sym} {c₁ c₂ : ℝ → ℂ} {ε : ℝ},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M (s i)) → VanishCloseLowActualSymbol K y₀ 0 M a →
      VanishCloseLowActualSymbol K y₀ 0 M (fun t _ ξ ↦ m t ξ) →
      (∀ t y ξ, a t y ξ * m t ξ = a t y ξ) → Measurable c₁ → Measurable c₂ →
      VanishCloseLowActualDecay U → VanishCloseLowActualDecay V → VanishCloseLowActualDecay W →
      Le 0 U ε → Le (-1) V ε → Le 0 W ε →
      (∀ x : FT, m x.1 x.2 * W x = c₁ x.1 * U x + c₂ x.1 * V x) →
      (∀ t y ξ, ∑ i, s i t y ξ * vanishCloseLowActualEntry₁ (Φ i 0) A H θ t y ξ =
        c₁ t * (a t y ξ * vanishCloseLowActualLength A t y ξ)) →
      (∀ t y ξ, ∑ i, s i t y ξ * vanishCloseLowActualEntry₂ (Φ i 1) A H θ t y ξ =
        c₂ t * (a t y ξ * vanishCloseLowActualLength A t y ξ)) →
      Le 0 (fun x ↦ Op y₀ (s true) (vanishCloseLowActualSigned y₀ (Φ true) A H θ U V) x +
          Op y₀ (s false) (vanishCloseLowActualSigned y₀ (Φ false) A H θ U V) x -
            Op y₀ a (Op y₀ (vanishCloseLowActualLength A) W) x) (C * ε) := by
  choose M₁ hM₁ hent using fun i : Bool ↦ exists_lowActual_symbols K y₀ D δ hκ (hΦ i 0)
  choose M₂ hM₂ hent' using fun i : Bool ↦ exists_lowActual_symbols K y₀ D δ hκ (hΦ i 1)
  obtain ⟨M₃, hM₃, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  let N₀ := M + M₁ true + M₁ false + M₂ true + M₂ false + M₃
  let N := N₀ + 2 ^ 14 * (M * M₃)
  have h1 := hM₁ true
  have h2 := hM₁ false
  have h3 := hM₂ true
  have h4 := hM₂ false
  have h5 : 0 ≤ 2 ^ 14 * (M * M₃) := by positivity
  have hN : 0 ≤ N := by dsimp only [N, N₀]; linarith only [hM, h1, h2, h3, h4, hM₃, h5]
  obtain ⟨C₁, hC₁, hc01⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := 1) (r := 0)
    (r' := 0) hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hc00⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := 0) (r := 0)
    (r' := -1) hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hc10⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 1) (k := 0) (r := 0)
    (r' := 0) hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2 * (C₁ + C₂) + C₃ + C₁, by positivity, fun {A A' b H θ U V W m s a c₁ c₂ ε} hA hs ha hm
    ham hc₁ hc₂ hUd hVd hWd hU hV hW hw hid₁ hid₂ ↦ ?_⟩
  have hMN : M ≤ N := by dsimp only [N, N₀]; linarith only [h1, h2, h3, h4, hM₃, h5]
  have hl : VanishCloseLowActualSymbol K y₀ 1 M₃ (vanishCloseLowActualLength A) :=
    hroot hA.metric hA.elliptic
  have hlN := hl.mono (show M₃ ≤ N by dsimp only [N, N₀]; linarith only [hM, h1, h2, h3, h4, h5])
  have he₁ (i : Bool) : VanishCloseLowActualSymbol K y₀ 1 N
      (vanishCloseLowActualEntry₁ (Φ i 0) A H θ) := (hent i hA).2.2.1.mono (by
    dsimp only [N, N₀]
    cases i <;> linarith only [hM, h1, h2, h3, h4, hM₃, h5])
  have he₂ (i : Bool) : VanishCloseLowActualSymbol K y₀ 0 N
      (vanishCloseLowActualEntry₂ (Φ i 1) A H θ) := (hent' i hA).2.2.2.1.mono (by
    dsimp only [N, N₀]
    cases i <;> linarith only [hM, h1, h2, h3, h4, hM₃, h5])
  have hsN (i : Bool) := (hs i).mono hMN
  have haN := ha.mono hMN
  have hal : VanishCloseLowActualSymbol K y₀ 1 N
      fun t y ξ ↦ a t y ξ * vanishCloseLowActualLength A t y ξ := by
    have h := ha.mul hl
    rw [zero_add] at h
    exact h.mono (by dsimp only [N, N₀]; linarith only [hM, h1, h2, h3, h4, hM₃])
  have hUb := hUd.bounded
  have hVb := hVd.bounded
  have h01 : |(1 : ℝ)| ≤ 4 := by norm_num
  have h00 : |(0 : ℝ)| ≤ 4 := by norm_num
  have h08 : |(0 : ℝ)| ≤ 8 := by norm_num
  have h18 : |(1 : ℝ)| ≤ 8 := by norm_num
  -- the operators of the products, for one sign
  have hone (i : Bool) (x : FT) : Op y₀ (s i) (vanishCloseLowActualSigned y₀ (Φ i) A H θ U V) x =
      Op y₀ (s i) (Op y₀ (vanishCloseLowActualEntry₁ (Φ i 0) A H θ) U) x +
        Op y₀ (s i) (Op y₀ (vanishCloseLowActualEntry₂ (Φ i 1) A H θ) V) x := by
    obtain ⟨b₁, b₂⟩ := op_pair (he₁ i) (he₂ i) hK hy₀ h01 h00 hUd hVd
    exact (hsN i).op_add hK hy₀ h08 b₁ b₂ x
  have e₁ (i : Bool) := hc01 (hsN i) (he₁ i) hUd hU
  have e₂ (i : Bool) := hc00 (hsN i) (he₂ i) hVd hV
  -- the sum of the product symbols
  have hs₁ (i : Bool) := (hs i).mul (he₁ i)
  have hs₂ (i : Bool) := (hs i).mul (he₂ i)
  have h011 : |(0 + 1 : ℝ)| ≤ 8 := by norm_num
  have h000 : |(0 + 0 : ℝ)| ≤ 8 := by norm_num
  have hsum₁ (x : FT) :
      Op y₀ (fun t y ξ ↦ s true t y ξ * vanishCloseLowActualEntry₁ (Φ true 0) A H θ t y ξ) U x +
        Op y₀ (fun t y ξ ↦ s false t y ξ * vanishCloseLowActualEntry₁ (Φ false 0) A H θ t y ξ) U x =
      c₁ x.1 * Op y₀ (fun t y ξ ↦ a t y ξ * vanishCloseLowActualLength A t y ξ) U x := by
    rw [← op_amp_smul, ← op_amp_add (hs₁ true) (hs₁ false) hK hy₀ h011 h011 hUb]
    refine congrArg (Op y₀ · U x) (funext fun t ↦ funext fun y ↦ funext fun ξ ↦ ?_)
    simpa only [Fintype.sum_bool] using hid₁ t y ξ
  have hsum₂ (x : FT) :
      Op y₀ (fun t y ξ ↦ s true t y ξ * vanishCloseLowActualEntry₂ (Φ true 1) A H θ t y ξ) V x +
        Op y₀ (fun t y ξ ↦ s false t y ξ * vanishCloseLowActualEntry₂ (Φ false 1) A H θ t y ξ) V x =
      c₂ x.1 * Op y₀ (fun t y ξ ↦ a t y ξ * vanishCloseLowActualLength A t y ξ) V x := by
    rw [← op_amp_smul, ← op_amp_add (hs₂ true) (hs₂ false) hK hy₀ h000 h000 hVb]
    refine congrArg (Op y₀ · V x) (funext fun t ↦ funext fun y ↦ funext fun ξ ↦ ?_)
    simpa only [Fintype.sum_bool] using hid₂ t y ξ
  -- the displacement
  have hmW (x : FT) : c₁ x.1 * Op y₀ (fun t y ξ ↦ a t y ξ * vanishCloseLowActualLength A t y ξ) U x +
      c₂ x.1 * Op y₀ (fun t y ξ ↦ a t y ξ * vanishCloseLowActualLength A t y ξ) V x =
      Op y₀ (fun t y ξ ↦ a t y ξ * vanishCloseLowActualLength A t y ξ)
        (Op y₀ (fun t _ ξ ↦ m t ξ) W) x := by
    have h : Op y₀ (fun t _ ξ ↦ m t ξ) W = fun x ↦ c₁ x.1 * U x + c₂ x.1 * V x :=
      funext fun x ↦ (vanishCloseLowActualSymbolOp_multiplier y₀ m W x).trans (hw x)
    rw [h, hal.op_add hK hy₀ h18 (hUb.smul hc₁) (hVb.smul hc₂), op_smul, op_smul]
  have e₃ := hc10 hal (hm.mono hMN) hWd hW
  have e₄ := hc01 haN hlN hWd hW
  have ham' : (fun t y ξ ↦ a t y ξ * vanishCloseLowActualLength A t y ξ * m t ξ : Sym) =
      fun t y ξ ↦ a t y ξ * vanishCloseLowActualLength A t y ξ := by
    funext t y ξ
    rw [mul_right_comm, ham]
  rw [ham'] at e₃
  have htot := ((((e₁ true).add (e₂ true)).add ((e₁ false).add (e₂ false))).add e₃).sub e₄
  refine (congrArg₂ (Le 0) (funext fun x ↦ ?_) ?_).mp htot
  · rw [hone, hone]
    linear_combination -(hsum₁ x) - hsum₂ x - hmW x
  · ring

end NLW
