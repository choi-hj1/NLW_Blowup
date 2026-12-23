module

public import NLW.Oscillator.SmallSmooth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Small-frequency Hill transfer conjugacy

Undoing the translation and scaling change of coordinates intertwines the two
evolutions. Over the period of the potential, the change of coordinates
reverses sign, and its positive determinant preserves the sign of the current.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem hasDerivAt_mul_matrix₂ {F G : ℝ → Mat₂} {F' G' : Mat₂} {t : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s => F s * G s) (F' * G t + F t * G') t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hFi l := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF i) l
  have hGj l := hasDerivAt_pi.mp (hasDerivAt_pi.mp hG l) j
  simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
  exact (((hFi 0).mul (hGj 0)).add ((hFi 1).mul (hGj 1))).congr_deriv (by ac_rfl)

/-- The actual Hill potential is periodic across any antiperiod of the odd-power oscillator. -/
theorem oscillator_hill_potential_periodic_of_antiperiodic {P : ℝ → ℝ} {p : ℕ}
    {L : ℝ} (hodd : Odd p) (hL : Function.Antiperiodic P L) :
    Function.Periodic (fun t => (p : ℝ) * P t ^ (p - 1)) L := by
  have heven : Even (p - 1) := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by rw [hm, Nat.add_sub_cancel, two_mul]⟩
  intro t
  change (p : ℝ) * P (t + L) ^ (p - 1) = (p : ℝ) * P t ^ (p - 1)
  rw [hL t, heven.neg_pow]

/-- The translation and scaling change of basis inherits the oscillator's antiperiod. -/
theorem small_hill_change_antiperiodic {P g : ℝ → ℝ} {α k L : ℝ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : Differentiable ℝ g)
    (hL : Function.Antiperiodic P L) :
    Function.Antiperiodic (smallHillChange P g α k) L := by
  have hgL := antiperiodic_of_hasDerivAt hP hL
  have hdL := antiperiodic_of_hasDerivAt (fun t => (hg t).hasDerivAt) hgL
  intro t
  rw [smallHillChange, smallHillChange, hL t, hgL t, hdL t]
  apply Matrix.ext
  simp only [Fin.forall_fin_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_neg, neg_div, and_self]

private theorem hill_energy_pos_at_zero {P g : ℝ → ℝ} {p : ℕ}
    (hp : 1 < p) (hodd : Odd p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (h₀ : P 0 ≠ 0 ∨ g 0 ≠ 0) :
    0 < (1 + oscillatorAlpha p) * oscillatorEnergy p (P 0) (g 0) := by
  rw [← oscillator_wronskian_eq_energy hp (hP 0) (hg 0)]
  exact oscillator_wronskian_pos hp hodd hP hg h₀ 0

/-- Undoing the small-frequency change intertwines evolution from zero to any time. -/
theorem small_hill_transfer_intertwine {P g : ℝ → ℝ} {p : ℕ} {k : ℝ}
    (hp : 1 < p) (hodd : Odd p) (hk : 0 < k)
    (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ g 0 ≠ 0) (t : ℝ) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
    let hV : Continuous (fun s => (p : ℝ) * P s ^ (p - 1)) :=
      continuous_const.mul (hPc.pow _)
    let E := (1 + oscillatorAlpha p) * oscillatorEnergy p (P 0) (g 0)
    let S := smallHillChange P g (oscillatorAlpha p) k
    normalizedHillTransfer k hV 0 t * S 0 =
      S t * smallHillTransfer hPc hgc (oscillatorAlpha p) E k t := by
  intro hPc hgc hV E S
  let M := smallHillTransfer hPc hgc (oscillatorAlpha p) E k
  let F := normalizedHillTransfer k hV 0
  have henergy (s : ℝ) :
      (1 + oscillatorAlpha p) * g s ^ 2 + oscillatorAlpha p * P s ^ (p + 1) = E := by
    rw [← oscillator_wronskian_eq_hill_energy (hP s) (hg s),
      oscillator_wronskian_eq_energy hp (hP s) (hg s), oscillatorEnergy_conserved hP hg 0 s]
  have hE : 0 < E := hill_energy_pos_at_zero hp hodd hP hg h₀
  have hprod (s : ℝ) :
      HasDerivAt (fun r => (F r)⁻¹ * (S r * M r)) 0 s := by
    let A := scaledHillGenerator k ((p : ℝ) * P s ^ (p - 1))
    let B := smallHillGenerator P g (oscillatorAlpha p) E k s
    have hS : HasDerivAt S (A * S s - S s * B) s :=
      hasDerivAt_smallHillChange hp hk.ne' hE.ne' (hP s) hg (henergy s)
    have hM : HasDerivAt M (B * M s) s :=
      hasDerivAt_smallHillTransfer hPc hgc (oscillatorAlpha p) E k s
    have hinner : HasDerivAt (fun r => S r * M r) (A * (S s * M s)) s := by
      refine (hasDerivAt_mul_matrix₂ hS hM).congr_deriv ?_
      rw [sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, sub_add_cancel]
    have hF : HasDerivAt (fun r => (F r)⁻¹) (-((F s)⁻¹ * A)) s :=
      hasDerivAt_inv_normalizedHillTransfer hV hk.ne' s
    refine (hasDerivAt_mul_matrix₂ hF hinner).congr_deriv ?_
    rw [neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hconst : (F t)⁻¹ * (S t * M t) = S 0 := by
    have h := is_const_of_deriv_eq_zero (fun s => (hprod s).differentiableAt)
      (fun s => (hprod s).deriv) t 0
    simpa only [F, M, normalized_hill_transfer_initial hV hk.ne', inv_one,
      smallHillTransfer_initial, Matrix.mul_one, Matrix.one_mul] using h
  have hinv : F t * (F t)⁻¹ = 1 := by
    change normalizedHillTransfer k hV 0 t * (normalizedHillTransfer k hV 0 t)⁻¹ = 1
    rw [inv_normalized_hill_transfer hV hk.ne', normalized_hill_transfer_mul hV hk.ne',
      normalized_hill_transfer_initial hV hk.ne']
  change F t * S 0 = S t * M t
  rw [← hconst, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- Across the oscillator's antiperiod, the actual transfer is intertwined with
the negative of the small-frequency transfer. -/
theorem small_hill_transfer_antiperiod_intertwine {P g : ℝ → ℝ} {p : ℕ} {k L : ℝ}
    (hp : 1 < p) (hodd : Odd p) (hk : 0 < k)
    (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ g 0 ≠ 0) (hL : Function.Antiperiodic P L) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
    let hV : Continuous (fun s => (p : ℝ) * P s ^ (p - 1)) :=
      continuous_const.mul (hPc.pow _)
    let E := (1 + oscillatorAlpha p) * oscillatorEnergy p (P 0) (g 0)
    let S := smallHillChange P g (oscillatorAlpha p) k
    normalizedHillTransfer k hV 0 L * S 0 =
      -(S 0 * smallHillTransfer hPc hgc (oscillatorAlpha p) E k L) := by
  intro hPc hgc hV E S
  have h := small_hill_transfer_intertwine hp hodd hk hP hg h₀ L
  change normalizedHillTransfer k hV 0 L * S 0 =
    S L * smallHillTransfer hPc hgc (oscillatorAlpha p) E k L at h
  have hSL := small_hill_change_antiperiodic (α := oscillatorAlpha p) (k := k)
    hP (fun t => (hg t).differentiableAt) hL 0
  change S (0 + L) = -S 0 at hSL
  rw [zero_add] at hSL
  rwa [hSL, neg_mul] at h

/-- The actual transfer over an antiperiod is the negative small-frequency transfer
conjugated by the initial change of basis. -/
theorem small_hill_transfer_antiperiod_conjugacy {P g : ℝ → ℝ} {p : ℕ} {k L : ℝ}
    (hp : 1 < p) (hodd : Odd p) (hk : 0 < k)
    (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ g 0 ≠ 0) (hL : Function.Antiperiodic P L) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
    let hV : Continuous (fun s => (p : ℝ) * P s ^ (p - 1)) :=
      continuous_const.mul (hPc.pow _)
    let E := (1 + oscillatorAlpha p) * oscillatorEnergy p (P 0) (g 0)
    let S₀ := smallHillChange P g (oscillatorAlpha p) k 0
    normalizedHillTransfer k hV 0 L =
      -(S₀ * smallHillTransfer hPc hgc (oscillatorAlpha p) E k L * S₀⁻¹) := by
  intro hPc hgc hV E S₀
  have hdet : IsUnit S₀.det := by
    apply isUnit_iff_ne_zero.mpr
    change (smallHillChange P g (oscillatorAlpha p) k 0).det ≠ 0
    rw [det_smallHillChange_eq_energy hp hk.ne' hP hg 0 0]
    exact (hill_energy_pos_at_zero hp hodd hP hg h₀).ne'
  let F := normalizedHillTransfer k hV 0 L
  have h : F * S₀ = -(S₀ * smallHillTransfer hPc hgc (oscillatorAlpha p) E k L) :=
    small_hill_transfer_antiperiod_intertwine hp hodd hk hP hg h₀ hL
  change F = _
  calc
    F = F * S₀ * S₀⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S₀ hdet, Matrix.mul_one]
    _ = _ := by rw [h, neg_mul]

/-- A small-transfer eigenvector of positive current gives an actual
period-transfer eigenvector of positive current with the opposite multiplier. -/
theorem small_hill_transfer_positive_current_eigenvector {P g : ℝ → ℝ} {p : ℕ}
    {k β : ℝ} (hp : 1 < p) (hodd : Odd p) (hk : 0 < k)
    (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ g 0 ≠ 0) (hπ : Function.Antiperiodic P Real.pi)
    (z : Fin 2 → ℂ) (hz : 0 < (star (z 0) * z 1).im) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
    let hV : Continuous (fun s => (p : ℝ) * P s ^ (p - 1)) :=
      continuous_const.mul (hPc.pow _)
    let E := (1 + oscillatorAlpha p) * oscillatorEnergy p (P 0) (g 0)
    let μ := Complex.exp ((↑(β * Real.pi) : ℂ) * Complex.I)
    let w := Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) k 0) *ᵥ z
    Complex.ofRealHom.mapMatrix (smallHillTransfer hPc hgc (oscillatorAlpha p) E k Real.pi) *ᵥ z =
      μ • z →
    Complex.ofRealHom.mapMatrix (normalizedHillTransfer k hV 0 Real.pi) *ᵥ w = (-μ) • w ∧
      0 < (star (w 0) * w 1).im := by
  intro hPc hgc hV E μ w heig
  let S := smallHillChange P g (oscillatorAlpha p) k 0
  let M := smallHillTransfer hPc hgc (oscillatorAlpha p) E k Real.pi
  let F := normalizedHillTransfer k hV 0 Real.pi
  have hreal : F * S = -(S * M) :=
    small_hill_transfer_antiperiod_intertwine hp hodd hk hP hg h₀ hπ
  have hc := congrArg Complex.ofRealHom.mapMatrix hreal
  rw [map_mul, map_neg, map_mul] at hc
  constructor
  · change Complex.ofRealHom.mapMatrix F *ᵥ (Complex.ofRealHom.mapMatrix S *ᵥ z) =
      (-μ) • (Complex.ofRealHom.mapMatrix S *ᵥ z)
    rw [Matrix.mulVec_mulVec, hc, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, heig,
      Matrix.mulVec_smul, neg_smul]
  · have hE : 0 < E := hill_energy_pos_at_zero hp hodd hP hg h₀
    rw [show (star (w 0) * w 1).im = E * (star (z 0) * z 1).im from
      smallHillChange_current hp hk.ne' hP hg 0 0 z]
    exact mul_pos hE hz

end NLW
