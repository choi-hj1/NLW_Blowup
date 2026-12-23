module

public import NLW.Acoustic.JoinedLinearSeedTrial
import all NLW.Acoustic.JoinedLinearSeedTrial
import NLW.Angular.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The solver of the seed for every small radius of the trial ball

The contraction in the proof of Proposition 6.1. The thresholds for the angular construction depend
only on the linear theory. The exponent `Br` of the radius of the trial ball may be any number above
a threshold `Br₀`, so it can be chosen after the accuracies of the comparisons, and the source is
then at most `ε ^ (Br + c + 1)`.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))

/-- The velocity of the torus of an angular construction has components at most one. -/
theorem finalAssembly_velocity_le (N : ℕ) : |((2 * Real.pi)⁻¹ • angularTime N).1| ≤ 1 ∧
    |((2 * Real.pi)⁻¹ • angularTime N).2| ≤ 1 := by
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hpi₁ : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have h₂ : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hN : (1 : ℝ) / (10 * N) ≤ 1 / 10 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num
    · have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hN₀ : (0 : ℝ) ≤ 1 / (10 * N) := by positivity
  have h₃ : √2 / (10 * N) = √2 * (1 / (10 * N)) := by ring
  have h₄ : √2 * (1 / (10 * (N : ℝ))) ≤ 2 * (1 / 10) := mul_le_mul h₂ hN hN₀ (by norm_num)
  constructor
  · change |(2 * Real.pi)⁻¹ * (1 / (10 * (N : ℝ)))| ≤ 1
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hpi₁ (hN.trans (by norm_num : (1 : ℝ) / 10 ≤ 1)) hN₀ zero_le_one).trans_eq (one_mul 1)
  · change |(2 * Real.pi)⁻¹ * (√2 / (10 * (N : ℝ)))| ≤ 1
    rw [abs_of_nonneg (by positivity), h₃]
    exact (mul_le_mul hpi₁ (h₄.trans (by norm_num : (2 : ℝ) * (1 / 10) ≤ 1)) (by positivity)
      zero_le_one).trans_eq (one_mul 1)

/-- A coefficient in a wave class of one order is in the class of every lower order. -/
theorem JoinedParams.IsWave.finalAssembly_of_le {q : JoinedParams} {N m M : ℕ} {cW : ℝ}
    {w : JoinedWaveClass N} {P₁ : Smooth} (h : q.IsWave m cW w P₁) (hM : M ≤ m) :
    q.IsWave M cW w P₁ :=
  { velocity := h.velocity
    periodic := h.periodic
    large := ⟨h.large.support, fun a i hi ↦ h.large.bound a i (hi.trans (Nat.succ_le_succ hM))⟩
    waves := h.waves }

open JoinedParams in
/-- The contraction in the proof of Proposition 6.1, in the order of the parameters of Proposition
5.3. Let `32 ≤ mid ≤ m`. The hypothesis on the linear theory is `SeedLinearTheory`, and `c'` is the
exponent of the bounds of the trial operators. There are exponents `c`, `Br₀` and thresholds for
`N₀` and `N`, which depend on `m, mid, cW, c'` only, with `c' < Br₀`, such that the following holds
for every `Br ≥ Br₀` and all small `ε`. If the operators of the trial fields satisfy
`SeedTrialBounds` in the trial ball of radius `r = ε ^ Br` with the size and the Lipschitz constants
`ε ^ (-c') r`, and the source is at most `ε ^ (Br + c + 1)`, the hypotheses `SeedTheory` of the
solver hold for some positive bound of the damping. In particular the thresholds do not depend on
`Br`. -/
theorem exists_eventually_finalAssembly_seedTheory {m mid : ℕ} (h₃₂ : 32 ≤ mid) (hmid : mid ≤ m) {cW : ℝ}
    (hap : SeedLinearTheory m cW) (c' : ℕ) :
    ∃ c Br₀ N₀min Nmin : ℕ, c' + 1 ≤ Br₀ ∧ ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ Br ≥ Br₀,
      ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
          ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ (y₀ : UnitSphere)
            (Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀))
            (src chirp : q.SupSource m y₀) (M d b : ℝ),
            SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp (q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) M
              (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) d b → ‖src‖ ≤ q.ε ^ (Br + c + 1) →
            ∃ cap > (0 : ℝ), SeedTheory q P₁ m mid c y₀ Ev Ed src chirp (q.ε ^ Br) cap
              (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) d b := by
  obtain ⟨c, B, N₀min, Nmin, h⟩ := hap
  let K : ℕ := Fintype.card (JoinedLinearWord (Fin 2 ⊕ Fin 3) mid ⊕
    JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) mid)
  refine ⟨c, B + c + c' + 1, N₀min, Nmin, by omega, fun N₀ hN₀ N hN Br hBr w ℓ hℓ => ?_⟩
  filter_upwards [h N₀ hN₀ N hN w ℓ hℓ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (4 * ((K : ℝ) + 1)) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε hεI hε₂
  rintro p hp hpr q rfl hqℓ hα hqN P₁ hP y₀ Ev Ed src chirp M d b hb hsrc
  have hε₀ := q.eps_pos
  have hinv := inv_pos.2 hε₀
  have hKε : 4 * ((K : ℝ) + 1) * q.ε ≤ 1 := by
    have h₁ := (le_div_iff₀ (show (0 : ℝ) < 4 * ((K : ℝ) + 1) by positivity)).1 hεI.2.le
    linarith
  obtain ⟨b₁, -, b₃, b₄⟩ := budgets (B := B) (c := c) (c' := c') hε₀ q.eps_lt_one.le hKε
  have hr : 0 < q.ε ^ Br := pow_pos hε₀ _
  have hle : q.ε⁻¹ ^ c' * q.ε ^ Br ≤ q.ε⁻¹ ^ c' * q.ε ^ (B + c + c' + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε₀.le q.eps_lt_one.le hBr) (pow_pos hinv _).le
  have b₂ : q.ε⁻¹ ^ c * q.ε ^ (Br + c + 1) ≤ q.ε ^ Br / 2 := by
    have h₁ : q.ε⁻¹ ^ c * q.ε ^ (Br + c + 1) = q.ε ^ Br * q.ε := by
      rw [inv_pow, show Br + c + 1 = c + (Br + 1) by omega, pow_add,
        inv_mul_cancel_left₀ (pow_ne_zero c hε₀.ne'), pow_succ]
    rw [h₁, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hε₂.2.le hr.le
  obtain ⟨cap, hcap, hlim⟩ := hb.exists_damped_limit (mul_pos (pow_pos hinv _) hr)
  refine ⟨cap, hcap,
    { le_mid := h₃₂
      mid_le := hmid
      radius_pos := hr
      cap_pos := hcap
      linear := fun δ hδ v hv => ?_
      source_small := (mul_le_mul_of_nonneg_left hsrc (pow_pos hinv c).le).trans b₂
      trial_small := (mul_le_mul_of_nonneg_left hle (pow_pos hinv c).le).trans b₃
      mid_small := (mul_le_mul_of_nonneg_left hle (mul_nonneg (pow_pos hinv c).le K.cast_nonneg)).trans b₄
      bound_nonneg := hb.bound_nonneg
      trial_lipschitz := hb.trial_lipschitz
      damping_lipschitz := hb.damping_lipschitz
      trial_mid := hb.trial_mid
      chirp_mid := hb.chirp_mid }⟩
  obtain ⟨E, hE, hEt⟩ := hlim δ hδ v hv
  exact hε p hp hpr q rfl hqℓ hα hqN P₁ hP E
    (fun n => (hE n).of_le (by positivity) ((mul_le_mul_of_nonneg_left hle two_pos.le).trans b₁)) (some y₀) _ hEt

end NLW
