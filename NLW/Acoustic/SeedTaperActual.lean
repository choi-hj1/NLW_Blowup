module

public import NLW.Acoustic.SeedTaperShrink
public import NLW.Acoustic.SeedTaperSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward traces of the actual histories

Section 3.4, (3.33) and Lemma 3.10. For suitable ranges of the parameters there are inward histories
which, for all small `ε` and all odd exponents of the rounding window, have the traces at `κ = 1`
which are used for the moving graphs of Section 4.2.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The mean of the normalized tilt does not depend on the constant of the graphs. -/
private theorem mean_tiltBase_shift (hNl : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar)
    (ho : H.family.atlas.Good H.family.outgoing) (c₀ : ℝ) {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) :
    seedTaperMean (seedTaperTiltBase H.family.atlas H.wave H.family.outgoing H.value c₀) k q =
      seedTaperMean H.tiltBase k q := by
  have hZ := seedTaperCharge_good ho
  have h1 : seedTaperMean (seedTaperTiltBase H.family.atlas H.wave H.family.outgoing H.value c₀)
      k q = seedTaperMean (fun k q ↦ H.tiltBase k q + (1 - c₀) *
        seedTaperCharge H.family.atlas H.family.outgoing k q) k q :=
    congrArg angularMean (funext fun θ ↦ by
      simp only [tiltBase, seedTaperTiltBase]
      ring)
  rw [h1, seedTaperMean_add (H.tiltBase_good hNl hℓ ho).reg
    ((SeedTaperAtlas.Good.const H.family.atlas (1 - c₀)).mul hZ).reg hq,
    seedTaperMean_const_mul (fun _ ↦ 1 - c₀), seedTaperMean_charge (fun _ ↦ rfl) ho hq, mul_zero,
    add_zero]

/-- (3.33) and Lemma 3.10: the inward traces of a history, for every constant `c₀` of the graphs.
The hypotheses are `56033280 ≤ N`, `L₀ > 0`, that the outgoing primitive belongs to the class and
the lower bound of the mean tilt. -/
@[expose] def inwardTraces (hNl : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar)
    (ho : H.family.atlas.Good H.family.outgoing)
    (hlow : ∃ c > 0, ∀ k, ∀ q ∈ H.family.atlas.dom k, c ≤ seedTaperMean H.tiltBase k q)
    (c₀ : ℝ) : SeedTaperInwardTraces H.family where
  potential := H.potential
  wave := H.wave
  value := H.value
  slope := H.slopeError
  shift := c₀
  wave_good := H.wave_good hℓ
  value_good := H.value_good hNl hℓ ho
  slope_good := H.slopeError_good hNl hℓ ho
  smooth k q hq := H.potential_contDiffAt hℓ (p := ((1 + k.1.eps * q.1.1, q.1.2), q.2)) hq.1.2
    (H.slab_mem hq).1
  velocity_eq _ _ hq := H.velocity_wave hℓ hq
  value_zero _ _ _ := rfl
  value_eq k q _ := by
    change _ = k.1.eps * H.value k q
    unfold value
    rw [mul_inv_cancel_left₀ k.1.eps_pos.ne']
  slope_eq k q _ := by
    change _ = -1 + _ + k.1.eps * H.slopeError k q
    unfold slopeError
    rw [mul_inv_cancel_left₀ k.1.eps_pos.ne']
    ring
  exists_mean_lower := by
    obtain ⟨c, hc, h⟩ := hlow
    exact ⟨c, hc, fun k q hq ↦ by
      rw [H.mean_tiltBase_shift hNl hℓ ho c₀ hq]
      exact h k q hq⟩

/-- The charts of a restricted history as charts of the history. -/
private def embedChart {η : ℝ} (hη : 0 < η) (k : (H.shrink η hη).family.ChartIndex) :
    H.family.ChartIndex := ⟨k.1.embed (min_le_left _ _), k.2⟩

private theorem tiltBase_shrink {η : ℝ} (hη : 0 < η) (k : (H.shrink η hη).family.ChartIndex)
    (q : Lift) : (H.shrink η hη).tiltBase k q = H.tiltBase (H.embedChart hη k) q := by
  obtain ⟨u, k | e⟩ := k <;> rfl

/-- The lower bound of the mean tilt on a restricted range of `ε`. -/
private theorem mean_lower_shrink {η c : ℝ} (hη : 0 < η)
    (h : ∀ k, k.1.eps < η → ∀ q ∈ H.family.atlas.dom k, c ≤ seedTaperMean H.tiltBase k q)
    (k : (H.shrink η hη).family.ChartIndex) (q : Lift)
    (hq : q ∈ (H.shrink η hη).family.atlas.dom k) :
    c ≤ seedTaperMean (H.shrink η hη).tiltBase k q := by
  have h1 := h (H.embedChart hη k) (H.shrink_eps_lt hη k.1) q (by
    obtain ⟨u, k | e⟩ := k <;> exact hq)
  refine h1.trans_eq (congrArg angularMean (funext fun θ ↦ ?_))
  exact (H.tiltBase_shrink hη k (q.1, θ)).symm

/-- The data of a history on a range of `ε` on which all traces at `κ = 1` hold: the
outgoing primitive belongs to the class, the mean tilt has a positive lower bound, and
the bounds of the envelopes hold with the constants `B`. -/
structure HasTraces (B : ℕ → ℝ) : Prop where
  ell_pos : 0 < seedTaperEll N Λ aStar
  envelope : ∀ u k j x, ‖iteratedFDeriv ℝ j ((H.packet u).envelope k) x‖ ≤ B j
  outgoing : H.family.atlas.Good H.family.outgoing
  mean_lower : ∃ c > 0, ∀ k, ∀ q ∈ H.family.atlas.dom k, c ≤ seedTaperMean H.tiltBase k q

end SeedTaperHistory

/-- Section 3.4, (3.33) and Lemma 3.10, and Section 4.2: the traces of the actual inward histories,
uniformly in all pairs of a small `ε` and an odd exponent `p` with `|p - (1 + 2 ε² L₀ exp(1/ε))| ≤
1`, where `L₀ = (aStar/16)/(Λ² N)`. The order of the choices is `aStar`, `Λ₀` and `m₀`, then `N` and
`Λ ≥ Λ₀`, then the packet constant `d` and the stage `r = 2 m - 2` with `m ≥ m₀`, then the bounds
`B` of the envelopes and the range of `ε`. The bounds `B` and the lower bound of the mean tilt may
depend on the stage; in `exists_seedStage_traces` they are chosen before it. On every smaller range
`ε < η` and for every constant `c₀` of the graphs the potential, the scaled velocity and the errors
of the history are inward traces, and there are traces for the moving graphs with the same potential
and velocity. There is no hypothesis besides the ranges of the parameters. -/
theorem exists_seedTaperInwardTraces :
    ∃ (aStar : ℝ) (Λ₀ m₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ), Λ₀ ≤ Λ → ∀ d : ℝ, 1 ≤ d → ∀ m ≥ m₀,
        ∃ (H : SeedTaperHistory (N := N) (Λ := Λ)
            ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ aStar d (2 * m - 2))
          (B : ℕ → ℝ) (η₀ : ℝ), (∀ j, 0 ≤ B j) ∧ 0 < η₀ ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ η₀ →
            (H.shrink η hη).HasTraces B ∧ ∀ c₀ : ℝ,
              ∃ I : SeedTaperInwardTraces (H.shrink η hη).family,
                I.potential = (H.shrink η hη).potential ∧ I.wave = (H.shrink η hη).wave ∧
                I.value = (H.shrink η hη).value ∧ I.slope = (H.shrink η hη).slopeError ∧
                I.shift = c₀ ∧ ∃ T : SeedTaperTraces (H.shrink η hη).family.atlas,
                  T.inward = I.potential ∧ T.wave = I.wave ∧
                    T.outgoing = (H.shrink η hη).family.outgoing ∧ T.shift = c₀ := by
  obtain ⟨aStar, Λ₀, ha, ha₁, hΛ₀, hexists⟩ := exists_seedTaperHistory
  refine ⟨aStar, Λ₀, max 4 (inwardCoreResidualStage 0 3), ha, ha₁, hΛ₀, ?_⟩
  intro N Λ hN hΛ hΛ₀' d hd m hm
  obtain ⟨H₀⟩ := hexists hN hΛ hΛ₀' d hd (2 * m - 2)
  obtain ⟨B, hB, henv⟩ := H₀.envelope_bound
  obtain ⟨η₁, hη₁, hgood⟩ := SeedTaperPacketFamily.exists_outgoing_good (aStar := aStar)
    (by omega : 2457600 ≤ N) (by omega : 0 < Λ) B hB
  obtain ⟨η₂, hη₂, htraces⟩ := exists_seedTaperTraces_of_inward (aStar := aStar) hN hΛ B hB
  have hη₃ : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  let H := H₀.shrink (min η₁ η₂) hη₃
  have hm₄ : 4 ≤ m := (le_max_left _ _).trans hm
  have hcore : inwardCoreResidualStage 0 3 ≤ 2 * m - 2 := by
    have h1 := (le_max_right 4 (inwardCoreResidualStage 0 3)).trans hm
    omega
  have hℓ : 0 < seedTaperEll N Λ aStar := by
    have h1 : (0 : ℝ) < Λ := Nat.cast_pos.2 (zero_lt_four.trans_le hΛ)
    have h2 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    unfold seedTaperEll
    positivity
  have hHe : ∀ u k j x, ‖iteratedFDeriv ℝ j ((H.packet u).envelope k) x‖ ≤ B j :=
    fun u ↦ henv (u.embed (min_le_left _ _))
  have hHo : H.family.atlas.Good H.family.outgoing := hgood H.family
    (fun u ↦ ((H₀.shrink_eps_lt hη₃ u).trans_le (min_le_left _ _)).le) hHe
  obtain ⟨η₀, hη₀, hlow⟩ := H.exists_mean_tiltBase_lower (zero_lt_one.trans_le hd) hN ha hm₄ rfl
    hcore hHo
  refine ⟨H, B, η₀, hB, hη₀, fun η hη hηη ↦ ?_⟩
  have he : ∀ u k j x, ‖iteratedFDeriv ℝ j (((H.shrink η hη).packet u).envelope k) x‖ ≤ B j :=
    fun u ↦ hHe (u.embed (min_le_left _ _))
  have hlt (u : (H.shrink η hη).Index) : u.eps < min η₁ η₂ :=
    H₀.shrink_eps_lt hη₃ (u.embed (min_le_left _ _))
  have ho : (H.shrink η hη).family.atlas.Good (H.shrink η hη).family.outgoing :=
    hgood _ (fun u ↦ ((hlt u).trans_le (min_le_left _ _)).le) he
  have hΛ₁ : (0 : ℝ) < Λ := Nat.cast_pos.2 (zero_lt_four.trans_le hΛ)
  have hN₁ : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hl : ∃ c > 0, ∀ k, ∀ q ∈ (H.shrink η hη).family.atlas.dom k,
      c ≤ seedTaperMean (H.shrink η hη).tiltBase k q :=
    ⟨aStar / ((Λ : ℝ) ^ 2 * N) / 4, by positivity,
      H.mean_lower_shrink hη fun k hk ↦ hlow k (hk.trans_le hηη)⟩
  refine ⟨⟨hℓ, he, ho, hl⟩, fun c₀ ↦ ?_⟩
  let I := (H.shrink η hη).inwardTraces hN hℓ ho hl c₀
  obtain ⟨T, h₁, h₂, h₃, h₄⟩ := htraces (H.shrink η hη).family
    (fun u ↦ ((hlt u).trans_le (min_le_right _ _)).le) he I
  exact ⟨I, rfl, rfl, rfl, rfl, rfl, T, h₁, h₂, h₃, h₄⟩

end NLW
