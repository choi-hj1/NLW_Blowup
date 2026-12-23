module

public import NLW.Acoustic.SeedTaperShift
public import NLW.Acoustic.SeedTaperSignGraph
import all NLW.Acoustic.SeedTaperInwardValue
import all NLW.Acoustic.SeedTaperInwardWave
import all NLW.Acoustic.SeedTaperSlice
import NLW.Angular.InwardDisplacedHeatTrace
import NLW.Angular.Potential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean of the inward potential on the moving graphs

Section 3.4, proof of Lemma 3.10. The angular mean of the inward potential with the shifted velocity
on the graphs is `ε²` times the sum of a function of the layer parameter and of the first slow
coefficient `Ḡ₀` at `κ = 1`, with an error of relative size `ε^(1/2)` in the class. This assumes `L₀
> 0` and traces with this potential and the outgoing primitive of the history.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

section Average

variable {K : Type*} {W : SeedTaperWindow K} {F G : K → Lift → ℝ}

private theorem seedTaperAvg_congr (h : ∀ k, EqOn (F k) (G k) (W.dom k)) (j : ℕ) (k : K) {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperAvg j F k q = seedTaperAvg j G k q := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact congrArg (t ^ j * ·) (h k (scale_mem hq ht))

private theorem seedTaperAvg_const_mul (c : K → ℝ) (F : K → Lift → ℝ) (j : ℕ) (k : K) (q : Lift) :
    seedTaperAvg j (fun k q ↦ c k * F k q) k q = c k * seedTaperAvg j F k q := by
  refine Eq.trans ?_ (intervalIntegral.integral_const_mul (c k) _)
  exact intervalIntegral.integral_congr fun t _ ↦ mul_left_comm _ _ _

end Average

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The outgoing primitive at `κ = 1` in the charts. -/
theorem outgoing_zero (k : H.family.ChartIndex) (y : ℝ × ℝ) :
    (fun θ : Angles ↦ H.family.outgoing k ((0, y), θ)) =
      angularPotential N (245760 * H.family.chartEnvelope k y / ((Λ : ℝ) ^ 2 * N)) := by
  have hΛ₀ : 0 < Λ := zero_lt_four.trans_le hΛ
  obtain ⟨u, k | e⟩ := k
  · funext θ
    exact layer_actual_outgoing_primitive_zero hN hΛ₀ _ _ _ _
  · funext θ
    change (0 : ℝ) = angularPotential N (245760 * 0 / ((Λ : ℝ) ^ 2 * N)) θ
    unfold angularPotential
    simp only [mul_zero, zero_div, zero_mul, Finset.sum_const_zero]

/-- The outgoing primitive has angular mean zero at `κ = 1`. -/
theorem mean_outgoing_zero (k : H.family.ChartIndex) (q : Lift) :
    seedTaperMean (seedTaperZero H.family.outgoing) k q = 0 := by
  change angularMean (fun θ : Angles ↦ H.family.outgoing k ((0, q.1.2), θ)) = 0
  rw [H.outgoing_zero]
  exact angularMean_angularPotential hN _

/-- The first fast coefficient has angular mean zero at `κ = 1`. -/
theorem mean_fastFirst_zero (k : H.family.ChartIndex) (q : Lift) :
    seedTaperMean (seedTaperZero H.fastFirst) k q = 0 := by
  have h1 : seedTaperMean (seedTaperZero H.fastFirst) k q =
      angularMean fun θ : Angles ↦ H.family.taper k ((0, q.1.2), q.2) *
        H.axialEval H.axialFirst k ((0, q.1.2), θ) := by
    obtain ⟨u, k | e⟩ := k <;> rfl
  rw [h1, angularMean_const_mul]
  refine mul_eq_zero_of_right _ ?_
  obtain ⟨u, k | e⟩ := k
  · have h2 := History.angularMean_fastTrace_zero_at_one (P := H.packet) (S := H.stage) H.history u
      (H.start_mem u).2.le k q.1.2
    refine (congrArg angularMean (funext fun θ ↦ ?_)).trans h2
    have h3 : H.axialPoint ⟨u, .inl k⟩ ((0, q.1.2), θ) = ((1, 0), (q.1.2, θ)) := by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      change 1 + u.eps * 0 = 1
      rw [mul_zero, add_zero]
    unfold axialEval
    rw [h3]
    rfl
  · exact angularMean_const 0

/-- The scaled derivative of the radial potential, divided by `ε²`. -/
private def radialRate (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  1 / 2 * (-(q.1.1 * H.recip k q) + k.1.eps * (H.radialDefect k q * H.recip k q))

private theorem radialRate_good (hℓ : 0 < seedTaperEll N Λ aStar) :
    H.family.atlas.Good H.radialRate :=
  (SeedTaperAtlas.Good.const _ (1 / 2)).mul
    ((H.family.atlas.good_radius.mul H.recip_good).neg.add
      ((SeedTaperAtlas.Good.eps H.family.atlas).mul ((H.radialDefect_good hℓ).mul H.recip_good)))

/-- The radial potential near `κ = 1`. -/
private theorem radialPotential_eq (hℓ : 0 < seedTaperEll N Λ aStar) {k : H.family.ChartIndex}
    {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    H.radialPotential k.1 (1 + k.1.eps * q.1.1) = 1 / 2 * (k.1.eps * q.1.1) +
      k.1.eps ^ 2 * (q.1.1 * seedTaperAvg 0 H.radialRate k q) := by
  let F : H.family.ChartIndex → Lift → ℝ := fun k q ↦ (k.1.eps ^ 2)⁻¹ *
    (H.radialPotential k.1 (1 + k.1.eps * q.1.1) - 1 / 2 * (k.1.eps * q.1.1))
  have hsm (u : H.Index) : ContDiffOn ℝ ∞ (H.radialPotential u) (Ioi 0) :=
    contDiffOn_inwardRadialPotential (H.scales u).alpha_pos (mul_pos (pow_pos u.eps_pos 2) hℓ)
      (H.slope_smooth u).1
  have hpos {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
      0 < 1 + k.1.eps * q.1.1 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (H.slab_mem hq).2.2
  have hF : SeedTaperReg H.family.atlas.toSeedTaperWindow F := by
    refine ⟨fun k ↦ contDiffOn_const.mul (((hsm k.1).comp (g := H.radialPotential k.1)
      (f := fun q : Lift ↦ 1 + k.1.eps * q.1.1) (ContDiff.contDiffOn (by fun_prop))
        fun q hq ↦ hpos hq).sub (ContDiff.contDiffOn (by fun_prop))),
      fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have hdir : ∀ k, EqOn (seedTaperDir ((1, 0), 0) F k) (H.radialRate k)
      (H.family.atlas.dom k) := by
    intro k q hq
    have he := k.1.eps_pos.ne'
    have h1 : HasDerivAt (H.radialPotential k.1)
        (H.radialVelocity k.1 (1 + k.1.eps * q.1.1) / 2) (1 + k.1.eps * q.1.1) :=
      hasDerivAt_inwardRadialPotential (H.scales k.1).alpha_pos
        (mul_pos (pow_pos k.1.eps_pos 2) hℓ) (H.slope_smooth k.1).1 (hpos hq)
    let ℓ₁ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
    have h2 : HasFDerivAt (fun q : Lift ↦ 1 + k.1.eps * q.1.1) (k.1.eps • ℓ₁) q :=
      (ℓ₁.hasFDerivAt.const_mul k.1.eps).const_add 1
    have h3 := ((h1.comp_hasFDerivAt q h2).sub ((ℓ₁.hasFDerivAt.const_mul k.1.eps).const_mul
      (1 / 2))).const_mul (k.1.eps ^ 2)⁻¹
    have h4 := DFunLike.congr_fun h3.fderiv ((1, 0), 0)
    refine Eq.trans h4 ?_
    change (k.1.eps ^ 2)⁻¹ * (H.radialVelocity k.1 (1 + k.1.eps * q.1.1) / 2 * (k.1.eps * 1) -
      1 / 2 * (k.1.eps * 1)) = _
    unfold radialRate
    rw [← H.radialVelocity_eq hq]
    field_simp
  have he := k.1.eps_pos.ne'
  have h1 := hF.eq_zero_add hq
  have h2 : seedTaperZero F k q = 0 := by
    change (k.1.eps ^ 2)⁻¹ * (H.radialPotential k.1 (1 + k.1.eps * 0) -
      1 / 2 * (k.1.eps * 0)) = 0
    have h3 : H.radialPotential k.1 1 = 0 := inwardRadialPotential_one _ _ _
    rw [mul_zero, add_zero, h3, mul_zero, sub_zero, mul_zero]
  have h3 : seedTaperAvg 0 (seedTaperDir ((1, 0), 0) F) k q = seedTaperAvg 0 H.radialRate k q :=
    seedTaperAvg_congr hdir 0 k hq
  rw [h2, h3, zero_add] at h1
  have h4 : k.1.eps ^ 2 * F k q =
      H.radialPotential k.1 (1 + k.1.eps * q.1.1) - 1 / 2 * (k.1.eps * q.1.1) := by
    change _ * (_ * _) = _
    rw [mul_inv_cancel_left₀ (pow_ne_zero 2 he)]
  rw [h1] at h4
  linear_combination -h4

/-- The slow part near `κ = 1`. -/
private theorem exists_slowSum_eq : ∃ E, H.family.atlas.Good E ∧ ∀ k, ∀ q ∈ H.family.atlas.dom k,
    seedTaperZero H.slowSum k q = H.slowPart 0 k ((0, q.1.2), q.2) +
      k.1.eps ^ (1 / 2 : ℝ) * E k q := by
  have hg (m : ℕ) (hm : m ∈ Finset.range r) : H.family.atlas.Good fun k q ↦
      k.1.eps ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) * H.slowPart (m + 1) k q :=
    H.slowPart_good (Nat.le_add_left 1 m) (Finset.mem_range.1 hm)
  refine ⟨_, (SeedTaperAtlas.Good.sum _ hg).zero_slice, fun k q hq ↦ ?_⟩
  have hε := k.1.eps_pos
  change H.slowSum k ((0, q.1.2), q.2) = _ + _ * ∑ m ∈ Finset.range r, _
  unfold slowSum
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
  refine congrArg (H.slowPart 0 k ((0, q.1.2), q.2) + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [← mul_assoc, ← Real.rpow_add hε, ← Real.rpow_natCast]
  congr 2
  ring

theorem slowSum_reg : SeedTaperReg H.family.atlas.toSeedTaperWindow H.slowSum := by
  refine ⟨fun k ↦ ContDiffOn.sum fun m hm ↦ contDiffOn_const.mul
    ((H.slowPart_reg (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).smooth k),
    fun k z hz t s ↦ Finset.sum_congr rfl fun m hm ↦ congrArg (k.1.eps ^ m * ·)
      ((H.slowPart_reg (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).per₁ k z hz t s),
    fun k z hz t s ↦ Finset.sum_congr rfl fun m hm ↦ congrArg (k.1.eps ^ m * ·)
      ((H.slowPart_reg (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).per₂ k z hz t s)⟩

section Graph

variable {T : SeedTaperTraces H.family.atlas} {κ₀ M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
  {hε₀ : ε₀ < 1} (h : T.Small M hi ε₀ hM hhi hε₀)

local notation "𝔸" => SeedTaperAtlas.layer H.family.atlas M hi ε₀ hM hhi hε₀

/-- The inward potential on the moving graphs: the leading terms and an error in the
class. -/
private theorem exists_inwardTrace_eq (hℓ : 0 < seedTaperEll N Λ aStar)
    (hin : T.inward = H.shiftedPotential κ₀) :
    ∃ E, (𝔸).Good E ∧ ∀ k, ∀ q ∈ (𝔸).dom k, h.graph.inwardTrace k q = k.1.1.eps ^ 2 *
      (1 / 2 * T.rise ε₀ k q + H.slowPart 0 k.1 ((0, q.1.2), q.2) +
        H.family.atlas.traceAt ε₀ H.fastFirst k q + k.1.1.eps ^ (1 / 2 : ℝ) * E k q) := by
  let S := H.family.atlas
  obtain ⟨Es, hEs, hs⟩ := H.exists_slowSum_eq
  have hc := SeedTaperAtlas.Good.const (𝔸)
  have hroot : (𝔸).Good fun k _ ↦ k.1.1.eps ^ (1 / 2 : ℝ) := H.half_good.traceAt T.lo_eq
  have hρ := h.rise_good
  let B : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦
    T.rise ε₀ k q * S.evalAt (seedTaperAvg 0 H.radialRate) (T.inArg ε₀) k q +
      T.rise ε₀ k q * (k.1.1.eps * S.evalAt (seedTaperAvg 0 H.slowRateSum) (T.inArg ε₀) k q) +
      T.rise ε₀ k q * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) H.fastFirst))
        (T.inArg ε₀) k q + S.evalAt H.fastNext (T.inArg ε₀) k q -
      k.1.1.eps * (1 / 2 * κ₀ * T.rise ε₀ k q)
  have hB : (𝔸).Good B :=
    ((((hρ.mul (h.in_good ((H.radialRate_good hℓ).avg 0))).add (hρ.mul
      ((SeedTaperAtlas.Good.eps (𝔸)).mul (h.in_good (H.slowRateSum_good.avg 0))))).add
        (hρ.mul (h.in_good (H.fastFirst_good.dirR.avg 0)))).add
          (h.in_good H.fastNext_good)).sub
            ((SeedTaperAtlas.Good.eps (𝔸)).mul ((hc (1 / 2 * κ₀)).mul hρ))
  refine ⟨fun k q ↦ S.traceAt ε₀ Es k q + k.1.1.eps ^ (1 / 2 : ℝ) * B k q,
    (hEs.traceAt T.lo_eq).add (hroot.mul hB), fun k q hq ↦ ?_⟩
  have hε := k.1.1.eps_pos
  let ξ := T.inArg ε₀ k q
  let p : Lift := ((ξ, q.1.2), q.2)
  have hp : p ∈ S.dom k.1 := h.in_mem hq
  have hξ : ξ = k.1.1.eps * T.rise ε₀ k q := rfl
  have h1 : h.graph.inwardTrace k q = H.shiftedPotential κ₀ k.1
      ((1 + k.1.1.eps * ξ, q.1.2), q.2) := by
    have h2 := SeedTaperTraces.graph_point_eq (T := T) k q
    change T.inward k.1 (seedTaperGraphMap (fun q ↦ 1 + S.eps (S.base k.1) ^ 2 *
      T.rise ε₀ k q) q) = _
    rw [← h2, hin]
    rfl
  have h2 := H.potential_eq (k := k.1) (q := p) hq.1.2
  have h3 := H.radialPotential_eq hℓ hp
  have h4 := H.correction_eq k.1 p
  have h5 := H.slowSum_reg.eq_zero_add hp
  have h6 := H.fastFirst_good.reg.eq_zero_add hp
  have h7 := hs k.1 ((0, q.1.2), q.2) (H.zero_mem_dom (q := p) hp)
  have h8 : seedTaperAvg 0 (seedTaperDir ((1, 0), 0) H.slowSum) k.1 p =
      k.1.1.eps * seedTaperAvg 0 H.slowRateSum k.1 p := by
    have h9 : seedTaperAvg 0 (seedTaperDir ((1, 0), 0) H.slowSum) k.1 p =
        seedTaperAvg 0 (fun k q ↦ k.1.eps * H.slowRateSum k q) k.1 p :=
      seedTaperAvg_congr (fun k q hq ↦ H.dir_radial_slowSum hq) 0 k.1 hp
    rw [h9]
    exact seedTaperAvg_const_mul (fun k ↦ k.1.eps) H.slowRateSum 0 k.1 p
  rw [h8] at h5
  have hsq : k.1.1.eps ^ (1 / 2 : ℝ) * k.1.1.eps ^ (1 / 2 : ℝ) = k.1.1.eps := by
    rw [← Real.rpow_add hε]
    norm_num
  change H.potential k.1 ((1 + k.1.1.eps * ξ, q.1.2), q.2) = _ at h2
  rw [h1, shiftedPotential, h2]
  change H.radialPotential k.1.1 (1 + k.1.1.eps * ξ) + _ - 1 / 2 * (k.1.1.eps ^ 2 * κ₀) *
    (1 + k.1.1.eps * ξ - 1) = _
  change H.radialPotential k.1.1 (1 + k.1.1.eps * ξ) = 1 / 2 * (k.1.1.eps * ξ) +
    k.1.1.eps ^ 2 * (ξ * seedTaperAvg 0 H.radialRate k.1 p) at h3
  change H.slowSum k.1 p = seedTaperZero H.slowSum k.1 p + ξ * _ at h5
  change H.fastFirst k.1 p = seedTaperZero H.fastFirst k.1 p + ξ * _ at h6
  change seedTaperZero H.slowSum k.1 p = H.slowPart 0 k.1 ((0, q.1.2), q.2) + _ at h7
  rw [h3, h4, h5, h6, h7]
  have hB' : B k q = T.rise ε₀ k q * seedTaperAvg 0 H.radialRate k.1 p +
      T.rise ε₀ k q * (k.1.1.eps * seedTaperAvg 0 H.slowRateSum k.1 p) +
      T.rise ε₀ k q * seedTaperAvg 0 (seedTaperDir ((1, 0), 0) H.fastFirst) k.1 p +
        H.fastNext k.1 p - k.1.1.eps * (1 / 2 * κ₀ * T.rise ε₀ k q) := rfl
  change _ = k.1.1.eps ^ 2 * (1 / 2 * T.rise ε₀ k q + H.slowPart 0 k.1 ((0, q.1.2), q.2) +
    seedTaperZero H.fastFirst k.1 p + k.1.1.eps ^ (1 / 2 : ℝ) *
      (Es k.1 ((0, q.1.2), q.2) + k.1.1.eps ^ (1 / 2 : ℝ) * B k q))
  rw [hB', hξ]
  linear_combination -(k.1.1.eps ^ 2 * (T.rise ε₀ k q * seedTaperAvg 0 H.radialRate k.1 p +
      T.rise ε₀ k q * (k.1.1.eps * seedTaperAvg 0 H.slowRateSum k.1 p) +
      T.rise ε₀ k q * seedTaperAvg 0 (seedTaperDir ((1, 0), 0) H.fastFirst) k.1 p +
        H.fastNext k.1 p - k.1.1.eps * (1 / 2 * κ₀ * T.rise ε₀ k q))) * hsq

/-- Section 3.4, proof of Lemma 3.10: the mean of the inward potential on the moving graphs. The
hypotheses fix the inward potential and the outgoing primitive of the traces. -/
theorem exists_mean_inwardTrace (hℓ : 0 < seedTaperEll N Λ aStar)
    (hin : T.inward = H.shiftedPotential κ₀) (hout : T.outgoing = H.family.outgoing) :
    SeedTaperReg (𝔸).toSeedTaperWindow h.graph.inwardTrace ∧
    ∃ E, (𝔸).Good E ∧ SeedTaperSlow (𝔸).toSeedTaperWindow E ∧ ∀ k, ∀ q ∈ (𝔸).dom k,
      seedTaperMean h.graph.inwardTrace k q = k.1.1.eps ^ 2 *
        (1 / 2 * (-q.1.1 + T.shift) + H.slowPart 0 k.1 ((0, q.1.2), q.2) +
          k.1.1.eps ^ (1 / 2 : ℝ) * E k q) := by
  let S := H.family.atlas
  obtain ⟨E, hE, he⟩ := H.exists_inwardTrace_eq h hℓ hin
  have hc := SeedTaperAtlas.Good.const (𝔸)
  have hroot : (𝔸).Good fun k _ ↦ k.1.1.eps ^ (1 / 2 : ℝ) := H.half_good.traceAt T.lo_eq
  have hcst (c : {k // S.eps (S.base k) ≤ ε₀} → ℝ) : SeedTaperReg (𝔸).toSeedTaperWindow
      fun k _ ↦ c k := ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have hff : (𝔸).Good (S.traceAt ε₀ H.fastFirst) := H.fastFirst_good.traceAt T.lo_eq
  have hslow₀ : SeedTaperReg (𝔸).toSeedTaperWindow
      fun k q ↦ H.slowPart 0 k.1 ((0, q.1.2), q.2) := by
    have h1 : (𝔸).Good (S.traceAt ε₀ fun k q ↦ k.1.eps ^ (1 / 64 : ℝ) * H.slowPart 0 k q) :=
      H.slowPart_zero_good.traceAt T.lo_eq
    refine ((hcst fun k ↦ (k.1.1.eps ^ (1 / 64 : ℝ))⁻¹).mul h1.reg).congr fun k q _ ↦ ?_
    exact (inv_mul_cancel_left₀ (Real.rpow_pos_of_pos k.1.1.eps_pos _).ne' _).symm
  -- The leading part of the graph.
  let E₁ : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦
    -q.1.1 * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) T.outgoing))
      (SeedTaperTraces.outArg S) k q + S.traceAt ε₀ T.correction k q
  have hE₁ : (𝔸).Good E₁ := ((𝔸).good_radius.neg.mul
    (h.out_good (T.outgoing_good.dirR.avg 0))).add (T.correction_good.traceAt T.lo_eq)
  have hQ : (𝔸).Good (S.traceAt ε₀ T.outgoing) := T.outgoing_good.traceAt T.lo_eq
  have hrise (k) (q : Lift) (hq : q ∈ (𝔸).dom k) : T.rise ε₀ k q =
      (-q.1.1 + T.shift) + S.traceAt ε₀ T.outgoing k q + k.1.1.eps * E₁ k q := by
    rw [SeedTaperTraces.rise, SeedTaperAtlas.evalAt_eq_add T.outgoing_good h.outArg_mem hq]
    simp only [E₁, SeedTaperTraces.outArg]
    change -q.1.1 + (_ + -(k.1.1.eps * q.1.1) * _) + T.shift + k.1.1.eps * _ = _
    ring
  have hform (k) (q : Lift) (hq : q ∈ (𝔸).dom k) : h.graph.inwardTrace k q =
      k.1.1.eps ^ 2 * (((1 / 2 * (-q.1.1 + T.shift) + H.slowPart 0 k.1 ((0, q.1.2), q.2)) +
        (1 / 2 * S.traceAt ε₀ T.outgoing k q + S.traceAt ε₀ H.fastFirst k q)) +
          k.1.1.eps ^ (1 / 2 : ℝ) * (1 / 2 * (k.1.1.eps ^ (1 / 2 : ℝ) * E₁ k q) + E k q)) := by
    have hsq : k.1.1.eps ^ (1 / 2 : ℝ) * k.1.1.eps ^ (1 / 2 : ℝ) = k.1.1.eps := by
      rw [← Real.rpow_add k.1.1.eps_pos]
      norm_num
    rw [he k q hq, hrise k q hq]
    linear_combination -(k.1.1.eps ^ 2 * (1 / 2 * E₁ k q)) * hsq
  have r₁ : SeedTaperReg (𝔸).toSeedTaperWindow fun k q ↦
      1 / 2 * (-q.1.1 + T.shift) + H.slowPart 0 k.1 ((0, q.1.2), q.2) :=
    ((hc (1 / 2)).mul ((𝔸).good_radius.neg.add (hc T.shift))).reg.add hslow₀
  have g₂ : (𝔸).Good fun k q ↦ 1 / 2 * S.traceAt ε₀ T.outgoing k q +
      S.traceAt ε₀ H.fastFirst k q := ((hc (1 / 2)).mul hQ).add hff
  have g₃ : (𝔸).Good fun k q ↦ 1 / 2 * (k.1.1.eps ^ (1 / 2 : ℝ) * E₁ k q) + E k q :=
    ((hc (1 / 2)).mul (hroot.mul hE₁)).add hE
  refine ⟨((hcst fun k ↦ k.1.1.eps ^ 2).mul ((r₁.add g₂.reg).add
    ((hcst fun k ↦ k.1.1.eps ^ (1 / 2 : ℝ)).mul g₃.reg))).congr hform,
      _, g₃.mean, seedTaperMean_slow _, fun k q hq ↦ ?_⟩
  have m₁ : seedTaperMean (fun k q ↦ 1 / 2 * (-q.1.1 + T.shift) +
      H.slowPart 0 k.1 ((0, q.1.2), q.2)) k q =
        1 / 2 * (-q.1.1 + T.shift) + H.slowPart 0 k.1 ((0, q.1.2), q.2) :=
    angularMean_const (1 / 2 * (-q.1.1 + T.shift) + H.slowPart 0 k.1 ((0, q.1.2), q.2))
  have m₂ : seedTaperMean (fun k q ↦ 1 / 2 * S.traceAt ε₀ T.outgoing k q +
      S.traceAt ε₀ H.fastFirst k q) k q = 0 := by
    rw [seedTaperMean_add ((hc (1 / 2)).mul hQ).reg hff.reg hq,
      seedTaperMean_const_mul (fun _ ↦ 1 / 2) (S.traceAt ε₀ T.outgoing)]
    have h1 : seedTaperMean (S.traceAt ε₀ T.outgoing) k q = 0 := by
      rw [hout]
      exact H.mean_outgoing_zero k.1 q
    have h2 : seedTaperMean (S.traceAt ε₀ H.fastFirst) k q = 0 := H.mean_fastFirst_zero k.1 q
    rw [h1, h2, mul_zero, add_zero]
  refine (seedTaperMean_congr (W := (𝔸).toSeedTaperWindow) hform hq).trans
    ((seedTaperMean_const_mul (fun k ↦ k.1.1.eps ^ 2) _ k q).trans
      (congrArg (k.1.1.eps ^ 2 * ·) ?_))
  refine (seedTaperMean_add (r₁.add g₂.reg)
    ((hcst fun k ↦ k.1.1.eps ^ (1 / 2 : ℝ)).mul g₃.reg) hq).trans ?_
  refine congrArg₂ (· + ·) ((seedTaperMean_add r₁ g₂.reg hq).trans ?_)
    (seedTaperMean_const_mul (fun k ↦ k.1.1.eps ^ (1 / 2 : ℝ)) _ k q)
  rw [m₁, m₂, add_zero]

end Graph

end SeedTaperHistory

end NLW
