module

public import NLW.Acoustic.SeedTaperInwardSlope
public import NLW.Acoustic.SeedTaperPacketTraces
public import NLW.Acoustic.SeedTaperGraphMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward traces with a shifted velocity

Lemma 3.10. The moving graphs of the layer construction need a positive mean of the normalized tilt.
Before this sign is known, the graphs are used for the velocity minus a constant multiple `κ₀` of
`ε²`. If `56033280 ≤ N`, `L₀ > 0` and the outgoing primitive belongs to the class, then the traces
needed for the graphs exist for a suitable `κ₀ ≥ 0`.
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

/-- The normalized tilt at `κ = 1` before averaging, with the constant `c₀ = 1`. -/
@[expose] def tiltBase : H.family.ChartIndex → Lift → ℝ :=
  seedTaperTiltBase H.family.atlas H.wave H.family.outgoing H.value 1

theorem tiltBase_good (hNl : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar)
    (ho : H.family.atlas.Good H.family.outgoing) : H.family.atlas.Good H.tiltBase := by
  have hc := SeedTaperAtlas.Good.const H.family.atlas
  have hsq {F : H.family.ChartIndex → Lift → ℝ} (hF : H.family.atlas.Good F) :
      H.family.atlas.Good fun k q ↦ F k q ^ 2 := (hF.mul hF).congr fun _ _ _ ↦ sq _
  exact ((((H.value_good hNl hℓ ho).neg.sub ((ho.zero_slice.add (hc 1)).mul
    (seedTaperCharge_good ho))).add (hsq (H.wave_good hℓ).zero_slice))).sub ((hc (1 / 4)).mul
      ((hc (1 / 2)).mul (SeedTaperAtlas.Good.sum _ fun a _ ↦ hsq (ho.rot a).zero_slice)))

/-- The inward potential with the velocity lowered by `ε² κ₀`. -/
@[expose] def shiftedPotential (κ₀ : ℝ) (k : H.family.ChartIndex) (p : Lift) : ℝ :=
  H.potential k p - 1 / 2 * (k.1.eps ^ 2 * κ₀) * (p.1.1 - 1)

theorem shiftedPotential_contDiffAt (hℓ : 0 < seedTaperEll N Λ aStar) (κ₀ : ℝ)
    {k : H.family.ChartIndex} {p : Lift} (hy : p.1.2 ∈ H.family.atlas.disk k)
    (hp : k.1.start < p.1.1) : ContDiffAt ℝ ∞ (H.shiftedPotential κ₀ k) p :=
  (H.potential_contDiffAt hℓ hy hp).sub
    (contDiffAt_const.mul (contDiffAt_fst.fst.sub contDiffAt_const))

/-- The null derivative of the shifted potential. -/
theorem fderiv_shiftedPotential (hℓ : 0 < seedTaperEll N Λ aStar) (κ₀ : ℝ)
    {k : H.family.ChartIndex} {p : Lift} (hy : p.1.2 ∈ H.family.atlas.disk k)
    (hp : k.1.start < p.1.1) (e : Lift) : fderiv ℝ (H.shiftedPotential κ₀ k) p e =
      fderiv ℝ (H.potential k) p e - 1 / 2 * (k.1.eps ^ 2 * κ₀) * e.1.1 := by
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have h1 := ((H.potential_contDiffAt hℓ hy hp).differentiableAt (by simp)).hasFDerivAt.sub
    (((ℓ.hasFDerivAt (x := p)).sub_const 1).const_mul (1 / 2 * (k.1.eps ^ 2 * κ₀)))
  exact DFunLike.congr_fun h1.fderiv e

/-- Given `56033280 ≤ N`, `ℓ > 0` and the outgoing primitive in the class: for some
`κ₀ ≥ 0` the shifted velocity has the traces which are used for the moving graphs. -/
theorem exists_shifted_traces (hNl : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar)
    (ho : H.family.atlas.Good H.family.outgoing) :
    ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ ∃ T : SeedTaperTraces H.family.atlas,
      T.inward = H.shiftedPotential κ₀ ∧ T.outgoing = H.family.outgoing ∧ T.shift = 1 ∧
      T.charge = seedTaperCharge H.family.atlas H.family.outgoing ∧
      (∀ k q, T.wave k q = H.wave k q - k.1.eps * κ₀) ∧
      ∃ C ≥ (0 : ℝ), ∀ k, ∀ q ∈ H.family.atlas.dom k,
        |T.gap k q - (seedTaperMean H.tiltBase k q + κ₀)| ≤ C * k.1.eps := by
  have hc := SeedTaperAtlas.Good.const H.family.atlas
  have he := SeedTaperAtlas.Good.eps H.family.atlas
  have hv := H.value_good hNl hℓ ho
  have hw := H.wave_good hℓ
  have hb := H.tiltBase_good hNl hℓ ho
  obtain ⟨B, hB, hbB, hvB⟩ : ∃ B ≥ (0 : ℝ), (∀ k, ∀ q ∈ H.family.atlas.dom k,
      |seedTaperMean H.tiltBase k q| ≤ B) ∧ ∀ k, ∀ q ∈ H.family.atlas.dom k,
        |seedTaperMean H.value k q| ≤ B := by
    have key {F : H.family.ChartIndex → Lift → ℝ} (hF : H.family.atlas.Good F) :
        ∃ B ≥ (0 : ℝ), ∀ k, ∀ q ∈ H.family.atlas.dom k, |F k q| ≤ B := by
      obtain ⟨C, hC, b, h⟩ := (hF.1 0).exists_abs_le
      refine ⟨C * 5 ^ b, by positivity, fun k q hq ↦ (h k q hq).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (zero_le_one.trans (H.family.atlas.one_le_wt hq)) ?_ b) hC)⟩
      have h1 : -2 < q.1.1 := hq.1.1.1
      change 1 + 2 - q.1.1 ≤ 5
      linarith only [h1]
    obtain ⟨B₁, h1, h2⟩ := key hb.mean
    obtain ⟨B₂, h3, h4⟩ := key hv.mean
    exact ⟨max B₁ B₂, h1.trans (le_max_left _ _), fun k q hq ↦ (h2 k q hq).trans (le_max_left _ _),
      fun k q hq ↦ (h4 k q hq).trans (le_max_right _ _)⟩
  let κ₀ := 2 * B + 2
  have hκ₀ : 0 < κ₀ := by positivity
  let w : H.family.ChartIndex → Lift → ℝ := fun k q ↦ H.wave k q - k.1.eps * κ₀
  let a : H.family.ChartIndex → Lift → ℝ := fun k q ↦ H.value k q - κ₀
  have hw' : H.family.atlas.Good w := hw.sub (he.mul (hc κ₀))
  have ha' : H.family.atlas.Good a := hv.sub (hc κ₀)
  have hcurv := H.envelope_bound
  obtain ⟨Bv, hBv, henv⟩ := hcurv
  have hcu := H.family.outgoing_curvature hNl hΛ ho hBv henv
  -- The mean of the new tilt.
  have hmean (k : H.family.ChartIndex) (q : Lift) (hq : q ∈ H.family.atlas.dom k) :
      seedTaperMean (seedTaperTiltBase H.family.atlas w H.family.outgoing a 1) k q =
        seedTaperMean H.tiltBase k q + κ₀ + k.1.eps ^ 2 * (κ₀ ^ 2 - 2 * κ₀ *
          seedTaperMean H.value k q) := by
    have he0 := k.1.eps_pos.ne'
    have h1 : seedTaperMean (seedTaperTiltBase H.family.atlas w H.family.outgoing a 1) k q =
        seedTaperMean (fun k q ↦ (H.tiltBase k q + (κ₀ + k.1.eps ^ 2 * κ₀ ^ 2)) +
          (-(2 * k.1.eps * κ₀) * seedTaperZero (seedTaperDir (seedTaperTimeDir
            H.family.atlas.time) H.family.outgoing) k q +
              -(2 * k.1.eps ^ 2 * κ₀) * H.value k q)) k q := by
      refine seedTaperMean_congr (W := H.family.atlas.toSeedTaperWindow) (fun k q hq ↦ ?_) hq
      have he0 := k.1.eps_pos.ne'
      have h2 : seedTaperZero H.wave k q = seedTaperZero (seedTaperDir (seedTaperTimeDir
          H.family.atlas.time) H.family.outgoing) k q + k.1.eps * H.value k q := by
        unfold value
        rw [mul_inv_cancel_left₀ he0]
        ring
      have h3 : seedTaperZero w k q = seedTaperZero H.wave k q - k.1.eps * κ₀ := rfl
      simp only [tiltBase, seedTaperTiltBase, h3, a]
      rw [h2]
      ring
    have hcst (c : H.family.ChartIndex → ℝ) : SeedTaperReg H.family.atlas.toSeedTaperWindow
        fun k _ ↦ c k :=
      ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
    have hz := ho.dirT.zero_slice
    have h4 : seedTaperMean (seedTaperZero (seedTaperDir (seedTaperTimeDir H.family.atlas.time)
        H.family.outgoing)) k q = 0 :=
      seedTaperMean_dir_fast ho.reg _ (H.zero_mem_dom hq)
    have h5 : seedTaperMean (fun (k : H.family.ChartIndex) (_ : Lift) ↦
        κ₀ + k.1.eps ^ 2 * κ₀ ^ 2) k q = κ₀ + k.1.eps ^ 2 * κ₀ ^ 2 := angularMean_const _
    rw [h1, seedTaperMean_add (hb.reg.add (hcst fun k ↦ κ₀ + k.1.eps ^ 2 * κ₀ ^ 2))
      (((hcst fun k ↦ -(2 * k.1.eps * κ₀)).mul hz.reg).add
        ((hcst fun k ↦ -(2 * k.1.eps ^ 2 * κ₀)).mul hv.reg)) hq,
      seedTaperMean_add hb.reg (hcst fun k ↦ κ₀ + k.1.eps ^ 2 * κ₀ ^ 2) hq,
      seedTaperMean_add ((hcst fun k ↦ -(2 * k.1.eps * κ₀)).mul hz.reg)
        ((hcst fun k ↦ -(2 * k.1.eps ^ 2 * κ₀)).mul hv.reg) hq,
      seedTaperMean_const_mul (fun k : H.family.ChartIndex ↦ -(2 * k.1.eps * κ₀))
        (seedTaperZero (seedTaperDir (seedTaperTimeDir H.family.atlas.time) H.family.outgoing)),
      seedTaperMean_const_mul (fun k : H.family.ChartIndex ↦ -(2 * k.1.eps ^ 2 * κ₀)) H.value,
      h4, h5]
    ring
  let R : SeedTaperProfiles H.family.atlas :=
    { wave := w
      outgoing := H.family.outgoing
      inward := H.shiftedPotential κ₀
      value := a
      slope := H.slopeError
      curvature := H.family.outgoingCurvature
      shift := 1
      lo_eq := fun _ ↦ rfl
      hi_eq := rfl
      wave_good := hw'
      outgoing_good := ho
      value_good := ha'
      slope_good := H.slopeError_good hNl hℓ ho
      curvature_good := hcu.1
      inward_smooth := fun k q hq ↦ H.shiftedPotential_contDiffAt hℓ κ₀ hq.1.2 (H.slab_mem hq).1
      inward_eq := fun k q hq ↦ by
        have h1 := H.velocity_wave hℓ hq
        have h2 := H.fderiv_shiftedPotential hℓ κ₀ (p := ((1 + k.1.eps * q.1.1, q.1.2), q.2))
          hq.1.2 (H.slab_mem hq).1 seedTaperNull
        change 2 * fderiv ℝ (H.shiftedPotential κ₀ k) ((1 + k.1.eps * q.1.1, q.1.2), q.2)
          seedTaperNull = 1 + k.1.eps * (H.wave k q - k.1.eps * κ₀)
        rw [h2]
        change 2 * fderiv ℝ (H.potential k) ((1 + k.1.eps * q.1.1, q.1.2), q.2)
          seedTaperNull = _ at h1
        have h3 : (seedTaperNull : Lift).1.1 = 1 := rfl
        rw [h3]
        linear_combination h1
      value_zero := fun _ _ _ ↦ rfl
      value_eq := fun k q _ ↦ by
        have he0 := k.1.eps_pos.ne'
        have h3 : seedTaperZero w k q = seedTaperZero H.wave k q - k.1.eps * κ₀ := rfl
        change seedTaperZero w k q - _ = k.1.eps * (H.value k q - κ₀)
        rw [h3, value, mul_sub, mul_inv_cancel_left₀ he0]
        ring
      slope_eq := fun k q hq ↦ by
        have he0 := k.1.eps_pos.ne'
        have h0 := H.zero_mem_dom hq
        have h1 : seedTaperZero (seedTaperDir ((1, 0), 0) w) k q =
            seedTaperZero (seedTaperDir ((1, 0), 0) H.wave) k q := by
          have h2 := seedTaperDir_sub hw.reg (he.mul (hc κ₀)).reg ((1, 0), 0) h0
          have h3 := seedTaperDir_const (fun k : H.family.ChartIndex ↦ k.1.eps * κ₀)
            ((1, 0), 0) k ((0, q.1.2), q.2)
          exact h2.trans ((congrArg (_ - ·) h3).trans (sub_zero _))
        rw [h1]
        change _ = -1 + _ + k.1.eps * H.slopeError k q
        unfold slopeError
        rw [mul_inv_cancel_left₀ he0]
        ring
      curvature_eq := hcu.2
      exists_mean_lower := ⟨1, one_pos, fun k q hq ↦ by
        rw [hmean k q hq]
        have h1 := (abs_le.mp (hbB k q hq)).1
        have h2 := (abs_le.mp (hvB k q hq)).2
        have h3 : 0 ≤ k.1.eps ^ 2 * (κ₀ ^ 2 - 2 * κ₀ * seedTaperMean H.value k q) := by
          refine mul_nonneg (sq_nonneg _) ?_
          have h4 : κ₀ ^ 2 - 2 * κ₀ * seedTaperMean H.value k q =
              κ₀ * (κ₀ - 2 * seedTaperMean H.value k q) := by ring
          rw [h4]
          exact mul_nonneg hκ₀.le (by
            change 0 ≤ 2 * B + 2 - 2 * seedTaperMean H.value k q
            linarith only [h2])
        change 1 ≤ _ + (2 * B + 2) + _
        linarith only [h1, h3, hB]⟩ }
  refine ⟨κ₀, hκ₀.le, R.traces, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, κ₀ ^ 2 + 2 * κ₀ * B, by positivity,
    fun k q hq ↦ ?_⟩
  have h1 : R.traces.gap k q = _ := hmean k q hq
  rw [h1]
  have h2 := hvB k q hq
  have he1 := (H.scales k.1).eps_le_one
  have he0 := k.1.eps_pos
  have h3 : |κ₀ ^ 2 - 2 * κ₀ * seedTaperMean H.value k q| ≤ κ₀ ^ 2 + 2 * κ₀ * B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg κ₀), abs_mul, abs_of_pos (by positivity : 0 < 2 * κ₀)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 (by positivity)) _
  have h4 : seedTaperMean H.tiltBase k q + κ₀ + k.1.eps ^ 2 * (κ₀ ^ 2 - 2 * κ₀ *
      seedTaperMean H.value k q) - (seedTaperMean H.tiltBase k q + κ₀) =
        k.1.eps ^ 2 * (κ₀ ^ 2 - 2 * κ₀ * seedTaperMean H.value k q) := by ring
  rw [h4, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  refine mul_le_mul h3 ?_ (sq_nonneg _) (by positivity)
  rw [sq]
  exact mul_le_of_le_one_left he0.le he1

end SeedTaperHistory

end NLW
