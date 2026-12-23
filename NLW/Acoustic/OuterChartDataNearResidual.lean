module

public import NLW.Acoustic.OuterChartDataSlowWide
public import NLW.Acoustic.OuterChartDataWindowMap
public import NLW.Acoustic.OuterChartDataHistoryInward
import NLW.Angular.InwardPacketExteriorSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The model residual of the inward potential near `κ = 1` in the charts

Proposition 3.9. If the velocity is at least `1/2` and `ℓ > 0` (`ℓ` is the constant `L₀` of (2.5)),
then `ε²` times the model residual of the inward potential of a history belongs to the class near `κ
= 1`. On the charts away from the packets, which can be small, the inward potential is its slow part
and has the same model residual. The disks with the same centers and a radius larger by one keep the
distance `3 D` from the packet centers. The pointwise bounds of the residual used for the
interpolation are stated as a structure.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The constant term of the model equation. -/
@[expose] def outerChartLevel (u : H.Index) : ℝ := u.eps ^ 2 * seedTaperEll N Λ aStar

/-- Pointwise bounds for the inward potential of a history near `κ = 1`: the velocities of the
potential and of its slow part are at least `1/2`, the model residual of the potential is `O(ε^a)`
on the slices `|x| < 2` over all charts, and the model residual of the slow part is `O(ε^a)` there
at distance at least `3 D` from all packet centers. -/
structure OuterChartResidualBounds (a : ℝ) : Prop where
  low : ∀ k, ∀ q ∈ H.family.atlas.dom k, 1 / 2 ≤ 1 + k.1.eps * H.wave k q
  slow_low : ∀ k, ∀ q ∈ H.family.outerChartWide.dom k,
    1 / 2 ≤ 1 + k.1.eps * H.outerChartSlowWave k q
  small : ∃ C, ∀ k, ∀ q ∈ H.family.atlas.dom k,
    |H.family.atlas.model H.outerChartLevel H.potential k (outerChartNearPoint k.1.eps q)| ≤
      C * k.1.eps ^ a
  slow_small : ∃ C, ∀ k, ∀ q ∈ H.family.outerChartWide.dom k,
    (∀ c, 3 * k.1.packetScale ≤ dist (k.1.radius • (H.family.outerChartWide.point k q.1.2 : Space))
      (k.1.radius • ((H.packet k.1).centers c : Space))) →
    |H.family.outerChartWide.model H.outerChartLevel H.outerChartSlowPotential k
      (outerChartNearPoint k.1.eps q)| ≤ C * k.1.eps ^ a

private theorem rpow_good {b : ℝ} (hb : 0 ≤ b) :
    H.family.atlas.Good fun k _ ↦ k.1.eps ^ b :=
  ⟨seedTaperClass_const (C := 1) fun k ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos k.1.eps_pos _)]
    exact Real.rpow_le_one k.1.eps_pos.le (H.scales k.1).eps_le_one hb,
      H.family.atlas.global_const fun u ↦ u.eps ^ b⟩

private theorem correction_good : H.family.atlas.Good fun k q ↦ k.1.eps * H.correction k q := by
  have he := SeedTaperAtlas.Good.eps H.family.atlas
  have h₁ : H.family.atlas.Good fun k q ↦ k.1.eps * H.slowSum k q := by
    refine ⟨?_, fun u x _ v ↦ u.eps * ∑ m ∈ Finset.range (r + 1), u.eps ^ m *
      ((H.stage u r).slow () m).value (1 + u.eps * x, (v : Space)), fun _ _ _ ↦ rfl⟩
    refine (((H.rpow_good (b := 63 / 64) (by norm_num)).1.mul H.slowPart_zero_good.1).add
      (he.1.mul H.outerChartSlowNext_class)).congr fun k q _ ↦ ?_
    have h₂ : k.1.eps ^ (63 / 64 : ℝ) * k.1.eps ^ (1 / 64 : ℝ) = k.1.eps := by
      rw [← Real.rpow_add k.1.eps_pos]
      norm_num
    dsimp only
    rw [H.outerChart_slowSum_eq, ← mul_assoc (k.1.eps ^ (63 / 64 : ℝ)), h₂]
    change _ = _ + k.1.eps * _
    ring
  refine (h₁.add (he.mul (H.fastFirst_good.add (he.mul H.fastNext_good)))).congr fun k q _ ↦ ?_
  dsimp only
  rw [H.correction_eq]
  change _ = _ + k.1.eps * (_ + k.1.eps * _)
  ring

private theorem near_mem {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    ContDiffAt ℝ ∞ (H.radialPotential k.1) (1 + k.1.eps * q.1.1) ∨
      seedTaperEll N Λ aStar ≤ 0 := by
  rcases le_or_gt (seedTaperEll N Λ aStar) 0 with h | hℓ
  · exact Or.inr h
  · left
    have h₁ : 0 < 1 + k.1.eps * q.1.1 :=
      lt_of_lt_of_le (by norm_num) (H.slab_mem hq).2.2
    exact (contDiffOn_inwardRadialPotential (H.scales k.1).alpha_pos
      (mul_pos (pow_pos k.1.eps_pos 2) hℓ) (H.slope_smooth k.1).1).contDiffAt (Ioi_mem_nhds h₁)

private theorem abs_level_le (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) :
    |H.outerChartLevel u| ≤ seedTaperEll N Λ aStar := by
  have h₁ := pow_le_one₀ (n := 2) u.eps_pos.le (H.scales u).eps_le_one
  unfold outerChartLevel
  rw [abs_of_pos (mul_pos (pow_pos u.eps_pos 2) hℓ)]
  exact mul_le_of_le_one_left hℓ.le h₁

/-- `ε²` times the model residual of the inward potential on the slices `|x| < 2` belongs to the
class if the velocity is at least `1/2` there and `ℓ > 0`. -/
theorem outerChart_model_good (hℓ : 0 < seedTaperEll N Λ aStar)
    (hlow : ∀ k, ∀ q ∈ H.family.atlas.dom k, 1 / 2 ≤ 1 + k.1.eps * H.wave k q) :
    H.family.atlas.Good fun k q ↦ k.1.eps ^ 2 *
      H.family.atlas.model H.outerChartLevel H.potential k (outerChartNearPoint k.1.eps q) := by
  have hreg : SeedTaperReg H.family.atlas.toSeedTaperWindow H.correction := by
    have h₁ : SeedTaperReg H.family.atlas.toSeedTaperWindow
        fun (k : H.family.ChartIndex) (_ : Lift) ↦ (k.1.eps)⁻¹ :=
      ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
    exact (h₁.mul H.correction_good.reg).congr fun k q _ ↦
      (inv_mul_cancel_left₀ k.1.eps_pos.ne' _).symm
  refine outerChart_model_near_good (A := H.family.atlas) (corr := H.correction) (wave := H.wave)
    (ρ := fun k x ↦ H.radialPotential k.1 (1 + k.1.eps * x)) (H.abs_level_le hℓ)
    (fun k q hq ↦ H.potential_contDiffAt hℓ hq.1.2 (H.slab_mem hq).1) (fun k q hq ↦ ?_) hreg
    (H.wave_good hℓ).reg (fun k q hq ↦ H.potential_eq hq.1.2) (fun k q hq ↦ H.velocity_wave hℓ hq)
    H.correction_good ((SeedTaperAtlas.Good.eps H.family.atlas).mul (H.wave_good hℓ)) hlow
  have h₁ : ContDiffAt ℝ ∞ (fun x : ℝ ↦ 1 + k.1.eps * x) q.1.1 :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  exact (((H.near_mem hq).resolve_right hℓ.not_ge).comp q.1.1 h₁).differentiableAt (by simp)

private theorem dist_smul_center {J : ℝ} (hJ : 0 < J) (x c : Space) :
    dist x (J • c) = J * dist (J⁻¹ • x) c := by
  have h₁ : x - J • c = J • (J⁻¹ • x - c) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  rw [dist_eq_norm, dist_eq_norm, h₁, norm_smul, Real.norm_of_nonneg hJ.le]

/-- The points of a chart away from the packets, also in the disk with a radius larger by one,
have distance at least `3 D` from all packet centers. -/
theorem outerChart_empty_far {u : H.Index} (e : H.family.EmptyChart u) {y : ℝ × ℝ}
    (hy : frameChartPlanarNorm y < e.1.2 + 1) (c : Fin (H.packet u).count) :
    3 * u.packetScale ≤ dist (u.radius • (H.family.outerChartWide.point (u, e.1.1) y : Space))
      (u.radius • ((H.packet u).centers c : Space)) := by
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  have hD := (H.scales u).twenty_le
  have hρ : 0 < e.1.2 := e.2.1
  have hρD : e.1.2 ≤ u.packetScale := e.2.2.1
  have hwide := H.family_wide u
  change 12 * u.packetScale ≤ u.radius at hwide
  have hydisk : y ∈ H.family.outerChartWide.disk (u, e.1.1) := by
    change frameChartPlanarNorm y < 5 * u.packetScale
    linarith only [hy, hρD, hD]
  have h₁ : u.radius • (H.family.outerChartWide.point (u, e.1.1) y : Space) =
      frameChart e.1.1 u.radius y := by
    rw [H.family.outerChartWide.coe_point hydisk]
    change u.radius • ((u.radius)⁻¹ • frameChart e.1.1 u.radius y) = _
    rw [smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  let t : ℝ := e.1.2 / (e.1.2 + 1)
  have ht₀ : 0 ≤ t := by positivity
  have ht₁ : 1 - t = 1 / (e.1.2 + 1) := by
    change 1 - e.1.2 / (e.1.2 + 1) = _
    field_simp
    ring
  have hnorm (s : ℝ) (hs : 0 ≤ s) (z : ℝ × ℝ) :
      frameChartPlanarNorm (s • z) = s * frameChartPlanarNorm z := by
    have h₂ : frameChartPlanarNorm (s • z) ^ 2 = (s * frameChartPlanarNorm z) ^ 2 := by
      rw [mul_pow, frameChart_pair_norm_sq, frameChart_pair_norm_sq]
      change (s * z.1) ^ 2 + (s * z.2) ^ 2 = _
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _)) two_ne_zero).mp h₂
  have hy' : frameChartPlanarNorm (t • y) < e.1.2 := by
    rw [hnorm t ht₀]
    change e.1.2 / (e.1.2 + 1) * frameChartPlanarNorm y < e.1.2
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hy hρ
  have hdiff : frameChartPlanarNorm (y - t • y) ≤ 1 := by
    have h₂ : y - t • y = (1 - t) • y := by rw [sub_smul, one_smul]
    rw [h₂, ht₁, hnorm _ (by positivity), one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hy.le
  have h₂ := norm_frameChart_sub_le_four_thirds e.1.1 (J := u.radius) (D := u.packetScale)
    (by linarith only [hD]) (by linarith only [hwide, hD]) (y := y) (x := t • y)
    (by linarith only [hy, hρD, hD]) (by linarith only [hy', hρD, hD])
  have h₃ : 4 * u.packetScale / u.radius < dist ((u.radius)⁻¹ • frameChart e.1.1 u.radius (t • y))
      ((H.packet u).centers c : Space) := e.2.2.2 (t • y) hy' c
  have h₄ : dist (frameChart e.1.1 u.radius (t • y)) (u.radius • ((H.packet u).centers c : Space)) =
      u.radius * dist ((u.radius)⁻¹ • frameChart e.1.1 u.radius (t • y))
        ((H.packet u).centers c : Space) := dist_smul_center hJ _ _
  have h₅ : 4 * u.packetScale < dist (frameChart e.1.1 u.radius (t • y))
      (u.radius • ((H.packet u).centers c : Space)) := by
    rw [h₄]
    rw [div_lt_iff₀ hJ] at h₃
    linarith only [h₃]
  have h₆ := dist_triangle (frameChart e.1.1 u.radius (t • y)) (frameChart e.1.1 u.radius y)
    (u.radius • ((H.packet u).centers c : Space))
  have h₇ : dist (frameChart e.1.1 u.radius (t • y)) (frameChart e.1.1 u.radius y) ≤ 4 / 3 := by
    rw [dist_comm, dist_eq_norm]
    linarith only [h₂, hdiff]
  rw [h₁]
  linarith only [h₅, h₆, h₇, hD]

/-- On a chart away from the packets the inward potential is its slow part. -/
private theorem potential_empty {u : H.Index} (e : H.family.EmptyChart u) {p : Lift}
    (hp : p.1.2 ∈ H.family.atlas.disk ⟨u, .inr e⟩) :
    H.potential ⟨u, .inr e⟩ p = H.outerChartSlowPotential (u, e.1.1) p := by
  have he := u.eps_pos.ne'
  let q : Lift := ((u.eps⁻¹ * (p.1.1 - 1), p.1.2), p.2)
  have h₁ := H.potential_eq (k := ⟨u, .inr e⟩) (q := q) hp
  have h₂ : 1 + u.eps * (u.eps⁻¹ * (p.1.1 - 1)) = p.1.1 := by
    rw [mul_inv_cancel_left₀ he]
    ring
  change H.potential ⟨u, .inr e⟩ ((1 + u.eps * (u.eps⁻¹ * (p.1.1 - 1)), p.1.2), p.2) =
    H.radialPotential u (1 + u.eps * (u.eps⁻¹ * (p.1.1 - 1))) + u.eps ^ 2 *
      ((∑ m ∈ Finset.range (r + 1), u.eps ^ m * ((H.stage u r).slow () m).value
        (1 + u.eps * (u.eps⁻¹ * (p.1.1 - 1)),
          (H.family.atlas.point ⟨u, .inr e⟩ p.1.2 : Space))) + 0 * _) at h₁
  rw [h₂, zero_mul, add_zero] at h₁
  exact h₁

/-- On a chart away from the packets the model residual of the inward potential is the one of its
slow part on the chart of radius `5 D` with the same center. -/
theorem outerChart_model_empty {u : H.Index} (e : H.family.EmptyChart u) {p : Lift}
    (hp : p.1.2 ∈ H.family.atlas.disk ⟨u, .inr e⟩) :
    H.family.atlas.model H.outerChartLevel H.potential ⟨u, .inr e⟩ p =
      H.family.outerChartWide.model H.outerChartLevel H.outerChartSlowPotential (u, e.1.1) p := by
  have h₁ : H.potential ⟨u, .inr e⟩ =ᶠ[𝓝 p] H.outerChartSlowPotential (u, e.1.1) := by
    have h₂ : ContinuousAt (fun p : Lift ↦ p.1.2) p := continuousAt_fst.snd
    filter_upwards [h₂.eventually ((H.family.atlas.disk_open _).mem_nhds hp)] with z hz
    exact H.potential_empty e hz
  have hR : (fun p ↦ 2 * fderiv ℝ (H.potential ⟨u, .inr e⟩) p seedTaperNull) =ᶠ[𝓝 p]
      fun p ↦ 2 * fderiv ℝ (H.outerChartSlowPotential (u, e.1.1)) p seedTaperNull := by
    filter_upwards [h₁.eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
  have hr (a : Fin 3 × Fin 3) : H.family.atlas.rot a H.potential ⟨u, .inr e⟩ =ᶠ[𝓝 p]
      H.family.outerChartWide.rot a H.outerChartSlowPotential (u, e.1.1) := by
    filter_upwards [h₁.eventuallyEq_nhds] with z hz
    exact DFunLike.congr_fun hz.fderiv_eq (H.family.outerChartWide.rotDir a (u, e.1.1) z)
  have hrr (a : Fin 3 × Fin 3) :
      H.family.atlas.rot a (H.family.atlas.rot a H.potential) ⟨u, .inr e⟩ p =
        H.family.outerChartWide.rot a (H.family.outerChartWide.rot a H.outerChartSlowPotential)
          (u, e.1.1) p :=
    DFunLike.congr_fun (hr a).fderiv_eq (H.family.outerChartWide.rotDir a (u, e.1.1) p)
  unfold SeedTaperAtlas.model
  dsimp only
  rw [hR.fderiv_eq, hR.eq_of_nhds, Finset.sum_congr rfl fun a _ ↦ hrr a]
  rfl

end SeedTaperHistory

end NLW
