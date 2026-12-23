module

public import NLW.Acoustic.OuterChartDataWideAtlas
public import NLW.Acoustic.OuterChartDataModelScaled
public import NLW.Acoustic.SeedTaperInwardWave
import all NLW.Acoustic.SeedTaperPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow part of the inward potential on charts about all points

Section 3.4, (3.31), (3.30). The slow part of the inward potential of a history is the radial
potential plus `ε²` times the sum of the slow coefficients. It is a function on the whole sphere
without fast angles. On the charts of radius `5 d₁` about all points, `ε²` times its model residual
belongs to the class if `ℓ > 0` (`ℓ` is the constant `L₀` of (2.5)) and its velocity is at least
`1/2` there.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

/-- A function of the radius only which belongs to the class on one family of charts belongs to
the class on every family of charts with the same parameters and the same radial interval. -/
theorem outerChart_radial_transfer {ι K K' : Type*} {W : SeedTaperWindow K}
    {W' : SeedTaperWindow K'} {g : ι → ℝ → ℝ} {b : K → ι} {b' : K' → ι}
    (h : SeedTaperClass W fun k q ↦ g (b k) q.1.1) (hhi : W'.hi = W.hi)
    (hk : ∀ k', ∃ k, b k = b' k' ∧ W'.lo k' = W.lo k ∧ (W.disk k).Nonempty) :
    SeedTaperClass W' fun k q ↦ g (b' k) q.1.1 := by
  -- Every point is a translate of a point of the first window with the same radius.
  have key (k' : K') (q : Lift) (hq : q ∈ W'.dom k') : ∃ k, b k = b' k' ∧ ∃ q₀ ∈ W.dom k,
      ∃ v : Lift, v.1.1 = 0 ∧ q₀ + v = q := by
    obtain ⟨k, hb, hlo, y, hy⟩ := hk k'
    have hx := hq.1.1
    rw [hlo, hhi] at hx
    refine ⟨k, hb, ((q.1.1, y), 0), ⟨⟨hx, hy⟩, mem_univ _⟩, q - ((q.1.1, y), 0), sub_self _,
      add_sub_cancel _ _⟩
  have hinv (i : ι) (v : Lift) (hv : v.1.1 = 0) :
      (fun x : Lift ↦ g i (x + v).1.1) = fun x ↦ g i x.1.1 := funext fun x ↦ by
    change g i (x.1.1 + v.1.1) = _
    rw [hv, add_zero]
  intro n
  obtain ⟨hr, C, hC, a, hb⟩ := h n
  refine ⟨⟨fun k' q hq ↦ ?_, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩, C, hC, a,
    fun k' q hq j hj ↦ ?_⟩
  · obtain ⟨k, hkb, q₀, hq₀, v, hv, rfl⟩ := key k' q hq
    have h₁ : ContDiffAt ℝ ∞ (fun x : Lift ↦ g (b k) x.1.1) (q₀ + v + -v) := by
      rw [add_neg_cancel_right]
      exact hr.contDiffAt hq₀
    have h₂ := h₁.comp (f := fun x : Lift ↦ x + -v) (q₀ + v) (contDiffAt_id.add contDiffAt_const)
    have h₃ : ((fun x : Lift ↦ g (b k) x.1.1) ∘ fun x : Lift ↦ x + -v) =
        fun x ↦ g (b k) x.1.1 := hinv (b k) (-v) (by change -v.1.1 = 0; rw [hv, neg_zero])
    rw [h₃, hkb] at h₂
    exact h₂.contDiffWithinAt
  · obtain ⟨k, hkb, q₀, hq₀, v, hv, rfl⟩ := key k' q hq
    have h₁ := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x : Lift ↦ g (b k) x.1.1) j v q₀
    rw [hinv (b k) v hv, hkb] at h₁
    have h₂ := hb k q₀ hq₀ j hj
    have h₃ : W'.wt (q₀ + v) = W.wt q₀ := by
      change 1 + W'.hi - (q₀.1.1 + v.1.1) = 1 + W.hi - q₀.1.1
      rw [hhi, hv, add_zero]
    dsimp only at h₂
    rw [hkb] at h₂
    rw [h₃, ← h₁]
    exact h₂

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The sum of the slow coefficients as a function of the null height and the point. -/
@[expose] def outerChartSlowValue (u : H.Index) (z : ℝ × Space) : ℝ :=
  ∑ m ∈ Finset.range (r + 1), u.eps ^ m * ((H.stage u r).slow () m).value z

/-- The slow part of the inward potential on the cover. -/
@[expose] def outerChartSlowInward (u : H.Index) (z : Cover) : ℝ :=
  H.radialPotential u z.2.1 + u.eps ^ 2 * H.outerChartSlowValue u z.2

/-- The slow part of the inward potential on the charts about all points. -/
@[expose] def outerChartSlowPotential : H.Index × UnitSphere → Lift → ℝ :=
  H.family.outerChartWide.coverPull H.outerChartSlowInward

/-- The correction in the slow part, in the scaled variable. -/
@[expose] def outerChartSlowCorr (k : H.Index × UnitSphere) (q : Lift) : ℝ :=
  H.outerChartSlowValue k.1
    (1 + k.1.eps * q.1.1, (H.family.outerChartWide.point k q.1.2 : Space))

/-- The scaled velocity of the slow part. -/
@[expose] def outerChartSlowWave (k : H.Index × UnitSphere) (q : Lift) : ℝ :=
  k.1.eps⁻¹ * (H.radialVelocity k.1 (1 + k.1.eps * q.1.1) - 1) +
    2 * seedTaperDir seedTaperNull H.outerChartSlowCorr k q

private theorem slow_weight {m : ℕ} {u : H.Index} {C X t : ℝ} (hC : 0 ≤ C)
    (h : |X| ≤ C * u.lossScale ^ (8 * m + 2) / (1 + t / u.lossScale ^ 2) ^ 0) :
    u.eps ^ ((m : ℝ) + 1 / 2) * |X| ≤ C := by
  have he := u.eps_pos
  rw [pow_zero, div_one] at h
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg he.le _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_of_le_one_right hC ?_
  rw [SeedTaperIndex.lossScale, ← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
  refine Real.rpow_le_one he.le (H.scales u).eps_le_one ?_
  have h₂ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  linarith only [h₂]

private theorem slow_coeff_class {m : ℕ} (hm : m ≤ r) :
    SeedTaperClass H.family.outerChartWide.toSeedTaperWindow fun k q ↦
      k.1.eps ^ ((m : ℝ) + 1 / 2) * ((H.stage k.1 r).slow () m).value
        (1 + k.1.eps * q.1.1, (H.family.outerChartWide.point k q.1.2 : Space)) := by
  choose C hC _ hb using fun n ↦ H.weighted n 0 0 0
  refine H.family.outerChartWide_slow_class H.family_wide (a := fun u ↦ u.start) (fun u ↦ ?_)
    (G := fun u z ↦ u.eps ^ ((m : ℝ) + 1 / 2) * ((H.stage u r).slow () m).value z)
    (fun u ↦ contDiffOn_const.mul ((H.stage u r).slow () m).smooth) hC
    fun n u l w hw t ht y ↦ ?_
  · have h₁ := (H.scales u).start_le
    have h₂ := u.eps_pos
    change u.start ≤ 1 - 2 * u.eps
    linarith only [h₁, h₂]
  · have h₁ (x : UnitSphere) : iteratedDerivWithin l (fun s ↦ u.eps ^ ((m : ℝ) + 1 / 2) *
        ((H.stage u r).slow () m).value (s, (x : Space))) (Ici u.start) t =
          u.eps ^ ((m : ℝ) + 1 / 2) * iteratedDerivWithin l (fun s ↦
            ((H.stage u r).slow () m).value (s, (x : Space))) (Ici u.start) t := by
      refine iteratedDerivWithin_const_mul ht (uniqueDiffOn_Ici _) _ ?_
      have hmaps : MapsTo (fun s : ℝ ↦ (s, (x : Space))) (Ici u.start)
          (Ici u.start ×ˢ (univ : Set Space)) := fun _ hs ↦ ⟨hs, mem_univ _⟩
      have h₂ : ContDiffWithinAt ℝ ∞ (fun s : ℝ ↦ ((H.stage u r).slow () m).value
          (s, (x : Space))) (Ici u.start) t :=
        (((H.stage u r).slow () m).smooth (t, (x : Space)) ⟨ht, mem_univ _⟩).comp t
          (contDiff_id.prodMk contDiff_const).contDiffWithinAt hmaps
      exact h₂.of_le (by simp)
    simp only [h₁]
    rw [scaledSphereWord_const_mul]
    beta_reduce
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos u.eps_pos _)]
    exact H.slow_weight (hC n) (hb n r le_rfl u m hm l w hw t ht y)

private theorem slow_half_good : H.family.outerChartWide.Good
    fun k q ↦ k.1.eps ^ (1 / 2 : ℝ) * H.outerChartSlowCorr k q := by
  refine ⟨?_, fun u x _ v ↦ u.eps ^ (1 / 2 : ℝ) *
    H.outerChartSlowValue u (1 + u.eps * x, (v : Space)), fun _ _ _ ↦ rfl⟩
  refine (SeedTaperClass.sum (Finset.range (r + 1)) fun m hm ↦
    H.slow_coeff_class (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).congr fun k q _ ↦ ?_
  dsimp only
  unfold outerChartSlowCorr outerChartSlowValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_assoc, Real.rpow_add k.1.eps_pos, Real.rpow_natCast, mul_comm (k.1.eps ^ m)]

private theorem half_good : H.family.outerChartWide.Good
    fun (k : H.Index × UnitSphere) (_ : Lift) ↦ k.1.eps ^ (1 / 2 : ℝ) :=
  ⟨seedTaperClass_const (C := 1) fun k ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos k.1.eps_pos _)]
    exact Real.rpow_le_one k.1.eps_pos.le (H.scales k.1).eps_le_one (by norm_num),
      H.family.outerChartWide.global_const fun u ↦ u.eps ^ (1 / 2 : ℝ)⟩

private theorem half_mul_half (u : H.Index) : u.eps ^ (1 / 2 : ℝ) * u.eps ^ (1 / 2 : ℝ) = u.eps := by
  rw [← Real.rpow_add u.eps_pos, add_halves, Real.rpow_one]

private theorem slow_corr_good : H.family.outerChartWide.Good
    fun k q ↦ k.1.eps * H.outerChartSlowCorr k q :=
  (H.half_good.mul H.slow_half_good).congr fun k q _ ↦ by
    dsimp only
    rw [← mul_assoc, H.half_mul_half]

private theorem reg_of_mul {F : H.Index × UnitSphere → Lift → ℝ}
    (h : H.family.outerChartWide.Good fun k q ↦ k.1.eps * F k q) :
    SeedTaperReg H.family.outerChartWide.toSeedTaperWindow F := by
  have h₁ : SeedTaperReg H.family.outerChartWide.toSeedTaperWindow
      fun (k : H.Index × UnitSphere) (_ : Lift) ↦ (k.1.eps)⁻¹ :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  exact (h₁.mul h.reg).congr fun k q _ ↦ (inv_mul_cancel_left₀ k.1.eps_pos.ne' _).symm

/-- The radial part of the velocity is `1 + O(ε)`. -/
private theorem radial_good (hℓ : 0 < seedTaperEll N Λ aStar) :
    H.family.outerChartWide.Good fun k q ↦
      k.1.eps⁻¹ * (H.radialVelocity k.1 (1 + k.1.eps * q.1.1) - 1) := by
  have h₁ : H.family.atlas.Good fun k q ↦
      k.1.eps⁻¹ * (H.radialVelocity k.1 (1 + k.1.eps * q.1.1) - 1) :=
    ((H.family.atlas.good_radius.mul H.recip_good).neg.add
      ((SeedTaperAtlas.Good.eps H.family.atlas).mul
        ((H.radialDefect_good hℓ).mul H.recip_good))).congr fun k q hq ↦ H.radialVelocity_eq hq
  refine ⟨?_, H.family.outerChartWide.global_radial fun u x ↦
    u.eps⁻¹ * (H.radialVelocity u (1 + u.eps * x) - 1)⟩
  refine outerChart_radial_transfer (W' := H.family.outerChartWide.toSeedTaperWindow)
    (g := fun u x ↦ u.eps⁻¹ * (H.radialVelocity u (1 + u.eps * x) - 1))
    (b := fun k : H.family.ChartIndex ↦ k.1) (b' := fun k ↦ k.1) h₁.1 rfl fun k ↦ ?_
  refine ⟨⟨k.1, .inl ⟨0, (H.packet k.1).count_pos⟩⟩, rfl, rfl, 0, ?_⟩
  change frameChartPlanarNorm 0 < 5 * k.1.packetScale
  have h₂ : frameChartPlanarNorm (0 : ℝ × ℝ) ^ 2 = 0 := by
    rw [frameChart_pair_norm_sq]
    change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 0
    norm_num
  rw [pow_eq_zero_iff two_ne_zero |>.mp h₂]
  linarith only [(H.scales k.1).twenty_le]

/-- The scaled velocity of the slow part is `O(ε^(-1/2))` with all derivatives. -/
private theorem slow_wave_half_good (hℓ : 0 < seedTaperEll N Λ aStar) :
    H.family.outerChartWide.Good fun k q ↦
      k.1.eps ^ (1 / 2 : ℝ) * H.outerChartSlowWave k q := by
  have h₂ : H.family.outerChartWide.Good (seedTaperDir seedTaperNull fun k q ↦
      k.1.eps ^ (1 / 2 : ℝ) * H.outerChartSlowCorr k q) := H.slow_half_good.dirR
  refine ((H.half_good.mul (H.radial_good hℓ)).add
    ((SeedTaperAtlas.Good.const _ 2).mul h₂)).congr fun k q hq ↦ ?_
  dsimp only
  rw [seedTaperDir_const_mul (H.reg_of_mul H.slow_corr_good) (fun k ↦ k.1.eps ^ (1 / 2 : ℝ)) _ hq]
  unfold outerChartSlowWave
  ring

private theorem slow_wave_good (hℓ : 0 < seedTaperEll N Λ aStar) :
    H.family.outerChartWide.Good fun k q ↦ k.1.eps * H.outerChartSlowWave k q :=
  (H.half_good.mul (H.slow_wave_half_good hℓ)).congr fun k q _ ↦ by
    dsimp only
    rw [← mul_assoc, H.half_mul_half]

/-- The velocity of the slow part on the slices `|x| < 2` is `1 + O(ε^(1/2))`, uniformly over all
charts, if `ℓ > 0`. -/
theorem exists_outerChartSlowWave_le (hℓ : 0 < seedTaperEll N Λ aStar) : ∃ C, 0 ≤ C ∧
    ∀ k, ∀ q ∈ H.family.outerChartWide.dom k,
      |k.1.eps * H.outerChartSlowWave k q| ≤ C * k.1.eps ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, b, h⟩ := ((H.slow_wave_half_good hℓ).1 0).exists_abs_le
  refine ⟨C * 5 ^ b, by positivity, fun k q hq ↦ ?_⟩
  have h₁ := h k q hq
  have h₂ : H.family.outerChartWide.wt q ≤ 5 := by
    have h₃ : -2 < q.1.1 := hq.1.1.1
    change 1 + (2 : ℝ) - q.1.1 ≤ 5
    linarith only [h₃]
  have h₃ := pow_le_pow_left₀ (zero_le_one.trans (H.family.outerChartWide.one_le_wt hq)) h₂ b
  have h₄ := Real.rpow_nonneg k.1.eps_pos.le (1 / 2 : ℝ)
  have h₅ : k.1.eps * H.outerChartSlowWave k q = k.1.eps ^ (1 / 2 : ℝ) *
      (k.1.eps ^ (1 / 2 : ℝ) * H.outerChartSlowWave k q) := by
    rw [← mul_assoc, H.half_mul_half]
  rw [h₅, abs_mul, abs_of_nonneg h₄, mul_comm]
  exact mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left h₃ hC)) h₄

private theorem slow_inward_contDiffAt (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) {z : Cover}
    (hz : u.start < z.2.1) : ContDiffAt ℝ ∞ (H.outerChartSlowInward u) z := by
  have hκ : 0 < z.2.1 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (H.start_mem u).1).trans hz
  have h₁ : ContDiffAt ℝ ∞ (H.radialPotential u) z.2.1 :=
    (contDiffOn_inwardRadialPotential (H.scales u).alpha_pos
      (mul_pos (pow_pos u.eps_pos 2) hℓ) (H.slope_smooth u).1).contDiffAt (Ioi_mem_nhds hκ)
  have h₂ : ContDiffAt ℝ ∞ (H.outerChartSlowValue u) z.2 :=
    ContDiffAt.sum fun m _ ↦ contDiffAt_const.mul (((H.stage u r).slow () m).smooth.contDiffAt
      (prod_mem_nhds (Ici_mem_nhds hz) univ_mem))
  exact (h₁.comp (f := fun z : Cover ↦ z.2.1) z contDiffAt_snd.fst).add
    (contDiffAt_const.mul (h₂.comp (f := fun z : Cover ↦ z.2) z contDiffAt_snd))

private theorem wide_slab_mem {k : H.Index × UnitSphere} {q : Lift}
    (hq : q ∈ H.family.outerChartWide.dom k) :
    k.1.start < 1 + k.1.eps * q.1.1 ∧ 0 < 1 + k.1.eps * q.1.1 := by
  have h₁ : -2 < q.1.1 := hq.1.1.1
  have h₂ := mul_lt_mul_of_pos_left h₁ k.1.eps_pos
  have h₃ := (H.scales k.1).start_le
  have h₄ : k.1.start < 1 + k.1.eps * q.1.1 := by linarith only [h₂, h₃, k.1.eps_pos]
  exact ⟨h₄, ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (H.start_mem k.1).1).trans h₄⟩

/-- `ε²` times the model residual of the slow part belongs to the class on the charts about all
points, if `ℓ > 0` and the velocity of the slow part is at least `1/2`. -/
theorem outerChart_slow_model_good (hℓ : 0 < seedTaperEll N Λ aStar)
    (hlow : ∀ k, ∀ q ∈ H.family.outerChartWide.dom k,
      1 / 2 ≤ 1 + k.1.eps * H.outerChartSlowWave k q) :
    H.family.outerChartWide.Good fun k q ↦ k.1.eps ^ 2 *
      H.family.outerChartWide.model (fun u ↦ u.eps ^ 2 * seedTaperEll N Λ aStar)
        H.outerChartSlowPotential k (outerChartNearPoint k.1.eps q) := by
  have hsm : ∀ k, ∀ q ∈ H.family.outerChartWide.dom k, ContDiffAt ℝ ∞
      (H.outerChartSlowPotential k) (outerChartNearPoint k.1.eps q) := fun k q hq ↦
    (H.slow_inward_contDiffAt hℓ k.1 (z := H.family.outerChartWide.coverBack k
      (outerChartNearPoint k.1.eps q)) (H.wide_slab_mem hq).1).comp _
        (SeedTaperAtlas.contDiffAt_back hq.1.2)
  have hg (k : H.Index × UnitSphere) (q : Lift) (hq : q ∈ H.family.outerChartWide.dom k) :
      HasDerivAt (H.radialPotential k.1)
        (H.radialVelocity k.1 (1 + k.1.eps * q.1.1) / 2) (1 + k.1.eps * q.1.1) :=
    hasDerivAt_inwardRadialPotential (H.scales k.1).alpha_pos (mul_pos (pow_pos k.1.eps_pos 2) hℓ)
      (H.slope_smooth k.1).1 (H.wide_slab_mem hq).2
  have hcr := H.reg_of_mul H.slow_corr_good
  refine outerChart_model_near_good (A := H.family.outerChartWide)
    (G := H.outerChartSlowPotential) (corr := H.outerChartSlowCorr) (wave := H.outerChartSlowWave)
    (ρ := fun k x ↦ H.radialPotential k.1 (1 + k.1.eps * x)) (B := seedTaperEll N Λ aStar)
    (fun u ↦ ?_) hsm (fun k q hq ↦ ?_) hcr (H.reg_of_mul (H.slow_wave_good hℓ))
    (fun _ _ _ ↦ rfl) (fun k q hq ↦ ?_) H.slow_corr_good (H.slow_wave_good hℓ) hlow
  · have h₁ := pow_le_one₀ (n := 2) u.eps_pos.le (H.scales u).eps_le_one
    rw [abs_of_pos (mul_pos (pow_pos u.eps_pos 2) hℓ)]
    exact mul_le_of_le_one_left hℓ.le h₁
  · have h₁ : HasDerivAt (fun x : ℝ ↦ 1 + k.1.eps * x) k.1.eps q.1.1 := by
      have h₂ := ((hasDerivAt_id' q.1.1).const_mul k.1.eps).const_add 1
      rwa [mul_one] at h₂
    exact ((hg k q hq).comp q.1.1 h₁).differentiableAt
  · have h₁ := outerChart_velocity_near (A := H.family.outerChartWide)
      (G := H.outerChartSlowPotential) (g := fun k ↦ H.radialPotential k.1) hcr
      (fun _ _ _ ↦ rfl) hq (hsm k q hq) (hg k q hq)
    refine h₁.trans ?_
    change _ = 1 + k.1.eps * H.outerChartSlowWave k q
    unfold outerChartSlowWave
    rw [mul_add, mul_inv_cancel_left₀ k.1.eps_pos.ne']
    change 2 * (_ / 2) + 2 * k.1.eps * _ = _
    ring

end SeedTaperHistory

end NLW
