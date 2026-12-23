module

public import NLW.Acoustic.OuterSlowStartTrace
public import NLW.Acoustic.OuterExactQuietWave
import all NLW.Acoustic.OuterExactQuietWave
import all NLW.Acoustic.SeedTaperInwardWave
import NLW.Acoustic.OuterSlowStartRadial
import NLW.Acoustic.OuterExactQuietFast
import NLW.Acoustic.SeedTaperExpansion
import NLW.Acoustic.SeedTaperGraphMean
import NLW.Angular.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient `Γ` between the packets

Section 3.4 ((3.31), (3.35), Lemma 3.10) and Lemma 4.7(i). On the quiet window, where the outgoing
primitive vanishes and the fast coefficients are smaller than all powers of `ε`, the coefficient `Γ`
of the traces of a history is `-(2 L₀ + 2 ∂_κ Ḡ₀(1))` up to `ε ^ (1 / 2)` times a family of the
class of the window. Here `Ḡ₀` is the first slow coefficient (Proposition 3.9). The constants of
this class depend on the length of the history.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SeedTaperPacketFamily

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r}

/-- The radial derivatives of the slow coefficients of positive order without the factor `ε ^ (1 / 2)`. -/
@[expose] def outerSlowStartRateHalf (H : SeedTaperHistory hN hΛ aStar d r) (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  ∑ m ∈ Finset.range r, k.1.eps ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) * H.slowRate (m + 1) k q

theorem outerSlowStartRateHalf_good (H : SeedTaperHistory hN hΛ aStar d r) :
    H.family.atlas.Good H.outerSlowStartRateHalf :=
  SeedTaperAtlas.Good.sum _ fun m hm ↦ H.slowRate_good (m := m + 1) (by omega) (Finset.mem_range.mp hm)

theorem outerSlowStart_slowRateSum (H : SeedTaperHistory hN hΛ aStar d r) (k : H.family.ChartIndex) (q : Lift) :
    H.slowRateSum k q = H.slowRate 0 k q + k.1.eps ^ (1 / 2 : ℝ) * H.outerSlowStartRateHalf k q := by
  unfold slowRateSum outerSlowStartRateHalf
  rw [Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ H.rpow_split m _)

/-- The mean of a quiet family is quiet. -/
private theorem quiet_mean {δ : ℝ} {f : H.family.OuterExactQuietIndex δ → Lift → ℝ} (hf : H.family.OuterExactQuiet δ f) :
    H.family.OuterExactQuiet δ (seedTaperMean f) := fun A ↦
  ((hf A).mean).congr fun k q _ ↦ (seedTaperMean_const_mul (fun k ↦ (H.family.outerExactQuietEps δ k ^ A)⁻¹) f k q).symm

/-- Section 3.4, (3.35), and Lemma 4.7(i): the coefficient `Γ` on the quiet window. The bound `δ`
for `ε` depends on the history. The traces have the outgoing primitive, the charge and the inward
velocity of the history. -/
theorem exists_outerSlowStart_gap (H : SeedTaperHistory hN hΛ aStar d r) (hd : 0 < d)
    (hℓ : 0 < seedTaperEll N Λ aStar) : ∃ δ > (0 : ℝ), ∀ T : SeedTaperTraces H.family.atlas, H.OuterExactQuietTraces T 0 →
      (∀ (k : H.family.OuterExactQuietIndex δ), ∀ q ∈ (H.family.outerExactQuietWindow δ).dom k,
        T.outgoing k.1.1 q = 0) ∧
      ∃ Φ : H.family.OuterExactQuietIndex δ → Lift → ℝ, SeedTaperClass (H.family.outerExactQuietWindow δ) Φ ∧
        ∀ k, ∀ q ∈ (H.family.outerExactQuietWindow δ).dom k, T.gap k.1.1 ((0, q.1.2), q.2) =
          -(2 * seedTaperEll N Λ aStar) - 2 * H.slowRate 0 k.1.1 ((0, q.1.2), q.2) +
            k.1.1.1.eps ^ (1 / 2 : ℝ) * Φ k q := by
  obtain ⟨δ₁, hδ₁, hfast⟩ := H.exists_outerExactQuiet_fastPart hd
  obtain ⟨δ₂, hδ₂, hout⟩ := exists_outerExactQuiet_outgoing (N := N) (Λ := Λ) hN (by omega)
  obtain ⟨C₃, hC₃, δ₃, hδ₃, hrad⟩ := exists_outerSlowStart_radial hℓ
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun T hT ↦ ?_⟩
  set δ := min δ₁ (min δ₂ δ₃)
  have hzero (k : H.family.OuterExactQuietIndex δ) (q : Lift) (hq : q ∈ (H.family.outerExactQuietWindow δ).dom k) :
      T.outgoing k.1.1 q = 0 := by
    rw [hT.outgoing_eq]
    exact hout H.family ((min_le_right _ _).trans (min_le_left _ _)) k q hq
  refine ⟨hzero, ?_⟩
  have hf := fastWave_quiet (H := H) (δ := δ) fun m hm ↦ (hfast m hm).mono (min_le_left _ _)
  let W := H.family.outerExactQuietWindow δ
  let s (k : H.family.OuterExactQuietIndex δ) : ℝ := k.1.1.1.eps ^ (1 / 2 : ℝ)
  have hs₀ (k) : 0 < s k := Real.rpow_pos_of_pos k.1.1.1.eps_pos _
  have hs₁ (k) : s k ≤ 1 := Real.rpow_le_one k.1.1.1.eps_pos.le (H.scales k.1.1.1).eps_le_one (by norm_num)
  have hss (k) : s k * s k = k.1.1.1.eps := by
    change k.1.1.1.eps ^ (1 / 2 : ℝ) * k.1.1.1.eps ^ (1 / 2 : ℝ) = _
    rw [← Real.rpow_add k.1.1.1.eps_pos, add_halves, Real.rpow_one]
  let ρ (k : H.family.OuterExactQuietIndex δ) : ℝ :=
    (k.1.1.1.eps ^ 2)⁻¹ * (H.radialVelocity k.1.1.1 1 - 1) - 2 * seedTaperEll N Λ aStar
  have hprod {a b : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (h₂ : b ≤ 1) : a * b ≤ 1 := (mul_le_of_le_one_right h₀ h₂).trans h₁
  have hρ (k) : |(s k)⁻¹ * ρ k| ≤ C₃ := by
    have h₁ : |ρ k| ≤ C₃ * k.1.1.1.eps ^ 2 :=
      hrad H k.1.1.1 (k.2.1.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hs₀ k)), inv_mul_le_iff₀ (hs₀ k)]
    refine h₁.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hC₃
    rw [← hss k, sq]
    have h₂ : s k * s k * (s k * s k) = s k * (s k * s k * s k) := by ring
    rw [h₂]
    exact mul_le_of_le_one_right (hs₀ k).le (hprod (mul_pos (hs₀ k) (hs₀ k)).le
      (hprod (hs₀ k).le (hs₁ k) (hs₁ k)) (hs₁ k))
  let v2 (k : H.family.OuterExactQuietIndex δ) (q : Lift) : ℝ := T.value k.1.1 q * T.value k.1.1 q
  have hv2 : SeedTaperClass W v2 :=
    (T.value_good.1.outerExactQuiet_restrict (δ := δ)).mul (T.value_good.1.outerExactQuiet_restrict (δ := δ))
  let mf := seedTaperMean (fastWave (H := H) (δ := δ))
  have hmf : SeedTaperClass W fun k q ↦ (H.family.outerExactQuietEps δ k ^ 2)⁻¹ * mf k q := quiet_mean hf 2
  let Φ : H.family.OuterExactQuietIndex δ → Lift → ℝ := fun k q ↦ -((s k)⁻¹ * ρ k) -
    2 * seedTaperZero (fun k ↦ H.outerSlowStartRateHalf k.1.1) k q -
      s k * ((H.family.outerExactQuietEps δ k ^ 2)⁻¹ * mf k q) -
        s k * seedTaperZero (fun k ↦ T.mean k.1.1) k q + (s k * k.1.1.1.eps) * seedTaperMean v2 k q
  have hsc (k) : |s k| ≤ 1 := by rw [abs_of_pos (hs₀ k)]; exact hs₁ k
  have hΦ : SeedTaperClass W Φ := by
    have h₁ : SeedTaperClass W fun k _ ↦ -((s k)⁻¹ * ρ k) := (seedTaperClass_const (C := C₃) hρ).neg
    have h₂ : SeedTaperClass W (seedTaperZero fun k : H.family.OuterExactQuietIndex δ ↦ H.outerSlowStartRateHalf k.1.1) :=
      ((H.outerSlowStartRateHalf_good.1).outerExactQuiet_restrict (δ := δ)).outerExactQuiet_zero
    have h₃ : SeedTaperClass W (seedTaperZero fun k : H.family.OuterExactQuietIndex δ ↦ T.mean k.1.1) :=
      ((T.mean_good.1).outerExactQuiet_restrict (δ := δ)).outerExactQuiet_zero
    refine (((h₁.sub (h₂.const_mul (c := fun _ ↦ 2) (C := 2) fun _ ↦ by norm_num)).sub (hmf.const_mul hsc)).sub
      (h₃.const_mul hsc)).add (hv2.mean.const_mul (C := 1) fun k ↦ ?_)
    rw [abs_mul, abs_of_pos k.1.1.1.eps_pos]
    exact hprod (abs_nonneg _) (hsc k) (H.scales k.1.1.1).eps_le_one
  refine ⟨Φ, hΦ, fun k q hq ↦ ?_⟩
  have hε := k.1.1.1.eps_pos
  have hq' (α : Angles) : (q.1, α) ∈ W.dom k := ⟨hq.1, mem_univ _⟩
  have hy : q.1.2 ∈ H.family.atlas.disk k.1.1 := (k.2.2.2 q.1.2 hq.1.2).1
  have hquiet : T.OuterSlowStartQuiet k.1.1 q.1.2 := by
    filter_upwards [(W.disk_open k).mem_nhds hq.1.2] with y' hy' x hx θ
    exact hzero k ((x, y'), θ) ⟨⟨hx, hy'⟩, mem_univ _⟩
  have hc : T.charge = seedTaperCharge H.family.atlas T.outgoing := by rw [hT.charge_eq, hT.outgoing_eq]
  have hmean := SeedTaperTraces.outerSlowStart_mean_value hquiet hc hy q.2
  change angularMean (fun α ↦ -T.value k.1.1 ((0, q.1.2), α) + k.1.1.1.eps ^ 2 * T.value k.1.1 ((0, q.1.2), α) ^ 2) =
    T.gap k.1.1 ((0, q.1.2), q.2) + k.1.1.1.eps * T.mean k.1.1 ((0, q.1.2), q.2) at hmean
  let a : ℝ := -(k.1.1.1.eps⁻¹ * slowWave 0 k.1.1 q.1)
  have hval (α : Angles) : -T.value k.1.1 ((0, q.1.2), α) + k.1.1.1.eps ^ 2 * T.value k.1.1 ((0, q.1.2), α) ^ 2 =
      a + -k.1.1.1.eps⁻¹ * fastWave k (q.1, α) + k.1.1.1.eps ^ 2 * v2 k (q.1, α) := by
    have h₁ : T.wave k.1.1 ((0, q.1.2), α) = k.1.1.1.eps * T.value k.1.1 ((0, q.1.2), α) :=
      SeedTaperTraces.outerSlowStart_wave_zero hquiet (outerExactQuiet_dom (hq' α))
    have h₂ : T.wave k.1.1 ((0, q.1.2), α) = slowWave 0 k.1.1 q.1 + fastWave k (q.1, α) := wave_split hT (hq' α)
    have h₃ : T.value k.1.1 (q.1, α) = T.value k.1.1 ((0, q.1.2), α) :=
      T.value_zero k.1.1 _ (outerExactQuiet_dom (hq' α))
    have h₄ : T.value k.1.1 ((0, q.1.2), α) = k.1.1.1.eps⁻¹ * (slowWave 0 k.1.1 q.1 + fastWave k (q.1, α)) := by
      rw [← h₂, h₁, inv_mul_cancel_left₀ hε.ne']
    change _ = a + -k.1.1.1.eps⁻¹ * fastWave k (q.1, α) + k.1.1.1.eps ^ 2 *
      (T.value k.1.1 (q.1, α) * T.value k.1.1 (q.1, α))
    rw [h₃]
    simp only [a]
    linear_combination -h₄
  rw [funext hval, outerSlowStart_mean_affine (hf.toClass.reg.continuous_angles hq)
    (hv2.reg.continuous_angles hq)] at hmean
  have hslow : k.1.1.1.eps⁻¹ * slowWave 0 k.1.1 q.1 = ρ k + 2 * seedTaperEll N Λ aStar +
      2 * (H.slowRate 0 k.1.1 ((0, q.1.2), q.2) + s k * H.outerSlowStartRateHalf k.1.1 ((0, q.1.2), q.2)) := by
    have h₁ : H.slowRateSum k.1.1 ((0, q.1.2), 0) = H.slowRate 0 k.1.1 ((0, q.1.2), q.2) +
      s k * H.outerSlowStartRateHalf k.1.1 ((0, q.1.2), q.2) := H.outerSlowStart_slowRateSum k.1.1 _
    have h₂ : H.radialDefect k.1.1 ((0, q.1.2), 0) = ρ k + 2 * seedTaperEll N Λ aStar := by
      unfold radialDefect
      simp only [mul_zero, add_zero, one_mul, ρ]
      ring
    have h₃ : H.recip k.1.1 ((0, q.1.2), 0) = 1 := by
      unfold recip
      simp only [mul_zero, add_zero, inv_one]
    unfold slowWave
    rw [h₁, h₂, h₃, mul_one, mul_zero, sub_zero, inv_mul_cancel_left₀ hε.ne']
  have hsΦ : s k * Φ k q = -ρ k - 2 * (s k * H.outerSlowStartRateHalf k.1.1 ((0, q.1.2), q.2)) -
      k.1.1.1.eps⁻¹ * mf k q - k.1.1.1.eps * T.mean k.1.1 ((0, q.1.2), q.2) +
        k.1.1.1.eps ^ 2 * seedTaperMean v2 k q := by
    have h₁ : s k * (s k)⁻¹ = 1 := mul_inv_cancel₀ (hs₀ k).ne'
    have h₂ : k.1.1.1.eps * (k.1.1.1.eps ^ 2)⁻¹ = k.1.1.1.eps⁻¹ := by field_simp
    change s k * (-((s k)⁻¹ * ρ k) - 2 * H.outerSlowStartRateHalf k.1.1 ((0, q.1.2), q.2) -
      s k * ((k.1.1.1.eps ^ 2)⁻¹ * mf k q) - s k * T.mean k.1.1 ((0, q.1.2), q.2) +
        (s k * k.1.1.1.eps) * seedTaperMean v2 k q) = _
    linear_combination (-ρ k) * h₁ - mf k q * h₂ + (-((k.1.1.1.eps ^ 2)⁻¹ * mf k q) -
      T.mean k.1.1 ((0, q.1.2), q.2) + k.1.1.1.eps * seedTaperMean v2 k q) * hss k
  change _ = -(2 * seedTaperEll N Λ aStar) - 2 * H.slowRate 0 k.1.1 ((0, q.1.2), q.2) + s k * Φ k q
  rw [hsΦ]
  have hmean' : a + -k.1.1.1.eps⁻¹ * mf k q + k.1.1.1.eps ^ 2 * seedTaperMean v2 k q =
    T.gap k.1.1 ((0, q.1.2), q.2) + k.1.1.1.eps * T.mean k.1.1 ((0, q.1.2), q.2) := hmean
  simp only [a] at hmean'
  linear_combination -hmean' - hslow

end SeedTaperHistory

end NLW
