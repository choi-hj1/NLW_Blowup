module

public import NLW.Radial.WaveActualCoefficientExpansion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient near a point

Lemma 6.2. The reciprocal of the velocity `R^app = R_b + ε q + e + t` is expanded near a point.
Under the bounds and smallness conditions of the theorem, the derivatives of the large coefficient
`χ (1/R_b - 1/R^app)` are at most a constant times `ε + E`, where `E = ε² K² D₁⁸ + ε² K³ + ε L K³ +
ε³ K²`, and its derivative in `x` is `ε χ κ² ∂ₓ q` up to a constant times `ε^(15/8) + E`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The radial coordinate `κ = 1 + ε x` as a function of all variables. -/
@[expose] noncomputable def waveActualKappa (ε : ℝ) (w : InwardSpherePoint) : ℝ := 1 + ε * w.1

/-- The total error of the reciprocal expansion. -/
@[expose] noncomputable def waveActualError (ε K D₁ L : ℝ) : ℝ :=
  ε ^ 2 * K ^ 2 * D₁ ^ 8 + ε ^ 2 * K ^ 3 + ε * L * K ^ 3 + ε ^ 3 * K ^ 2

/-- The large coefficient `χ (1/R_b - 1/(R_b + V))`. -/
@[expose] noncomputable def waveActualLarge (χ Rb V : InwardSpherePoint → ℝ)
    (w : InwardSpherePoint) : ℝ := χ w * (1 / Rb w - 1 / (Rb w + V w))

private theorem velocity_ne {A ε K D₁ L κ Rb q e t c : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hK : 0 ≤ K) (hc : 1 ≤ c) (hsmall : ε * D₁ ^ 8 ≤ 1)
    (hb : A * (L * K) + c * (A * K) * (3 * A * ε) ≤ 1 / 2) (hκK : |κ| ≤ A * K)
    (hr : |κ * Rb - 1| ≤ A * (L * K)) (hq : |q| ≤ A) (he : |e| ≤ A * (ε ^ 2 * D₁ ^ 8))
    (ht : |t| ≤ A * ε ^ 3) : Rb ≠ 0 ∧ Rb + (ε * q + e + t) ≠ 0 := by
  have hA₀ := zero_le_one.trans hA
  have h₁ : |ε * q + e + t| ≤ 3 * A * ε := by
    have h₂ : |ε * q| ≤ A * ε := by
      rw [abs_mul, abs_of_pos hε, mul_comm]
      exact mul_le_mul_of_nonneg_right hq hε.le
    have h₃ : A * (ε ^ 2 * D₁ ^ 8) ≤ A * ε := by
      calc
        _ = A * ε * (ε * D₁ ^ 8) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
    have h₄ : A * ε ^ 3 ≤ A * ε :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hε.le hε₁ (by norm_num)) hA₀
    refine (abs_add_three _ _ _).trans ?_
    linarith only [h₂, he.trans h₃, ht.trans h₄]
  have h₅ : |κ * (ε * q + e + t)| ≤ c * (A * K) * (3 * A * ε) := by
    rw [abs_mul]
    refine (mul_le_mul hκK h₁ (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc c]
    exact le_mul_of_one_le_left (by positivity) hc
  have h₆ : 0 ≤ c * (A * K) * (3 * A * ε) := (abs_nonneg _).trans h₅
  have h₇ : 0 < κ * Rb := by linarith only [(abs_le.1 hr).1, hb, h₆]
  have h₈ : 0 < κ * (Rb + (ε * q + e + t)) := by
    rw [mul_add]
    linarith only [(abs_le.1 hr).1, hb, (abs_le.1 h₅).1]
  exact ⟨fun h => by rw [h, mul_zero] at h₇; exact lt_irrefl _ h₇,
    fun h => by rw [h, mul_zero] at h₈; exact lt_irrefl _ h₈⟩

private theorem exists_reciprocal (m : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ {ε K D₁ L : ℝ} {z : InwardSpherePoint} {χ κ Rb q e t : InwardSpherePoint → ℝ},
      0 < ε → ε ≤ 1 → 1 ≤ K → 0 < L → 1 ≤ D₁ → ε * D₁ ^ 8 ≤ 1 →
      2 * A * (L * K) + 2 ^ m * (2 * A * K) * (3 * (2 * A) * ε) ≤ 1 / 2 → 0 < κ z →
      WaveActualJet m χ z A → WaveActualJet m κ z (A * K) →
      WaveActualJet m (fun w => κ w * Rb w - 1) z (A * (L * K)) →
      (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ Rb w) → WaveActualJet m q z A →
      WaveActualJet m e z (A * (ε ^ 2 * D₁ ^ 8)) → WaveActualJet m t z (A * ε ^ 3) →
      WaveActualJet m (fun w => χ w * (1 / Rb w - 1 / (Rb w + (ε * q w + e w + t w))) -
        ε * (χ w * κ w ^ 2 * q w)) z (C * waveActualError ε K D₁ L) ∧
      ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun w => χ w * (1 / Rb w - 1 / (Rb w +
        (ε * q w + e w + t w)))) w := by
  obtain ⟨C, hC, h⟩ := exists_seed_wave_reciprocal_jet_bound (E := InwardSpherePoint) m (2 * A)
    (by linarith only [hA])
  refine ⟨C, hC, ?_⟩
  intro ε K D₁ L z χ κ Rb q e t hε hε₁ hK hL hD hsmall hsmall' hκz hχ hκ hrad hRb hq he ht
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hD₀ : 0 < D₁ := zero_lt_one.trans_le hD
  have h₁ := (((((hχ.eventually_seedWaveJetBound hA₀).and
    (hκ.eventually_seedWaveJetBound (mul_pos hA₀ hK₀))).and
      (hrad.eventually_seedWaveJetBound (by positivity))).and
        (hq.eventually_seedWaveJetBound hA₀)).and
          (he.eventually_seedWaveJetBound (by positivity))).and
            (ht.eventually_seedWaveJetBound (by positivity))
  have h₂ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ Rb w ∧ 0 < κ w :=
    hRb.and (hκ.contDiffAt.continuousAt.eventually (Ioi_mem_nhds hκz))
  obtain ⟨V, hV, hVs⟩ := (eventually_smallSets.1 (h₁.and h₂.smallSets))
  obtain ⟨U, hUV, ho, hz⟩ := mem_nhds_iff.1 hV
  obtain ⟨⟨⟨⟨⟨⟨h₃, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩ := hVs U hUV
  have two (B : ℝ) : 2 * (A * B) = 2 * A * B := (mul_assoc _ _ _).symm
  have h₁₀ := h (s := U) (χ := χ) (κ := κ) (Rb := Rb) (q := q) (e := e) (t := t) (K := K)
    (D₁ := D₁) (L := L) ho.uniqueDiffOn hε hε₁ hK₀.le hL.le hsmall hsmall' (fun w hw => (h₉ w hw).2)
    (h₃ ho).1 (h₄ ho).1 (fun w hw => (h₉ w hw).1.contDiffWithinAt) (h₆ ho).1 (h₇ ho).1 (h₈ ho).1
    (h₃ ho).2 (by simpa only [two] using (h₄ ho).2) (by simpa only [two] using (h₅ ho).2)
    (h₆ ho).2 (by simpa only [two] using (h₇ ho).2) (by simpa only [two] using (h₈ ho).2)
  have val {f : InwardSpherePoint → ℝ} {B : ℝ} (hf : SeedWaveJetBound m U f B) {w}
      (hw : w ∈ U) : |f w| ≤ B := by
    simpa only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hf 0 (Nat.zero_le _) w hw
  have hne (w) (hw : w ∈ U) := velocity_ne (A := 2 * A) (c := 2 ^ m) (by linarith only [hA]) hε hε₁
    hK₀.le (one_le_pow₀ one_le_two) hsmall hsmall'
    ((val (h₄ ho).2 hw).trans_eq (two _)) ((val (h₅ ho).2 hw).trans_eq (two _)) (val (h₆ ho).2 hw)
    ((val (h₇ ho).2 hw).trans_eq (two _)) ((val (h₈ ho).2 hw).trans_eq (two _))
  have hRs : ContDiffOn ℝ ∞ Rb U := fun w hw => (h₉ w hw).1.contDiffWithinAt
  have hP : ContDiffOn ℝ ∞ (fun w => χ w * (1 / Rb w - 1 / (Rb w +
      (ε * q w + e w + t w)))) U :=
    (h₃ ho).1.mul ((contDiffOn_const.div hRs fun w hw => (hne w hw).1).sub
      (contDiffOn_const.div (hRs.add (((contDiffOn_const.mul (h₆ ho).1).add (h₇ ho).1).add
        (h₈ ho).1)) fun w hw => (hne w hw).2))
  exact ⟨WaveActualJet.of_seedWaveJetBound ho (hP.sub (contDiffOn_const.mul
    (((h₃ ho).1.mul ((h₄ ho).1.pow 2)).mul (h₆ ho).1))) h₁₀ hz,
    eventually_of_mem (ho.mem_nhds hz) fun w hw => hP.contDiffAt (ho.mem_nhds hw)⟩

/-- The derivatives of `κ`. -/
theorem waveActualJet_kappa {ε B : ℝ} (n : ℕ) {z : InwardSpherePoint}
    (hκ : |waveActualKappa ε z| ≤ B) (hε : |ε| ≤ B) :
    WaveActualJet n (waveActualKappa ε) z B := by
  refine WaveActualJet.of_iteratedDeriv (φ := fun t => 1 + ε * t)
    (Eventually.of_forall fun s => by fun_prop) fun j _ => ?_
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hκ
  | succ j =>
    have h : deriv (fun t : ℝ => 1 + ε * t) = fun _ => ε := funext fun t => by
      have h₁ := ((hasDerivAt_id' t).const_mul ε).const_add 1
      rw [mul_one] at h₁
      exact h₁.deriv
    rw [iteratedDeriv_succ', h, iteratedDeriv_const]
    split_ifs
    · exact hε
    · rw [abs_zero]
      exact (abs_nonneg _).trans hκ

theorem waveActualRadial_kappa (ε : ℝ) (z : InwardSpherePoint) :
    waveActualRadial (waveActualKappa ε) z = ε := by
  have h : HasFDerivAt (waveActualKappa ε) (ε • ContinuousLinearMap.fst ℝ ℝ (Space × (ℝ × ℝ))) z :=
    ((ContinuousLinearMap.fst ℝ ℝ (Space × (ℝ × ℝ))).hasFDerivAt.const_mul ε).const_add 1
  rw [waveActualRadial, h.fderiv]
  change ε * 1 = ε
  rw [mul_one]

/-- The radial factors of the large coefficient near a point: the left cutoff `χ` and the radial
velocity `R_b`. -/
structure WaveActualFactors (m : ℕ) (A ε K L : ℝ) (χ Rb : InwardSpherePoint → ℝ)
    (z : InwardSpherePoint) : Prop where
  left : WaveActualJet m χ z A
  left_radial : |waveActualRadial χ z| ≤ A * ε ^ (7 / 8 : ℝ)
  ratio : WaveActualJet m (fun w => waveActualKappa ε w * Rb w - 1) z (A * (L * K))
  smooth : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ Rb w

section Local

variable {m r : ℕ} {A ε D₁ β K L : ℝ} {T h c Q χ Rb : InwardSpherePoint → ℝ}
  {f : ℕ → InwardSpherePoint → ℝ} {z : InwardSpherePoint}

/-- The first approximation `χ κ² q` of the large coefficient. -/
@[expose] noncomputable def waveActualFirst (ε : ℝ) (χ T c : InwardSpherePoint → ℝ)
    (f : ℕ → InwardSpherePoint → ℝ) (w : InwardSpherePoint) : ℝ :=
  χ w * waveActualKappa ε w ^ 2 * waveActualLeading T c f w

private theorem first_jet (H : WaveActualLocal m r A ε D₁ β T h c Q f z)
    (hχ : WaveActualJet m χ z A) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hκ : 1 / 2 ≤ waveActualKappa ε z)
    (hβκ : β * waveActualKappa ε z ^ 2 ≤ 1) :
    WaveActualJet m (waveActualFirst ε χ T c f) z (8 * (2 ^ m) ^ 6 * A ^ 4) := by
  have hA := H.taper.nonneg
  have hκ₀ : 0 < waveActualKappa ε z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  have h₁ := waveActualJet_kappa m (B := 2 * waveActualKappa ε z) (ε := ε) (z := z)
    (by rw [abs_of_pos hκ₀]; linarith only [hκ₀])
    (by rw [abs_of_pos hε]; linarith only [hε₁, hκ])
  have h₂ := (hχ.mul (h₁.mul h₁)).mul H.leading
  refine (h₂.congr (Eventually.of_forall fun w => ?_)).mono ?_
  · rw [waveActualFirst, pow_two]
  · calc
      _ = 8 * (2 ^ m) ^ 6 * A ^ 4 * (β * waveActualKappa ε z ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hβκ

/-- The derivative in `x` of the first approximation: up to an error of order `ε^(7/8)` it falls
on the fast coefficient. -/
private theorem radial_first (H : WaveActualLocal m r A ε D₁ β T h c Q f z)
    (hχ : WaveActualJet m χ z A) (hχ₁ : |waveActualRadial χ z| ≤ A * ε ^ (7 / 8 : ℝ))
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hκ : 1 / 2 ≤ waveActualKappa ε z)
    (hβκ : β * waveActualKappa ε z ^ 2 ≤ 1) :
    |waveActualRadial (waveActualFirst ε χ T c f) z - χ z * waveActualKappa ε z ^ 2 *
      (c z * T z * (2 * waveActualRadial (waveActualRadial (f 0)) z))| ≤
        12 * 2 ^ (m + 1) * A ^ 4 * ε ^ (7 / 8 : ℝ) := by
  have hA := H.taper.nonneg
  set k := waveActualKappa ε z with hk
  have hk₀ : 0 < k := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  have hη : ε ≤ ε ^ (7 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num : (7 / 8 : ℝ) ≤ 1)
  have hη₀ := hε.le.trans hη
  have hF := ((H.fast 0 (by omega)).of_le (by omega : m + 1 + 1 ≤ m + 2)).radial
  have dχ := hχ.contDiffAt.differentiableAt (by simp)
  have dT := H.taper.contDiffAt.differentiableAt (by simp)
  have dc := H.cutoff.contDiffAt.differentiableAt (by simp)
  have dF := hF.contDiffAt.differentiableAt (by simp)
  have dκ : DifferentiableAt ℝ (waveActualKappa ε) z :=
    ((waveActualJet_kappa 0 (B := max |k| |ε|) (le_max_left _ _) (le_max_right _ _)).contDiffAt
      ).differentiableAt (by simp)
  have e₁ : waveActualFirst ε χ T c f = fun w => (χ w * (waveActualKappa ε w *
      waveActualKappa ε w)) * ((c w * T w) * (2 * waveActualRadial (f 0) w)) := funext fun w => by
    rw [waveActualFirst, waveActualLeading, pow_two]
  have d₁ : DifferentiableAt ℝ (fun w => waveActualKappa ε w * waveActualKappa ε w) z := dκ.mul dκ
  have d₂ : DifferentiableAt ℝ (fun w => χ w * (waveActualKappa ε w * waveActualKappa ε w)) z :=
    dχ.mul d₁
  have d₃ : DifferentiableAt ℝ (fun w => c w * T w) z := dc.mul dT
  have d₄ : DifferentiableAt ℝ (fun w => 2 * waveActualRadial (f 0) w) z := dF.const_mul 2
  have d₅ : DifferentiableAt ℝ (fun w => (c w * T w) * (2 * waveActualRadial (f 0) w)) z :=
    d₃.mul d₄
  rw [e₁, waveActualRadial_mul d₂ d₅, waveActualRadial_mul d₃ d₄, waveActualRadial_mul dχ d₁,
    waveActualRadial_mul dκ dκ, waveActualRadial_mul dc dT, waveActualRadial_const_mul dF,
    H.cutoff_radial.self_of_nhds, waveActualRadial_kappa, ← hk]
  have v₁ := hF.abs_le
  have v₂ := H.cutoff.abs_le
  have v₃ := H.taper.abs_le
  have v₄ := hχ.abs_le
  have v₅ := H.taper_radial.abs_le
  rw [mul_zero, pow_zero, mul_one] at v₁
  set F := waveActualRadial (f 0) z
  have e₂ : χ z * (k * k) * (c z * T z * (2 * waveActualRadial (waveActualRadial (f 0)) z) +
      2 * F * (c z * waveActualRadial T z + T z * 0)) + c z * T z * (2 * F) *
        (χ z * (k * ε + k * ε) + k * k * waveActualRadial χ z) -
      χ z * k ^ 2 * (c z * T z * (2 * waveActualRadial (waveActualRadial (f 0)) z)) =
      2 * F * c z * (χ z * k ^ 2 * waveActualRadial T z + T z * χ z * (2 * k * ε) +
        T z * k ^ 2 * waveActualRadial χ z) := by ring
  rw [e₂]
  have b₁ : |χ z * k ^ 2 * waveActualRadial T z| ≤ A * k ^ 2 * (A * ε ^ (7 / 8 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right v₄ (sq_nonneg k))
      (v₅.trans (mul_le_mul_of_nonneg_left hη hA)) (abs_nonneg _) (by positivity)
  have b₂ : |T z * χ z * (2 * k * ε)| ≤ A * A * (4 * k ^ 2 * ε ^ (7 / 8 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k * ε)]
    refine mul_le_mul (mul_le_mul v₃ v₄ (abs_nonneg _) hA) (mul_le_mul ?_ hη hε.le (by positivity))
      (by positivity) (by positivity)
    nlinarith only [hκ, hk₀]
  have b₃ : |T z * k ^ 2 * waveActualRadial χ z| ≤ A * k ^ 2 * (A * ε ^ (7 / 8 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right v₃ (sq_nonneg k)) hχ₁ (abs_nonneg _)
      (by positivity)
  have b₄ : |2 * F * c z| ≤ 2 * (2 ^ (m + 1) * (A * β)) * A := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left v₁ zero_le_two) v₂ (abs_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans v₁))
  rw [abs_mul]
  calc
    _ ≤ 2 * (2 ^ (m + 1) * (A * β)) * A * (A * k ^ 2 * (A * ε ^ (7 / 8 : ℝ)) +
        A * A * (4 * k ^ 2 * ε ^ (7 / 8 : ℝ)) + A * k ^ 2 * (A * ε ^ (7 / 8 : ℝ))) :=
      mul_le_mul b₄ ((abs_add_three _ _ _).trans (add_le_add (add_le_add b₁ b₂) b₃))
        (abs_nonneg _) ((abs_nonneg _).trans b₄)
    _ = 12 * 2 ^ (m + 1) * A ^ 4 * ε ^ (7 / 8 : ℝ) * (β * k ^ 2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hβκ

/-- Lemma 6.2 and (5.7) near one point. Let `V` be the velocity of a correction whose factors have
the bounds `WaveActualLocal`, and let `χ`, `R_b` have the bounds `WaveActualFactors`. If the fast
coefficients have the decay `β` with `β κ² ≤ 1` and the numbers `ε`, `K`, `D₁`, `L` satisfy the two
smallness conditions, then the derivatives of order at most `m` of the large coefficient `χ (1/R_b -
1/(R_b + V))` are at most a constant times `ε` plus the error `waveActualError`, and its derivative
in `x` is `ε χ κ² c T (2 ∂ₓ² f₀)` up to a constant times `ε^(15/8)` plus that error. The constants
depend on `m`, `r` and the bound `A` only. -/
theorem exists_waveActual_local (m r : ℕ) (hm : 1 ≤ m) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∃ A' ≥ (1 : ℝ), ∀ {ε D₁ β K L : ℝ} {T h c Q χ Rb V : InwardSpherePoint → ℝ}
      {f : ℕ → InwardSpherePoint → ℝ} {z : InwardSpherePoint}, 0 < ε → ε ≤ 1 → 1 ≤ K → 0 < L →
      1 ≤ D₁ → ε * D₁ ^ 8 ≤ 1 →
      A' * (L * K) + 2 ^ m * (A' * K) * (3 * A' * ε) ≤ 1 / 2 →
      β ≤ 1 → β * waveActualKappa ε z ^ 2 ≤ 1 →
      1 / 2 ≤ waveActualKappa ε z → waveActualKappa ε z ≤ K →
      WaveActualLocal m r A ε D₁ β T h c Q f z → WaveActualFactors m A ε K L χ Rb z →
      V =ᶠ[𝓝 z] (fun w => 2 * ε⁻¹ * waveActualRadial (waveActualCorrection r ε T h c Q f) w) →
      WaveActualJet m (waveActualLarge χ Rb V) z (C * (ε + waveActualError ε K D₁ L)) ∧
      |waveActualRadial (waveActualLarge χ Rb V) z - ε * (χ z * waveActualKappa ε z ^ 2 *
        (c z * T z * (2 * waveActualRadial (waveActualRadial (f 0)) z)))| ≤
          C * (ε * ε ^ (7 / 8 : ℝ) + waveActualError ε K D₁ L) := by
  have hA₀ := zero_le_one.trans hA
  let q₀ : ℝ := 2 * (2 ^ m) ^ 3 * A ^ 3
  let t₀ : ℝ := 2 ^ (2 * m + 2) * A ^ 2
  let e₀ : ℝ := WaveActualLocal.cost m r A
  have hq₀ : 0 ≤ q₀ := by positivity
  have ht₀ : 0 ≤ t₀ := by positivity
  have he₀ : 0 ≤ e₀ := WaveActualLocal.cost_nonneg m r hA₀
  let A₁ : ℝ := A + q₀ + t₀ + e₀
  have hA₁ : 1 ≤ A₁ := by
    change 1 ≤ A + q₀ + t₀ + e₀
    linarith only [hA, hq₀, ht₀, he₀]
  obtain ⟨C, hC, hrec⟩ := exists_reciprocal m hA₁
  let C₁ : ℝ := 8 * (2 ^ m) ^ 6 * A ^ 4
  let C₂ : ℝ := 12 * 2 ^ (m + 1) * A ^ 4
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂ + C, by positivity, 2 * A₁, by linarith only [hA₁], ?_⟩
  intro ε D₁ β K L T h c Q χ Rb V f z hε hε₁ hK hL hD hsmall hsmall' hβ hβκ hκ hκK H F hV
  obtain ⟨e, he, heq⟩ := H.exists_velocity hε hD hβ hsmall
  have hK₀ := zero_le_one.trans hK
  have hκ₀ : 0 < waveActualKappa ε z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  have hE : 0 ≤ waveActualError ε K D₁ L := by
    unfold waveActualError
    positivity
  have hkap := waveActualJet_kappa m (B := K) (ε := ε) (z := z) (by rwa [abs_of_pos hκ₀])
    (by rw [abs_of_pos hε]; exact hε₁.trans hK)
  have hle₁ : A ≤ A₁ := by
    change A ≤ A + q₀ + t₀ + e₀
    linarith only [hq₀, ht₀, he₀]
  have hle₂ : q₀ ≤ A₁ := by
    change q₀ ≤ A + q₀ + t₀ + e₀
    linarith only [hA₀, ht₀, he₀]
  have hle₃ : t₀ ≤ A₁ := by
    change t₀ ≤ A + q₀ + t₀ + e₀
    linarith only [hA₀, hq₀, he₀]
  have hle₄ : e₀ ≤ A₁ := by
    change e₀ ≤ A + q₀ + t₀ + e₀
    linarith only [hA₀, hq₀, ht₀]
  obtain ⟨h₁, h₂⟩ := hrec (κ := waveActualKappa ε) hε hε₁ hK hL hD hsmall hsmall' hκ₀
    (F.left.mono hle₁) (hkap.mono (le_mul_of_one_le_left hK₀ hA₁))
    (F.ratio.mono (mul_le_mul_of_nonneg_right hle₁ (by positivity))) F.smooth
    ((H.leading.mono (mul_le_of_le_one_right hq₀ hβ)).mono hle₂)
    (he.mono (mul_le_mul_of_nonneg_right hle₄ (by positivity)))
    ((H.layerVelocity hε).mono (mul_le_mul_of_nonneg_right hle₃ (by positivity)))
  have h₃ : waveActualLarge χ Rb V =ᶠ[𝓝 z] fun w => χ w * (1 / Rb w - 1 / (Rb w +
      (ε * waveActualLeading T c f w + e w + waveActualLayerVelocity ε T Q w))) := by
    filter_upwards [hV, heq] with w hw hw'
    rw [waveActualLarge, hw, hw']
  have h₄ : WaveActualJet m (fun w => waveActualLarge χ Rb V w -
      ε * waveActualFirst ε χ T c f w) z (C * waveActualError ε K D₁ L) := h₁.congr (by
    filter_upwards [h₃] with w hw
    rw [hw, waveActualFirst])
  have h₅ := first_jet H F.left hε hε₁ hκ hβκ
  have h₆ : WaveActualJet m (waveActualLarge χ Rb V) z
      (C * waveActualError ε K D₁ L + ε * C₁) := by
    have h₇ := h₄.add (h₅.const_mul ε)
    rw [abs_of_pos hε] at h₇
    exact h₇.congr (Eventually.of_forall fun w => by ring)
  refine ⟨h₆.mono ?_, ?_⟩
  · have h₇ : 0 ≤ (C₂ + C) * ε := by positivity
    have h₈ : 0 ≤ (C₁ + C₂) * waveActualError ε K D₁ L := by positivity
    linarith only [h₇, h₈, show (C₁ + C₂ + C) * (ε + waveActualError ε K D₁ L) =
      C * waveActualError ε K D₁ L + ε * C₁ + (C₂ + C) * ε +
        (C₁ + C₂) * waveActualError ε K D₁ L by ring]
  · have h₇ := radial_first H F.left F.left_radial hε hε₁ hκ hβκ
    have h₈ : |waveActualRadial (fun w => waveActualLarge χ Rb V w -
        ε * waveActualFirst ε χ T c f w) z| ≤ C * waveActualError ε K D₁ L := by
      have h₉ := h₄.2 1 hm
      rw [norm_iteratedFDeriv_one] at h₉
      refine ((fderiv ℝ (fun w => waveActualLarge χ Rb V w - ε * waveActualFirst ε χ T c f w)
        z).le_opNorm (1, 0, 0)).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h₉
      simp [Prod.norm_def]
    have d₁ := h₆.contDiffAt.differentiableAt (by simp)
    have d₂ := h₅.contDiffAt.differentiableAt (by simp)
    have h₉ : waveActualRadial (fun w => waveActualLarge χ Rb V w -
        ε * waveActualFirst ε χ T c f w) z = waveActualRadial (waveActualLarge χ Rb V) z -
          ε * waveActualRadial (waveActualFirst ε χ T c f) z := by
      have h₁₀ := waveActualRadial_add d₁ (g := fun w => -ε * waveActualFirst ε χ T c f w)
        (d₂.const_mul (-ε))
      rw [waveActualRadial_const_mul d₂] at h₁₀
      rw [show (fun w => waveActualLarge χ Rb V w - ε * waveActualFirst ε χ T c f w) =
        fun w => waveActualLarge χ Rb V w + -ε * waveActualFirst ε χ T c f w from
          funext fun w => by ring, h₁₀]
      ring
    rw [h₉] at h₈
    set a := waveActualRadial (waveActualLarge χ Rb V) z
    set b := waveActualRadial (waveActualFirst ε χ T c f) z
    set d := χ z * waveActualKappa ε z ^ 2 *
      (c z * T z * (2 * waveActualRadial (waveActualRadial (f 0)) z))
    have h₁₀ : |ε * (b - d)| ≤ ε * (C₂ * ε ^ (7 / 8 : ℝ)) := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left h₇ hε.le
    have h₁₁ : 0 ≤ (C₁ + C) * (ε * ε ^ (7 / 8 : ℝ)) := by positivity
    have h₁₂ : 0 ≤ (C₁ + C₂) * waveActualError ε K D₁ L := by positivity
    calc
      _ = |(a - ε * b) + ε * (b - d)| := by congr 1; ring
      _ ≤ C * waveActualError ε K D₁ L + ε * (C₂ * ε ^ (7 / 8 : ℝ)) :=
        (abs_add_le _ _).trans (add_le_add h₈ h₁₀)
      _ ≤ _ := by linarith only [h₁₁, h₁₂, show (C₁ + C₂ + C) * (ε * ε ^ (7 / 8 : ℝ) +
        waveActualError ε K D₁ L) = C * waveActualError ε K D₁ L + ε * (C₂ * ε ^ (7 / 8 : ℝ)) +
          (C₁ + C) * (ε * ε ^ (7 / 8 : ℝ)) + (C₁ + C₂) * waveActualError ε K D₁ L by ring]

end Local

end NLW
