module

public import NLW.Acoustic.OuterOverlapCoeff
public import NLW.Acoustic.OuterExactQuietWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The traces of an inward history away from the packets

Proposition 3.9(iii) and Proposition 4.3(iv). On the quiet window of a history, that is at chart
positions away from the supports of the packets and for small `ε`, the outgoing primitive and the
charge vanish near `κ = 1`, and the scaled inward velocity, the correction of the graphs and the
inward potential at `κ = 1` are flat of every order.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

open SeedTaperPacketFamily

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r) {δ : ℝ}

/-- The chart of a disk of the quiet window. -/
@[expose] def outerOverlapQuietChart (δ : ℝ) (k : H.family.OuterExactQuietIndex δ) : H.family.ChartIndex := k.1.1

theorem outerOverlapQuiet_sub {T : SeedTaperTraces H.family.atlas} :
    OuterOverlapSub H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ) :=
  ⟨fun k ↦ (T.lo_eq k.1.1).symm, T.hi_eq.symm, fun k y hy ↦ (k.2.2.2 y hy).1⟩

variable {H}

/-- A quiet family is flat of every order. -/
theorem _root_.NLW.SeedTaperPacketFamily.OuterExactQuiet.outerOverlap_flat {f : H.family.OuterExactQuietIndex δ → Lift → ℝ}
    (hf : H.family.OuterExactQuiet δ f) (P a : ℕ) :
    OuterOverlapFlat (H.family.outerExactQuietWindow δ) (H.family.outerExactQuietEps δ) P a f :=
  ⟨hf.toClass, hf.dir _ a⟩

/-- The fast coefficients of the inward potential near `κ = 1` are quiet. -/
private theorem fast_quiet (hq : ∀ m ≤ r + 2, H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets (H.fastPart m) k.1.1) :
    H.family.OuterExactQuiet δ (fun k ↦ H.fastFirst k.1.1) ∧ H.family.OuterExactQuiet δ fun k ↦ H.fastNext k.1.1 := by
  have hτ : SeedTaperClass (H.family.outerExactQuietWindow δ) fun k ↦ H.family.taper k.1.1 :=
    (H.family.taper_class H.family_wide).outerExactQuiet_restrict
  have he (m : ℕ) (k : H.family.OuterExactQuietIndex δ) : |k.1.1.1.eps ^ m| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg k.1.1.1.eps_pos.le _)]
    exact pow_le_one₀ k.1.1.1.eps_pos.le (H.scales k.1.1.1).eps_le_one
  have h₂ : H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets H.fastRest k.1.1 := by
    refine (OuterExactQuiet.sum (Finset.range (r + 2)) (F := fun m k q ↦ k.1.1.1.eps ^ m *
      H.family.onPackets (H.fastPart (m + 1)) k.1.1 q) fun m hm ↦
        (hq (m + 1) (by have := Finset.mem_range.mp hm; omega)).const_mul (he m)).congr fun k q _ ↦ ?_
    obtain ⟨⟨⟨u, k | e⟩, c⟩, hc⟩ := k
    · rfl
    · change (0 : ℝ) = ∑ m ∈ Finset.range (r + 2), u.eps ^ m * 0
      simp only [mul_zero, Finset.sum_const_zero]
  exact ⟨((hq 0 (Nat.zero_le _)).class_mul hτ).congr fun k q _ ↦
    congrArg (H.family.taper k.1.1 q * ·) (H.axialEval_first k.1.1 q), h₂.class_mul hτ⟩

/-- The charge vanishes on the quiet window, where the outgoing primitive vanishes. -/
private theorem charge_zero {T : SeedTaperTraces H.family.atlas} (hT : H.OuterExactQuietTraces T 0)
    (hout : ∀ (k : H.family.OuterExactQuietIndex δ), ∀ q ∈ (H.family.outerExactQuietWindow δ).dom k,
      H.family.outgoing k.1.1 q = 0) {k : H.family.OuterExactQuietIndex δ} {q : Lift}
    (hq : q ∈ (H.family.outerExactQuietWindow δ).dom k) : T.charge k.1.1 q = 0 := by
  have hopen := (H.family.outerExactQuietWindow δ).isOpen_dom k
  have hz : (((0, q.1.2), q.2) : Lift) ∈ (H.family.outerExactQuietWindow δ).dom k :=
    ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hq.1.2⟩, mem_univ _⟩
  have h₁ (p : Lift) (hp : p ∈ (H.family.outerExactQuietWindow δ).dom k) :
      fderiv ℝ (T.outgoing k.1.1) p = 0 := by
    have h₂ : T.outgoing k.1.1 =ᶠ[𝓝 p] fun _ ↦ 0 := by
      rw [hT.outgoing_eq]
      have h₀ : EqOn (H.family.outgoing k.1.1) (fun _ ↦ 0) ((H.family.outerExactQuietWindow δ).dom k) :=
        fun x hx ↦ hout k x hx
      exact h₀.eventuallyEq_of_mem (hopen.mem_nhds hp)
    rw [h₂.fderiv_eq]
    exact fderiv_const_apply 0
  have h₃ : seedTaperDir (seedTaperTimeDir H.family.atlas.time) T.outgoing k.1.1 =ᶠ[𝓝 ((0, q.1.2), q.2)]
      fun _ ↦ 0 := by
    filter_upwards [hopen.mem_nhds hz] with p hp
    change fderiv ℝ (T.outgoing k.1.1) p _ = 0
    rw [h₁ p hp, zero_apply]
  rw [hT.charge_eq, ← hT.outgoing_eq]
  change fderiv ℝ (seedTaperDir (seedTaperTimeDir H.family.atlas.time) T.outgoing k.1.1)
    ((0, q.1.2), q.2) ((1, 0), 0) = 0
  rw [h₃.fderiv_eq, fderiv_const_apply, zero_apply]

/-- The scaled inward velocity of the history is the sum of a family without angular dependence and a quiet one. -/
private theorem wave_flat (hℓ : 0 < seedTaperEll N Λ aStar)
    (hq : ∀ m ≤ r + 2, H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets (H.fastPart m) k.1.1) (a : ℕ) :
    OuterOverlapSubFlat H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ) a H.wave := by
  obtain ⟨h₁, h₂⟩ := fast_quiet hq
  let g (k : H.family.OuterExactQuietIndex δ) (q : Lift) : ℝ :=
    2 * seedTaperDir ((1, 0), 0) (fun k : H.family.OuterExactQuietIndex δ ↦ H.fastFirst k.1.1) k q +
      H.family.outerExactQuietEps δ k *
        (2 * seedTaperDir ((1, 0), 0) (fun k : H.family.OuterExactQuietIndex δ ↦ H.fastNext k.1.1) k q)
  have h2 (k : H.family.OuterExactQuietIndex δ) : |(2 : ℝ)| ≤ 2 := by norm_num
  have hg : H.family.OuterExactQuiet δ g := ((h₁.dir ((1, 0), 0)).const_mul (c := fun _ ↦ 2) h2).add
    (((h₂.dir ((1, 0), 0)).const_mul (c := fun _ ↦ 2) h2).const_mul (c := H.family.outerExactQuietEps δ) (C := 1)
      fun k ↦ by
        rw [abs_of_pos (outerExactQuietEps_pos k)]
        exact outerExactQuietEps_le_one k)
  have hwave := (H.wave_good hℓ).1.outerExactQuiet_restrict (δ := δ)
  let s (k : H.family.OuterExactQuietIndex δ) (q : Lift) : ℝ := H.wave k.1.1 q - g k q
  have hs : SeedTaperSlow (H.family.outerExactQuietWindow δ) s := fun k z hz α β ↦ by
    have h₃ (α : Angles) : s k (z, α) = -(z.1 * H.recip k.1.1 (z, α)) + k.1.1.1.eps *
        (H.radialDefect k.1.1 (z, α) * H.recip k.1.1 (z, α) + 2 * H.slowRateSum k.1.1 (z, α)) := by
      have h₄ := H.wave_eq (outerExactQuiet_dom (k := k) (q := (z, α)) ⟨hz, mem_univ _⟩)
      change H.wave k.1.1 (z, α) - (2 * seedTaperDir ((1, 0), 0) H.fastFirst k.1.1 (z, α) +
        k.1.1.1.eps * (2 * seedTaperDir ((1, 0), 0) H.fastNext k.1.1 (z, α))) = _
      rw [h₄]
      ring
    rw [h₃, h₃]
    rfl
  exact ((OuterOverlapFlat.of_slow (hwave.sub hg.toClass) hs).add (hg.outerOverlap_flat _ a)).congr fun k q _ ↦
    (sub_add_cancel _ _).symm

/-- The sum of the slow coefficients times `ε` belongs to the algebra. -/
private theorem slowSum_good (H : SeedTaperHistory hN hΛ aStar d r) :
    H.family.atlas.Good fun k q ↦ k.1.eps * H.slowSum k q := by
  have he (x : ℝ) (hx : 0 ≤ x) (k : H.family.ChartIndex) : |k.1.eps ^ x| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg k.1.eps_pos.le _)]
    exact Real.rpow_le_one k.1.eps_pos.le (H.scales k.1).eps_le_one hx
  have hpow {c x : ℝ} {u : H.Index} (hx : c + x = 1) : u.eps = u.eps ^ c * u.eps ^ x := by
    rw [← Real.rpow_add u.eps_pos, hx, Real.rpow_one]
  have hpar (x : ℝ) (hx : 0 ≤ x) : H.family.atlas.Good fun k _ ↦ k.1.eps ^ x :=
    ⟨seedTaperClass_const (C := 1) (he x hx), H.family.atlas.global_const fun u ↦ u.eps ^ x⟩
  have h₀ : H.family.atlas.Good fun k q ↦ k.1.eps * H.slowPart 0 k q :=
    ((hpar (63 / 64) (by norm_num)).mul H.slowPart_zero_good).congr fun k q _ ↦ by
        exact (congrArg (· * H.slowPart 0 k q) (hpow (u := k.1)
          (show (63 / 64 : ℝ) + 1 / 64 = 1 by norm_num))).trans (mul_assoc _ _ _)
  have h₁ (m : ℕ) (hm : m < r) : H.family.atlas.Good fun k q ↦ k.1.eps ^ (m + 2) * H.slowPart (m + 1) k q :=
    ((hpar (3 / 2) (by norm_num)).mul (H.slowPart_good (m := m + 1) (by omega) hm)).congr fun k q _ ↦ by
        have h₂ : k.1.eps ^ (m + 2) = k.1.eps ^ (3 / 2 : ℝ) * k.1.eps ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) := by
          rw [← Real.rpow_add k.1.eps_pos, ← Real.rpow_natCast]
          congr 1
          push_cast
          ring
        rw [h₂, mul_assoc]
  refine (h₀.add (SeedTaperAtlas.Good.sum (Finset.range r) fun m hm ↦ h₁ m (Finset.mem_range.mp hm))).congr
    fun k q _ ↦ ?_
  unfold slowSum
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm, mul_add, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
  ring

/-- The inward potential at `κ = 1` is flat of every order. -/
private theorem one_flat (hq : ∀ m ≤ r + 2, H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets (H.fastPart m) k.1.1)
    (hsub : OuterOverlapSub H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ)) (a : ℕ) :
    OuterOverlapSubFlat H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ) a
      fun k q ↦ H.potential k ((1, q.1.2), q.2) := by
  obtain ⟨h₁, h₂⟩ := fast_quiet hq
  have hf₁ : OuterOverlapSubFlat H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ) a
      H.fastFirst := h₁.outerOverlap_flat _ a
  have hf₂ : OuterOverlapSubFlat H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ) a
      H.fastNext := h₂.outerOverlap_flat _ a
  have hs : OuterOverlapSubFlat H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ) a
      fun k q ↦ k.1.eps * H.slowSum k q := hsub.slow H.slowSum_good.1 fun _ _ _ _ _ ↦ rfl
  have h₃ := hsub.zero_slice ((OuterOverlapSub.eps_same hs).add (OuterOverlapSub.eps_same (OuterOverlapSub.eps_same
    (hf₁.add (OuterOverlapSub.eps_same hf₂)))))
  refine OuterOverlapFlat.congr h₃ fun k q hq' ↦ ?_
  have hy : q.1.2 ∈ H.family.atlas.disk k.1.1 := (k.2.2.2 q.1.2 hq'.1.2).1
  have h₄ := H.potential_eq (k := k.1.1) (q := ((0, q.1.2), q.2)) hy
  simp only [mul_zero, add_zero] at h₄
  have h₅ : H.radialPotential k.1.1.1 1 = 0 := by
    unfold radialPotential inwardRadialPotential
    rw [intervalIntegral.integral_same, zero_div]
  change H.potential k.1.1 ((1, q.1.2), q.2) = k.1.1.1.eps * (k.1.1.1.eps * H.slowSum k.1.1 ((0, q.1.2), q.2)) +
    k.1.1.1.eps * (k.1.1.1.eps * (H.fastFirst k.1.1 ((0, q.1.2), q.2) +
      k.1.1.1.eps * H.fastNext k.1.1 ((0, q.1.2), q.2)))
  rw [h₄, h₅, H.correction_eq]
  ring

/-- Proposition 3.9(iii) and Section 4.1, for a history with `d > 0` and `L₀ > 0`. There is a bound
`δ` for `ε`, depending on the history alone, such that on the quiet window for `δ` all traces `T`
with the inward potential, the outgoing primitive, the charge and the scaled inward velocity of the
history are flat of every order, and so is the inward potential at `κ = 1`. -/
theorem exists_outerOverlap_traceFlat (H : SeedTaperHistory hN hΛ aStar d r) (hd : 0 < d)
    (hℓ : 0 < seedTaperEll N Λ aStar) : ∃ δ > (0 : ℝ), ∀ T : SeedTaperTraces H.family.atlas, T.inward = H.potential →
      H.OuterExactQuietTraces T 0 →
        OuterOverlapTraceFlat T (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ) ∧
        ∀ a, OuterOverlapSubFlat H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ) a
          fun k q ↦ T.inward k ((1, q.1.2), q.2) := by
  obtain ⟨δ₁, hδ₁, hfast⟩ := H.exists_outerExactQuiet_fastPart hd
  obtain ⟨δ₂, hδ₂, hout⟩ := exists_outerExactQuiet_outgoing (N := N) (Λ := Λ) hN (by omega)
  obtain ⟨δ₃, hδ₃, hcorr⟩ := H.exists_outerExactQuiet_correction hd
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun T hin hT ↦ ?_⟩
  set δ := min δ₁ (min δ₂ δ₃)
  have hq (m : ℕ) (hm : m ≤ r + 2) := (hfast m hm).mono (show δ ≤ δ₁ from min_le_left _ _)
  have hout := hout H.family (show δ ≤ δ₂ from (min_le_right _ _).trans (min_le_left _ _))
  have hc := (hcorr 0 T hT).mono (show δ ≤ δ₃ from (min_le_right _ _).trans (min_le_right _ _))
  have hsub := H.outerOverlapQuiet_sub (δ := δ) (T := T)
  have hz (a : ℕ) : OuterOverlapSubFlat H.family.atlas (H.family.outerExactQuietWindow δ)
      (H.outerOverlapQuietChart δ) a fun _ _ ↦ 0 := OuterOverlapSub.const 0
  refine ⟨⟨hsub, fun a ↦ OuterOverlapFlat.congr (hz a) fun k q hq' ↦ ?_, fun a ↦ OuterOverlapFlat.congr (hz a)
    fun k q hq' ↦ charge_zero hT hout hq', fun a ↦ OuterOverlapFlat.congr (wave_flat hℓ hq a) fun k q _ ↦ ?_,
      fun a ↦ hc.outerOverlap_flat _ a⟩, fun a ↦ ?_⟩
  · change T.outgoing k.1.1 q = 0
    rw [hT.outgoing_eq]
    exact hout k q hq'
  · change T.wave k.1.1 q = H.wave k.1.1 q
    rw [hT.wave_eq, mul_zero, sub_zero]
  · rw [hin]
    exact one_flat hq hsub a

end SeedTaperHistory

end NLW
