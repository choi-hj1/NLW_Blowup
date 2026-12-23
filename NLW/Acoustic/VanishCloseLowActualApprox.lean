module

public import NLW.Acoustic.VanishCloseLowPreMetricPairing

import all NLW.Acoustic.VanishCloseLowPreMetric
import all NLW.Acoustic.VanishCloseLowPreMetricSymbol
import all NLW.Acoustic.VanishCloseLowPreMetricPairing
import all NLW.Scalar.GraphScalarFaceExtraction
import all NLW.Scalar.WeylLpExtraction
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The low pairings in a metric of finite regularity and in smooth metrics near it

Section 8.8, Lemma 8.11, with the Weyl rules of Appendix B.4. The frozen metric has eight
derivatives. If smooth metrics approach it in these derivatives on the ball of the tests, then the
symbols of the pairings approach each other at all frequencies and all scales, and so do the
pairings of a bounded family of states, uniformly in the scale.

* `eventually_lowPreSymbol_sub_le_of_close`: the symbols.
* `eventually_evaluatedFastWeylPairing_sub_le`: the pairings.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace Topology ComplexConjugate

namespace NLW

local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "J" => japaneseBracket

section Magnitude

variable {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Filter A}

/-- If two metrics approach each other, the difference of the spatial jets of a test at the two
magnitudes tends to zero, uniformly in the frequency, the scales and the fast angle. -/
theorem isLittleO_lowPre_one_metric {q : Circle × WeylTestAmbient → V} {m j : ℕ} (hj : j ≤ m)
    (hq : ∀ s, ContDiff ℝ m fun x ↦ q (s, x))
    (hjet : ∀ k ≤ m, Continuous fun w : Circle × WeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    {r lo hi : ℝ} (hlo : 0 < lo) (hlo₁ : lo ≤ 1) (hhi : 1 ≤ hi)
    {s : A → Circle} {p : A → WeylPhaseAmbient} {d y : A → Space} {u l c : A → ℝ}
    {β β' : A → Space → ℝ} (hp : ∀ a, p a ∈ weylPhaseTorus) (hd : ∀ a, ‖d a‖ ≤ 1)
    (hy : ∀ a, y a ∈ closedBall (0 : Space) r) (hu : ∀ a, u a ∈ Icc (0 : ℝ) 1)
    (hl : ∀ a, l a ∈ Icc (0 : ℝ) 1) (hc : ∀ a, c a ∈ Icc (0 : ℝ) 1)
    (hβ : LowPreJetClose L m y (fun a x ↦ c a * β' a x) fun a x ↦ c a * β a x)
    (hβb : ∀ a, c a * β a (y a) ∈ Icc 0 hi) (hβl : ∀ a, lo ≤ 1 - c a + c a * β a (y a))
    (hβb' : ∀ a, c a * β' a (y a) ∈ Icc 0 hi) (hβl' : ∀ a, lo ≤ 1 - c a + c a * β' a (y a)) :
    (fun a ↦ iteratedFDeriv ℝ j (fun x ↦ q (s a, lowPreMagnitude
        (p a, x, d a, (u a, l a), (1 - c a, c a * β' a x), (1, 1)))) (y a) -
      iteratedFDeriv ℝ j (fun x ↦ q (s a, lowPreMagnitude
        (p a, x, d a, (u a, l a), (1 - c a, c a * β a x), (1, 1)))) (y a))
      =o[L] fun _ ↦ (1 : ℝ) := by
  have hcp := lowPreJetClose_const_self (L := L) (m := m) (e := y) isCompact_weylPhaseTorus hp
  have hcy : LowPreJetClose L m y (fun _ x ↦ x) fun _ (x : Space) ↦ x :=
    lowPreJetClose_fixed contDiff_id (isCompact_closedBall _ _) hy
  have hcd := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := d)
    (isCompact_closedBall (0 : Space) 1) fun a ↦ mem_closedBall_zero_iff.2 (hd a)
  have hcul := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := fun a ↦ (u a, l a))
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    fun a ↦ ⟨hu a, hl a⟩
  have hcσ := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := fun a ↦ 1 - c a)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    fun a ↦ ⟨sub_nonneg.2 (hc a).2, sub_le_self _ (hc a).1⟩
  have hc1 := lowPreJetClose_const_self (L := L) (m := m) (e := y)
    (b := fun _ ↦ ((1 : ℝ), (1 : ℝ))) isCompact_singleton fun _ ↦ mem_singleton _
  have hj₁ := hcp.prodMk (hcy.prodMk (hcd.prodMk (hcul.prodMk ((hcσ.prodMk hβ).prodMk hc1))))
  have hone : (1 : ℝ) ∈ Icc lo hi := ⟨hlo₁, hhi⟩
  have hmem {a : A} {b : ℝ} (hb : c a * b ∈ Icc 0 hi) (hb' : lo ≤ 1 - c a + c a * b) :
      (p a, y a, d a, (u a, l a), (1 - c a, c a * b), ((1 : ℝ), (1 : ℝ))) ∈
        lowPreCompact r lo hi :=
    ⟨hp a, hy a, mem_closedBall_zero_iff.2 (hd a), ⟨hu a, hl a⟩,
      ⟨⟨⟨sub_nonneg.2 (hc a).2, sub_le_self _ (hc a).1⟩, hb⟩, hb'⟩, hone, hone⟩
  exact isLittleO_lowPre_family_comp (L := L) (s := s) (e := y) hj hq hjet isOpen_lowPreRegion
    (isCompact_lowPreCompact r lo hi) (lowPreCompact_subset hlo)
    (fun x hx ↦ contDiffAt_lowPreMagnitude hx) hj₁.left hj₁.right
    (fun a ↦ hmem (hβb' a) (hβl' a)) (fun a ↦ hmem (hβb a) (hβl a)) hj₁.bounded hj₁.close

end Magnitude

section Symbol

variable {B : Metric₃} {B' : ℕ → Metric₃} {q : FastWeylTestAmbient → ℝ} {χ ρ : Space → ℝ} {r c : ℝ}

/-- Lemma 8.11: the symbols of the pairings in smooth metrics approach the symbol in the metric of
finite regularity in the eight spatial jets used by the Weyl estimates, uniformly in the frequency,
the two scales, the slow phase and the fast angle. -/
theorem eventually_lowPreSymbol_sub_le_of_close (hc : 0 < c) (hB : ContDiff ℝ 8 B)
    (hB' : ∀ i, ContDiff ℝ 8 (B' i))
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hEll' : ∀ i, ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' i (p, y) v⟫_ℝ)
    (hclose : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus,
      ∀ y ∈ closedBall (0 : Space) r, ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x))
    (hjet : ∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    (hχ : ContDiff ℝ ∞ χ) (hχr : tsupport χ ⊆ closedBall (0 : Space) r) (hρ : ∀ ξ, |ρ ξ| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ j ≤ 8, ∀ (z : Circle), ∀ p ∈ weylPhaseTorus, ∀ H ≥ 0, ∀ N > 0,
      ∀ ξ y : Space, ‖iteratedFDeriv ℝ j (lowPreSymbol (B' i) χ ρ q z p H N ξ) y -
        iteratedFDeriv ℝ j (lowPreSymbol B χ ρ q z p H N ξ) y‖ ≤ ε := by
  suffices h : ∀ j ∈ Finset.range 9, ∀ᶠ i : ℕ in atTop, ∀ (z : Circle), ∀ p ∈ weylPhaseTorus,
      ∀ H ≥ 0, ∀ N > 0, ∀ ξ y : Space,
        ‖iteratedFDeriv ℝ j (lowPreSymbol (B' i) χ ρ q z p H N ξ) y -
          iteratedFDeriv ℝ j (lowPreSymbol B χ ρ q z p H N ξ) y‖ ≤ ε by
    filter_upwards [(Finset.range 9).eventually_all.2 h] with i hi j hj
    exact hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  intro j hj'
  have hj : j ≤ 8 := Nat.le_of_lt_succ (Finset.mem_range.1 hj')
  by_contra hcon
  have hcon' := (Filter.not_eventually.1 hcon).and_eventually (hclose 0 (Nat.zero_le _) 1 one_pos)
  push Not at hcon'
  obtain ⟨i, hi, hbad⟩ := Filter.extraction_of_frequently_atTop hcon'
  have hbad₁ := fun n ↦ (hbad n).1
  choose z p hp H hH N hN ξ y hbig using hbad₁
  have hit : Tendsto i atTop atTop := hi.tendsto_atTop
  have hy (n : ℕ) : y n ∈ closedBall (0 : Space) r := by
    by_contra h
    have hb := hbig n
    rw [iteratedFDeriv_lowPreSymbol_eq_zero hχr h, iteratedFDeriv_lowPreSymbol_eq_zero hχr h,
      sub_zero, norm_zero] at hb
    exact absurd hb hε.not_gt
  obtain ⟨D, hD₁, hD⟩ := exists_lowPre_metric_bound hB.continuous r
  have hD' (n : ℕ) : ‖B' (i n) (p n, y n)‖ ≤ D + 1 := by
    have h := (hbad n).2 (p n) (hp n) (y n) (hy n)
    have h₀ : ‖B' (i n) (p n, y n) - B (p n, y n)‖ ≤ 1 := by
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
        LinearIsometryEquiv.norm_map] at h
      exact h
    have h₁ := norm_le_norm_sub_add (B' (i n) (p n, y n)) (B (p n, y n))
    linarith only [h₀, h₁, hD _ (hp n) _ (hy n)]
  have hform {M : Metric₃} (hM : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ)
      (n : ℕ) (x : Space) : 0 ≤ ⟪ξ n, M (p n, x) (ξ n)⟫_ℝ :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hM _ (hp n) x _)
  have hcoef (n : ℕ) : ‖lowPreRatio (ξ n) • lowPreEval (‖ξ n‖⁻¹ • ξ n)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (lowPreRatio_mem _).1]
    exact (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) (lowPreRatio_mem _).2).trans
      (norm_lowPreEval_le (lowPre_direction_le _))
  have hβ := (lowPreJetClose_slice_of_tendsto (L := (atTop : Filter ℕ)) hB hB' hclose hit
    hp hy).clm_comp hcoef
  have hbd {M : Metric₃} (hM : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ)
      {n : ℕ} (hMb : ‖M (p n, y n)‖ ≤ D + 1) :
      lowPreRatio (ξ n) * ⟪‖ξ n‖⁻¹ • ξ n, M (p n, y n) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ ∈ Icc 0 (D + 1) ∧
        min 1 c ≤ 1 - lowPreRatio (ξ n) + lowPreRatio (ξ n) *
          ⟪‖ξ n‖⁻¹ • ξ n, M (p n, y n) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ := by
    have hr := lowPreRatio_mem (ξ n)
    have h₀ : 0 ≤ ⟪‖ξ n‖⁻¹ • ξ n, M (p n, y n) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ :=
      (mul_nonneg hc.le (sq_nonneg _)).trans (hM _ (hp n) _ _)
    refine ⟨⟨mul_nonneg hr.1 h₀, (mul_le_of_le_one_left h₀ hr.2).trans
      ((abs_lowPre_form_le (lowPre_direction_le _) _).trans hMb)⟩, ?_⟩
    rcases eq_or_ne (ξ n) 0 with h0 | h0
    · have hz : lowPreRatio (ξ n) = 0 := by simp [lowPreRatio, h0]
      rw [hz, zero_mul, sub_zero, add_zero]
      exact min_le_left _ _
    · have hell := hM _ (hp n) (y n) (‖ξ n‖⁻¹ • ξ n)
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_pow,
        mul_one] at hell
      nlinarith only [mul_le_mul_of_nonneg_left ((min_le_right 1 c).trans hell) hr.1,
        mul_le_mul_of_nonneg_left (min_le_left 1 c) (sub_nonneg.2 hr.2)]
  have hbB (n : ℕ) := hbd hEll ((hD _ (hp n) _ (hy n)).trans (le_add_of_nonneg_right zero_le_one))
  have hbB' (n : ℕ) := hbd (hEll' (i n)) (hD' n)
  have hprobe (k : ℕ) (hk : k ≤ 8) : (fun n ↦
      iteratedFDeriv ℝ k (lowPreProbe (B' (i n)) q (z n) (p n) (H n) (N n) (ξ n)) (y n) -
        iteratedFDeriv ℝ k (lowPreProbe B q (z n) (p n) (H n) (N n) (ξ n)) (y n))
          =o[atTop] fun _ ↦ (1 : ℝ) := by
    refine (isLittleO_lowPre_one_metric (L := (atTop : Filter ℕ)) (q := q) (s := z) hk
      (fun s ↦ (hq s).of_le (by simp)) hjet (lt_min one_pos hc) (min_le_left 1 c)
      (hD₁.trans (le_add_of_nonneg_right zero_le_one)) hp (fun n ↦ lowPre_direction_le (ξ n)) hy
      (fun n ↦ (lowPreScales_mem (hH n) (hN n) (ξ n)).1)
      (fun n ↦ (lowPreScales_mem (hH n) (hN n) (ξ n)).2) (fun n ↦ lowPreRatio_mem (ξ n))
      (β := fun n x ↦ ⟪‖ξ n‖⁻¹ • ξ n, B (p n, x) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ)
      (β' := fun n x ↦ ⟪‖ξ n‖⁻¹ • ξ n, B' (i n) (p n, x) (‖ξ n‖⁻¹ • ξ n)⟫_ℝ) hβ
      (fun n ↦ (hbB n).1) (fun n ↦ (hbB n).2) (fun n ↦ (hbB' n).1)
      (fun n ↦ (hbB' n).2)).congr_left fun n ↦ ?_
    congr 1
    · refine congrArg (fun f ↦ iteratedFDeriv ℝ k f (y n)) (funext fun x ↦ ?_)
      exact congrArg (fun w ↦ q (z n, w))
        (lowPre_carrier_eq (hH n) (hN n) (hform (hEll' (i n)) n x)).symm
    · refine congrArg (fun f ↦ iteratedFDeriv ℝ k f (y n)) (funext fun x ↦ ?_)
      exact congrArg (fun w ↦ q (z n, w)) (lowPre_carrier_eq (hH n) (hN n) (hform hEll n x)).symm
  have hχc : ContDiff ℝ (8 : ℕ) fun x ↦ (χ x : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp hχ).of_le (by simp)
  have hprod := isLittleO_lowPre_jet_smul (L := (atTop : Filter ℕ)) (e := y) hj
    (fun n ↦ contDiff_lowPreProbe (hB' (i n)) hq (hH n) (hN n) (hform (hEll' (i n)) n))
    (fun n ↦ contDiff_lowPreProbe hB hq (hH n) (hN n) (hform hEll n)) hχc
    (lowPreJetClose_fixed (L := (atTop : Filter ℕ)) hχc (isCompact_closedBall _ _) hy).bounded hprobe
  obtain ⟨n, hn⟩ := (hprod.bound hε).exists
  have hb := hbig n
  rw [iteratedFDeriv_lowPreSymbol hc (hB' (i n)) (hEll' (i n)) hq hχ (hp n) (hH n) (hN n) hj,
    iteratedFDeriv_lowPreSymbol hc hB hEll hq hχ (hp n) (hH n) (hN n) hj, ← smul_sub,
    norm_smul] at hb
  rw [norm_one, mul_one] at hn
  exact absurd (hb.trans_le ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_lowPre_rho_le hρ _)).trans hn)) (lt_irrefl _)

end Symbol

section Pairing

variable {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]

/-- Lemma 8.11: on states bounded in `L²` the pairings in smooth metrics approach the pairing in the
metric of finite regularity, uniformly along the sequence of scales. -/
theorem eventually_evaluatedFastWeylPairing_sub_le {B : Metric₃} {B' : ℕ → Metric₃}
    {q : FastWeylTestAmbient → ℝ} {χ ρ : Space → ℝ} {r c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ 8 B)
    (hB' : ∀ i, ContDiff ℝ 8 (B' i))
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hEll' : ∀ i, ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' i (p, y) v⟫_ℝ)
    (hclose : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus,
      ∀ y ∈ closedBall (0 : Space) r, ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    (hqc : Continuous q) (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x))
    (hjet : ∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    (hχ : ContDiff ℝ ∞ χ) (hχr : tsupport χ ⊆ closedBall (0 : Space) r) (hρm : Measurable ρ)
    (hρ : ∀ ξ, |ρ ξ| ≤ 1) {θ : ℕ → T → Circle} {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    {u : ℕ → T × Space → ℂ} (hθ : ∀ n, Measurable (θ n)) (hp : ∀ n, Measurable (p n))
    (hpT : ∀ n t, p n t ∈ weylPhaseTorus) (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 ≤ H n t)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n t, 0 < N n t) (hu : ∀ n, Measurable (u n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume)) {M : ℝ}
    (hM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ n,
      |evaluatedFastWeylPairing τ (B' i) χ ρ q (θ n) (p n) (H n) (N n) (u n) -
        evaluatedFastWeylPairing τ B χ ρ q (θ n) (p n) (H n) (N n) (u n)| ≤ ε := by
  let K := closedBall (0 : Space) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hM' : 0 ≤ M := lpNorm_nonneg.trans (hM 0)
  let C := compactFourierDecayConstant 4 K
  have hC : 0 ≤ C := by unfold C compactFourierDecayConstant; positivity
  let I₀ := ∫ z : Space, J z ^ (-8 : ℤ)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  let e := ε / (1 + C * I₀ * M ^ 2)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨D, hD, hb⟩ := exists_lowPreSymbol_bound hc hB hEll hq hjet hχ hχr hρ
  filter_upwards [eventually_lowPreSymbol_sub_le_of_close hc hB hB' hEll hEll' hclose hq hjet hχ hχr
    hρ he] with i hi n
  let a := lowPreAmplitude B χ ρ q (θ n) (p n) (H n) (N n)
  let b := lowPreAmplitude (B' i) χ ρ q (θ n) (p n) (H n) (N n)
  have ha : Measurable a := measurable_lowPreAmplitude hB.continuous hχ.continuous.measurable hρm
    hqc.measurable (hθ n) (hp n) (hHm n) (hNm n)
  have hbm : Measurable b := measurable_lowPreAmplitude (hB' i).continuous
    hχ.continuous.measurable hρm hqc.measurable (hθ n) (hp n) (hHm n) (hNm n)
  have hsa (t : T) (ξ : Space) := contDiff_lowPreSymbol (z := θ n t) (ρ := ρ) hc hB hEll hq hχ
    (hpT n t) (hH n t) (hN n t) ξ
  have hsb (t : T) (ξ : Space) := contDiff_lowPreSymbol (z := θ n t) (ρ := ρ) hc (hB' i) (hEll' i)
    hq hχ (hpT n t) (hH n t) (hN n t) ξ
  have haW (t : T) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ C * D * J z ^ (-8 : ℤ) :=
    norm_fourier_le_compact_derivative_bound (n := 4) hK (hsa t ξ)
      ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr) (fun j hj y ↦
        hb _ _ (hpT n t) _ (hH n t) _ (hN n t) ξ j hj y) z
  have hab (t : T) (z ξ : Space) : ‖(a - b) (t, z, ξ)‖ ≤ C * e * J z ^ (-8 : ℤ) := by
    rw [Pi.sub_apply]
    exact norm_lowPre_fourier_sub_le hK (hsa t ξ) (hsb t ξ)
      ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr)
      ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr)
      (fun j hj y ↦ (norm_sub_rev _ _).trans_le
        (hi j hj _ _ (hpT n t) _ (hH n t) _ (hN n t) ξ y)) z
  have hP := norm_sub_joint_weyl_pairing_le ha hbm (hu n) (hu₂ n)
    (integrable_lowPre_bracket_neg_eight.const_mul (C * D))
    (integrable_lowPre_bracket_neg_eight.const_mul (C * e))
    (fun z ↦ mul_nonneg (mul_nonneg hC he.le) (zpow_nonneg (japaneseBracket_pos z).le _)) haW hab
  rw [integral_const_mul, Real.norm_eq_abs] at hP
  rw [evaluatedFastWeylPairing_eq_lowPre, evaluatedFastWeylPairing_eq_lowPre, abs_sub_comm]
  refine hP.trans ?_
  have h₁ : C * e * I₀ * lpNorm (u n) 2 (τ.prod volume) ^ 2 ≤ C * e * I₀ * M ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2)
      (mul_nonneg (mul_nonneg hC he.le) hI₀)
  have h₂ : e * (1 + C * I₀ * M ^ 2) = ε := div_mul_cancel₀ _ (by positivity)
  have h₃ : C * e * I₀ * M ^ 2 = e * (C * I₀ * M ^ 2) := by ring
  refine h₁.trans ?_
  linarith only [h₂, h₃, he]

end Pairing

end NLW
