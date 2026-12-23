module

public import NLW.Acoustic.FinalAssemblyStage
public import NLW.Acoustic.OuterPhaseExpandConst
public import NLW.Acoustic.OuterSlowStartActual
import NLW.Acoustic.FinalComposeTransfer
import NLW.Acoustic.FinalPhaseBoundsMain
import NLW.Acoustic.OuterChartDataHistoryMatched
import NLW.Acoustic.OuterExactNetExists
import NLW.Acoustic.OuterExactQuietExtend
import NLW.Acoustic.OuterFinalLayer
import NLW.Acoustic.OuterSlowStartMass
import NLW.Acoustic.RaySeedActualField
import NLW.Acoustic.SeedInnerFinalStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The choice of the parameters and the comparison at the undamped fixed points

All sections. The constants of the comparison and of the phase, the order of the residuals, the length of the inward
history, its range of `ε` and the transition layer are chosen in the order of `FinalAssemblyStageStatement`. One
history, one layer, one height and one set of references serve the comparison data and the bounds of the phase.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × Angles × Space

/-- The constant `Γ` of the slow region is at least the lower bound of the gap of the histories. -/
theorem SeedStageHistories.finalCompose_lower_le {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ}
    (Y : SeedStageHistories hN hΛ aStar d) (h : 0 < Y.lower) : Y.lower ≤ outerSlowStartGamma N Λ aStar := by
  have h₁ : outerSlowStartGamma N Λ aStar = 7 / 2 * Y.lower := by
    unfold outerSlowStartGamma seedTaperEll SeedStageHistories.lower
    ring
  rw [h₁]
  linarith only [h]

/-- **All sections: the comparison of Section 6.3 and the bounds of the phase at the undamped fixed
points.** The statement `FinalAssemblyStageStatement C o a` holds for all orders `o`, every exponent
`a` and every number `C ≥ 80 · 491520⁹`. -/
theorem finalAssemblyStageStatement {C : ℝ} (hC : 80 * outerPhaseExpandConst ^ 3 ≤ C) (o : FinalAssemblyOrders) (a : ℕ) :
    FinalAssemblyStageStatement C o a := by
  intro aStar ha ha₁ c Br₀ Bs' Bl N₀min Nmin hBr η₀ hη₀
  obtain ⟨cB, Λa, hΛa, hphase⟩ := SeedTaperHistory.exists_finalPhaseBounds_assembly
  obtain ⟨Λb, hΛb, hinner⟩ := exists_seedInnerFinal_stage
  obtain ⟨caps, pole, ρ, hnet⟩ := exists_outerExactNet
  refine ⟨600, by norm_num, fun Λ₀ ↦ ?_⟩
  obtain ⟨Λ, hΛ⟩ := exists_nat_ge (max (max Λ₀ 4) (max Λa Λb))
  have hΛ₀ : Λ₀ ≤ Λ := ((le_max_left _ _).trans (le_max_left _ _)).trans hΛ
  have hΛ₄ : 4 ≤ Λ := by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hΛ
  have hΛa' : Λa ≤ Λ := ((le_max_left _ _).trans (le_max_right _ _)).trans hΛ
  have hΛb' : Λb ≤ Λ := ((le_max_right _ _).trans (le_max_right _ _)).trans hΛ
  obtain ⟨N, hNmin, hN'⟩ : ∃ N : ℕ, Nmin ≤ N ∧ 56033280 ≤ N := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hNl : 2457600 ≤ N := by omega
  have hN : 0 < N := by omega
  refine ⟨Λ, hΛ₀, N₀min, le_rfl, N, hNmin, hN', hN, hΛ₄, fun Y Be hBe hlower ↦ ?_⟩
  have hℓ : 0 < seedTaperEll N Λ aStar := by
    have h₁ : (0 : ℝ) < N := by exact_mod_cast hN
    have h₂ : (0 : ℝ) < Λ := by exact_mod_cast (by omega : 0 < Λ)
    unfold seedTaperEll
    positivity
  obtain ⟨Csh, hCsh, hshift⟩ := Y.toSeedTaperHistory.exists_outerChartShiftLE hNl
  refine ⟨-2 - Csh, fun Bs D hBs hD ↦ ?_⟩
  -- The constant of the outgoing solutions and the thresholds for `R₀`.
  obtain ⟨mc, hmc⟩ : ∃ mc : ℕ, mc = 4 * o.n₁ + 27 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := exists_outerChart_matchedInput_of_bounds (hN := hN) (hΛ := hΛ₄) (d := 600) hNl hℓ (m := mc) (by omega)
    (a := (mc : ℝ) + 5) (by linarith only) Bs Y.lower
  obtain ⟨ηs, hηs, hηs₁, hηs₀⟩ : ∃ ηs > (0 : ℝ), ηs ≤ 1 ∧ ηs ≤ η₀ :=
    ⟨min η₀ 1, lt_min hη₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨Ch, hCh, hheat⟩ := Y.exists_outerSlowStart_heat
  have hΓ := Y.finalCompose_lower_le hlower
  obtain ⟨Ra, hRa, hphase⟩ := hphase (hN := hN) (hΛ := hΛ₄) hN' hΛa' hηs hηs₁ (m₁ := mc) (K := K) (by omega)
    (Nat.cast_nonneg _)
  obtain ⟨ηb, hηb, hblock⟩ := exists_outerFinal_layer hN' (hN := hN) (hΛ := hΛ₄)
  obtain ⟨Rb, hRb, hblock⟩ := hblock hℓ hnet o.n₁ (mc := mc) hmc.ge (K := K) (Nat.cast_nonneg _) hBe Bs hlower hΓ (-2 - Csh) hCh
  obtain ⟨ηc, hηc, hadm⟩ := exists_outerGlobalCapAdmissible (Λ := Λ) hNl (by omega)
  -- The start of the slow solution, the initial radius and the right end of the layer.
  obtain ⟨Rs, ⟨hmass, hRs⟩, hRsρ⟩ := (((eventually_outerSlowStart_mass (-2 - Csh) (outerSlowStartGamma N Λ aStar)).and
    (eventually_ge_atTop (1 : ℝ))).and (eventually_ge_atTop (9 * outerSlowStartGamma N Λ aStar /
      (8 * (finalPhaseError (ηs / 2) / 4))))).exists
  have hρ : 0 < 8 * (finalPhaseError (ηs / 2) / 4) := by
    have h₁ : 0 < outerPhaseExpandConst := one_pos.trans_le one_le_outerPhaseExpandConst
    unfold finalPhaseError
    positivity
  rw [div_le_iff₀ hρ, mul_comm Rs] at hRsρ
  obtain ⟨n, hn⟩ := exists_nat_ge (max (max Ra Rb) (max ((K : ℝ) + 1) (max (Rs + 1) (|Bs 0| + 2))))
  have hstart : (n : ℝ) ≤ outerChartStart n := by
    change (n : ℝ) ≤ n + 2
    linarith only
  have hn₁ : Ra ≤ outerChartStart n := (((le_max_left _ _).trans (le_max_left _ _)).trans hn).trans hstart
  have hn₂ : Rb ≤ outerChartStart n := (((le_max_right _ _).trans (le_max_left _ _)).trans hn).trans hstart
  have hKn : (K : ℝ) + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₃ : (K : ℝ) + 1 ≤ outerChartStart n := hKn.trans hstart
  have hn₄ : Rs + 1 ≤ outerChartStart n :=
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn).trans hstart
  have hn₅ : |Bs 0| + 2 ≤ outerChartStart n :=
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn).trans hstart
  have hKn' : K ≤ n := by exact_mod_cast (le_add_of_nonneg_right zero_le_one).trans hKn
  have hB₀ : 0 ≤ |Bs 0| := abs_nonneg _
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = outerChartStart n + 2 * (2 * |Bs 0| + 1) + 3 := ⟨_, rfl⟩
  have hhi₄ : outerChartStart n + 5 ≤ hi := by linarith only [hhi, hB₀]
  have hR₂ := two_le_outerChartStart n
  obtain ⟨Cs, hCs, C₁r, hC₁r, q₁, hblock⟩ := hblock n hn₂ (hi := hi) (by linarith only [hhi₄]) hRs hmass (by linarith only [hn₄])
  -- The inner data.
  obtain ⟨q₀, cf, hinner⟩ := hinner hnet (hN := hN) (hΛ := hΛ₄) hN' hΛb' o.n₁
  have hη : 0 < min ηb ηc := lt_min hηb hηc
  have hadm' : OuterGlobalCapAdmissible N Λ (min ηb ηc) := fun lam hlam hr i κ hκ y φ ↦
    hadm lam hlam hr i κ (hκ.trans_le (by linarith only [min_le_right ηb ηc])) y φ
  obtain ⟨Mg, hMg, hinner⟩ := hinner hη hadm' hBe Bs hlower
  obtain ⟨Ci, hCi, Cr, hCr, μ₁, hμ₁, hμ₁', hinner⟩ := hinner (R₀ := outerChartStart n) (hi := hi) (by linarith only [hR₂]) hhi.ge
  -- The positions of the tapers, the constants of the outgoing comparison and of the phase.
  obtain ⟨Ms, hMs⟩ : ∃ Ms : ℝ, Ms = ((o.m : ℝ) + 5) * D := ⟨_, rfl⟩
  have hm₅₇ : (57 : ℝ) ≤ o.m := by exact_mod_cast o.line_le
  have hMs₀ : 0 < Ms := by
    rw [hMs]
    positivity
  have hMsD : 9 < Ms / D := by
    rw [hMs, mul_div_cancel_right₀ _ hD.ne']
    linarith only [hm₅₇]
  obtain ⟨C₂, hC₂, p₀, hblock⟩ := hblock (Ms + 1) (lt_add_one (outerChartStart n))
  obtain ⟨p, hp₀, hpq, hp₂⟩ : ∃ p : ℕ, p₀ ≤ p ∧ q₀ ≤ p + 1 ∧ 2 ≤ p + 1 := ⟨max p₀ (max q₀ 1), by omega, by omega, by omega⟩
  obtain ⟨cs, hcs, Cz, hphase⟩ := hphase n hn₁ hn₃ hCs hRs hlower hn₄ hΓ hRsρ (BB := Bs) hlower hn₅ hhi.ge
  have hbc := one_le_outerChartBudgetConst
  let k : FinalAssemblyConstants :=
    { caps := caps, pole := pole, clamp := ρ, net := hnet, C₁ := Ci + 1, C₂ := C₂, μ₁ := μ₁, μ₂ := 1 / 12, M₁ := Ms + 1
      R₀ := outerChartStart n, R₁ := outerChartStart n + 1, Hg := 1, c₃ := 1 / 2, T := 517
      cb := 1 / (2 * outerChartBudgetConst), Cb := 4 * outerChartBudgetConst, A₀ := 1, e := p + 1, N₄ := 0, cs := cs / 2
      Cz := max Cz 0, ηs := ηs, C₁_pos := by linarith only [hCi], C₂_pos := hC₂, μ₁_pos := hμ₁, μ₂_pos := by norm_num
      one_le_R₀ := by linarith only [hR₂], R₀_lt := lt_add_one _, one_le_e := by omega, Hg_nonneg := zero_le_one
      c₃_pos := by norm_num, T_nonneg := by norm_num, cb_pos := by positivity, Cb_nonneg := by positivity
      cs_pos := by positivity, Cz_nonneg := le_max_right _ _, ηs_nonneg := hηs.le }
  have hkcs : 2 * k.cs ≤ cs := by
    change 2 * (cs / 2) ≤ cs
    linarith only
  have hkCz : Cz ≤ k.Cz := le_max_left _ _
  refine ⟨k, rfl, rfl, rfl, hηs₀, Ms, by rw [hMs]; linarith only [hD], fun N₁ N₂ N₃ ↦ ?_⟩
  -- The accuracies, the order of the residuals and the radius of the trial ball.
  obtain ⟨A₁, hblock⟩ := hblock p hp₀ N₁ N₂ N₃
  obtain ⟨s₀, hinner⟩ := hinner (p + 1) hpq hMs₀ (lt_add_one Ms) (max N₁ (4 * (p + 1) + 40)) N₃
  obtain ⟨sr, hres⟩ := exists_seedInnerFinal_residual A₁
  obtain ⟨Br, hBr₀, hBrB, hBrf⟩ : ∃ Br : ℕ, Br₀ ≤ Br ∧ cB + 5 ≤ Br ∧ cf + N₃ ≤ Br :=
    ⟨max Br₀ (max (cB + 5) (cf + N₃)), by omega, by omega, by omega⟩
  refine ⟨Br, hBr₀, Br + c + 1, le_rfl, fun m₀ ↦ ?_⟩
  -- The length of the history.
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄, hs₅⟩ : ∃ s : ℕ, m₀ ≤ s ∧ s₀ ≤ s ∧ sr ≤ s ∧ mc + 6 ≤ s ∧
      inwardCoreResidualStage 0 ((mc : ℝ) + 5) ≤ s :=
    ⟨max (max m₀ s₀) (max sr (max (mc + 6) (inwardCoreResidualStage 0 ((mc : ℝ) + 5)))), by omega, by omega, by omega,
      by omega, by omega⟩
  refine ⟨s, hs₁, fun η₁ hη₁ ↦ ?_⟩
  obtain ⟨e₁, he₁, hinner⟩ := hinner Y (by norm_num) hℓ s hs₂
  obtain ⟨e₂, he₂, hres⟩ := hres Y (by norm_num) hℓ s hs₃
  obtain ⟨e₃, he₃, hcres⟩ := (Y.level (2 * s - 2)).exists_outerChartResidualBounds (by norm_num) hℓ (m := s) (by omega) rfl
    (a := (mc : ℝ) + 5) (by
      have h₁ : ((mc + 6 : ℕ) : ℝ) ≤ s := Nat.cast_le.mpr hs₄
      push_cast at h₁
      linarith only [h₁]) (by omega)
  obtain ⟨η', hη', hη₁', hηe₁, hηe₂, hηe₃⟩ : ∃ η' > (0 : ℝ), η' ≤ η₁ ∧ η' ≤ e₁ ∧ η' ≤ e₂ ∧ η' ≤ e₃ :=
    ⟨min (min η₁ e₁) (min e₂ e₃), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨η', hη', hη₁', fun T Cl hCl htr ↦ ?_⟩
  have hTc : T.shift = -2 - Csh := htr.shift
  have hTshift : ((Y.level (2 * s - 2)).shrink η' hη').OuterChartShiftLE T.shift := by
    rw [hTc]
    exact (show (Y.level (2 * s - 2)).OuterChartShiftLE (-2 - Csh) from hshift _ le_rfl).shrink _ hη'
  -- The transition layer.
  obtain ⟨M, hM₀, hMm, hMM⟩ : ∃ M : ℝ, 0 < M ∧ (m₀ : ℝ) * D < M ∧ Ms + 1 < M :=
    ⟨max ((m₀ : ℝ) * D) (Ms + 1) + 1, by
      have h₁ := le_max_right ((m₀ : ℝ) * D) (Ms + 1)
      linarith only [h₁, hMs₀], (le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨J', hJ₁, hJ₂, hJ₃, hJ₄⟩ : ∃ J' : ℕ, m₀ ≤ J' ∧ s₀ ≤ J' ∧ A₁ ≤ J' ∧ mc + 2 ≤ J' :=
    ⟨max (max m₀ s₀) (max A₁ (mc + 2)), by omega, by omega, by omega, by omega⟩
  obtain ⟨ε₀, hε₀, hs, w₀, hw⟩ := T.exists_seedSourceExpansion M hi hM₀ (by linarith only [hhi₄, hR₂]) J'
  let Dl : OuterChartLayer T J' n :=
    { M := M, hi := hi, ε₀ := ε₀, M_pos := hM₀, hi_pos := _, lt_one := hε₀, pos := hw.pos, le_hi := by linarith only [hhi₄]
      small := hs, w := w₀, good := hw.good, residual := hw.residual }
  refine ⟨M, hi, ε₀, hM₀, _, hε₀, hs, J', w₀, hw, hMm, hJ₁, fun w ↦ ?_⟩
  have hmatch := hK _ (hcres η' hη' hηe₃) T htr.inward htr.outgoing hTshift htr.chart n hKn' J' hJ₄ Dl
  obtain ⟨t₁, ht₁, I, hI, hblock⟩ := hblock (H := (Y.level (2 * s - 2)).shrink η' hη') le_rfl htr.history (hheat _ _ _)
    htr.inward htr.outgoing hTshift hTc htr.quiet htr.inner (fun k q hq ↦ (htr.gap k q hq).1) (m' := A₁) le_rfl
      (hres η' hη' hηe₂ T htr.inward) Dl rfl (by omega) hmatch
  obtain ⟨e₄, he₄, hblock⟩ := hblock hη (min_le_left _ _)
  obtain ⟨ec, hec, ⟨e₅, he₅, hebd⟩, e₆, he₆, hinner⟩ := hinner η' hη' hηe₁ _ rfl htr.history
    htr.inward htr.outgoing htr.inner hD (fun k q hq ↦ (htr.gap k q hq).2) hMsD hCl hs hw.pos hMM hw.good (J' := J')
      (by omega) hJ₂ hw.residual
  obtain ⟨μ, hμ, hμb, hμe⟩ := hI.mean
  obtain ⟨e₇, he₇, hphase⟩ := hphase k rfl hkcs hkCz _ (by norm_num) hℓ htr.outgoing htr.inner Dl rfl hD hMs₀
    (fun k q hq ↦ (htr.gap k q hq).2) hMsD ht₁ hI hμe hμ hμb (M₁ := Ms + 1) hMM |-2 - Csh|
  obtain ⟨e₈, he₈, hlow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_outerFinal_low (M := Ms + 1) (by linarith only [hMs₀]) Mg |-2 - Csh| hMg)
  replace he₈ : 0 < e₈ := he₈
  refine ⟨min (min (min ε₀ e₄) (min e₅ e₆)) (min e₇ e₈), by
    have := hw.pos
    positivity, ?_⟩
  intro u hu q hm hqN g hg hv y₀ Kc cap t t' hth rd hval hsm hb u₀ hu₀ hfix
  have huε := (hu.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))).le
  have hu₄ := hu.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₅ := hu.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu₆ := hu.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu₇ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₈ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- One height, one set of references and one set of comparison data at the index `u`.
  have hε := u.eps_pos
  have hε₁ : u.eps ≤ 1 := (((Y.level (2 * s - 2)).shrink η' hη').scales u).eps_le_one
  have hε₂ : 0 < u.eps ^ 2 := pow_pos hε 2
  have horders : 4 * o.n₁ + 23 ≤ o.m := by
    have h₁ := o.seed_le
    have h₂ := o.readout_le
    have h₃ := o.mid_le
    omega
  have hn₁₂ := o.twelve_le
  obtain ⟨Hs, hHs, hHp, hlink⟩ := SeedTaperHistory.exists_outerExactQuietLink T u
  have hJ : u.eps * (u.radius / u.eps) = u.radius := mul_div_cancel₀ _ hε.ne'
  have hφ : graphTrialSeedLift (rd (hth.solver.mid u₀)) ∈ dampingTrialFields hth.solver rd := ⟨u₀, hu₀, rfl⟩
  obtain ⟨height, hh, hhp, hheight, hplace, hleft, hwords, hdata⟩ := hinner ⟨u, huε⟩ hu₆.le hHs hHp hlink hJ q hm hg hBrf hth
    horders hval (fun v ↦ (hsm v).of_le (by exact_mod_cast o.seed_le)) hb _ hφ
  have hdata := (hdata (R₁ := outerChartStart n + 1) (gap := u.eps ^ 2) (Ab := 1) (by linarith only) (by linarith only [hhi₄])
    (pow_le_pow_of_le_one hε.le hε₁ hp₂) le_rfl le_rfl).finalCompose_mono hε hε₁ (le_add_of_nonneg_right (zero_le_one' ℝ))
  have hlog : 0 ≤ (Ms + 1) * Real.log (1 / u.eps) :=
    mul_nonneg (by linarith only [hMs₀]) (Real.log_nonneg ((one_le_div hε).mpr hε₁))
  obtain ⟨Gs, Gl, hrefs, hT⟩ := hblock u huε hu₄.le hJ hHs hHp hlink (hec ⟨u, huε⟩).1 (hec ⟨u, huε⟩).2 hh hhp hplace.height_rate
    fun t ht θ y ↦ hheight t ⟨(mul_nonpos_of_nonneg_of_nonpos hε₂.le (by linarith only [hleft, hlog])).trans ht.1.le, ht.2.le⟩ θ y
  obtain ⟨Tc, ⟨-, -, -, -, -, hTl⟩, hclose⟩ := hT (le_max_left _ _) (le_max_right _ _) le_rfl le_rfl hplace hdata
  have hclose := fun U : Phys → ℝ ↦ hclose (U := U) (fun t ht₁ ht₂ θ y ↦ by
      have h₁ : u.eps ^ 2 * (t / u.eps ^ 2) = t := mul_div_cancel₀ _ hε₂.ne'
      have h₂ := hebd ⟨u, huε⟩ hu₅.le (t / u.eps ^ 2) ⟨by
        have h₃ := (lt_div_iff₀' hε₂).mpr ht₁
        linarith only [h₃, hleft], by
        have h₃ := (div_le_one hε₂).mpr ht₂
        linarith only [h₃, hhi₄, hR₂]⟩ θ y
      rwa [h₁] at h₂)
    (fun t ht θ y ↦ hheight t ⟨(mul_le_mul_of_nonneg_left hleft.le hε₂.le).trans ht.1.le, ht.2.le⟩ θ y)
    (fun r hr θ y v hv hv₁ hv₂ ↦ (hwords r ⟨hleft.trans hr.1, by linarith only [hr.2, hhi₄]⟩ θ y v hv hv₁ (by omega)).trans
      ((one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)))
  obtain ⟨hlow₁, hlow₂⟩ := hlow (show u.eps ∈ Ioo 0 e₈ from ⟨hε, hu₈⟩) T.shift (by rw [hTc])
  refine finalAssemblyComparison_of_data (by omega) hm.eps hm.alpha hm.scale hm.cut hm.omega
    (hm.seedInnerSeed_eq hs hw.good Ms g _).symm Tc (hclose) fun J D' ς v hv hQ ↦ ?_
  rw [hTl] at hv
  have hlowle : seedFixedPointLow Ms Cl u.eps ≤ 1 + u.eps ^ 2 * (T.shift - -((Ms + 1) * Real.log (1 / u.eps)) - 6 * Mg - 7) :=
    ((hplace.height_exact 0 y₀).trans_le (hplace.height_level 0 y₀)).le
  have hlow₀ : 1 ≤ seedFixedPointLow Ms Cl u.eps := by
    have h₁ : 0 ≤ Ms * Real.log (u.eps)⁻¹ := mul_nonneg hMs₀.le (Real.log_nonneg ((one_le_inv₀ hε).mpr hε₁))
    exact le_add_of_nonneg_right (mul_nonneg hε₂.le (by linarith only [h₁, hCl]))
  have ho := o.line_le
  refine hphase u huε hu₇ hm C hC hg hBrB hth (by omega) hlow₀
    (raySeedReadout_of_assembly (k := o.k) (by have := o.seed_le; omega) hval hsm hb) _ hφ (by omega) hlowle hv hrefs hQ hlow₁ ?_
      fun θ y ↦ (hplace.height_slab θ y).le
  rw [div_eq_inv_mul] at hlow₂
  exact hlow₂.trans_eq (by rw [one_div])

end NLW
