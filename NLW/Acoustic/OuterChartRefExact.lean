module

public import NLW.Acoustic.OuterChartRefChart
public import NLW.Acoustic.OuterChartRefExtend
public import NLW.Acoustic.OuterChartRefGraphPotential
public import NLW.Acoustic.OuterChartRefProfile
import all NLW.Acoustic.OuterChartRefControl
import all NLW.Acoustic.OuterChartRefUnlift
import all NLW.Acoustic.OuterFlatCauchyCoefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact chart solutions as references

Section 4.4, Proposition 4.6 and Section 6.3. An exact solution on a chart with (4.23) gives a
smooth periodic potential on the whole chart with all properties used by the comparison on the
sphere, at the points of a smaller disk and all times in `[ε² R₀, 3 / 2]`. The derivatives of the
potential along the initial graph are assumed to be of polynomial size in `ε⁻¹`.
-/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem tame_of_section {n : ℕ} {ε C : ℝ} {f : OuterChartPoint → ℝ} {t : ℝ} {Y : InwardTraceParameters}
    (hp : OuterChartPeriodic f) (h : IsTameAt n ε 1 C f (t, outerChartSection (outerChartCover Y))) :
    IsTameAt n ε 1 C f (t, Y) := by
  have hw (u : List (Option BootLetter)) : OuterChartPeriodic (outerChartWord (outerChartLetter ε) u f) := by
    induction u with
    | nil => exact hp
    | cons l u ih => exact ih.directional _
  intro u hu
  have he : outerChartWord (outerChartLetter ε) u f (t, outerChartSection (outerChartCover Y)) =
      outerChartWord (outerChartLetter ε) u f (t, Y) := outerChartField_cover (hw u) t Y
  rw [← he]
  exact h u hu

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile} {F : P → OuterFrame}

/-- Section 4.4 and Section 6.3: the exact chart solutions as references. The constant `C` depends
on the family of profiles, on `Q`, `R₀` and the orders; `q` and `ε₁` may also depend on the size `ε
^ (-q₀)` of the initial data. The initial time `ε² R₀` is at least twice the left end `a` of the
cylinder where the potential is given, and `R₀` is at least a number `Rm` which depends on the
family. Assumed are `IsExactOutgoing`, (4.23) through order `j ≥ M + 7`, and the bounds of the
spatial derivatives through order `M + 2` of the potential on the initial graph. The function `g` is
equal to `G` near the graphs, for the times in `[ε² R₀, 3 / 2]` and the points of the shrinking disk
with radius coordinate at most `r'`, and it solves the flat equation near the graphs in the open
interval. -/
theorem exists_outerChartRef_solution {j M : ℕ} (hM : M + 7 ≤ j) (h : OuterProfileBounds j ε Ω O F) :
    ∃ Rm ≥ (1 : ℝ), ∀ Q ≥ (0 : ℝ), ∀ R₀ ≥ Rm, ∃ C ≥ (0 : ℝ), ∀ q₀ : ℕ, ∃ q : ℕ, ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ →
      ∀ {J : ℕ} {L C₀ r r' a : ℝ} {o : ℝ × ℝ} {Gout G : OuterChartPoint → ℝ} {w₀ g₀ : InwardTraceParameters → ℝ}
        {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ},
      (O i).Periodic → 0 ≤ C₀ → r' < r → a ≤ ε i ^ 2 * R₀ / 2 →
      IsExactOutgoing (O i) (F i) (ε i) L C₀ R₀ o r a (13 / 8) (3 / 2) Gout w₀ g₀ G W w p →
      (∀ z, outerChartSlowPoint z ∈ slowCylinder o r a (13 / 8) → z ∈ Ω i ∧
        OuterProfile.radialVelocity Gout ((O i).graphPoint (ε i) z) = (O i).speed (F i) (ε i) z) →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
        ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C₀ R₀ r o j t) →
      (∀ Y : InwardTraceParameters, bootRadius o Y.1 ≤ r' → ∀ u : List BootLetter, u.length ≤ M + 2 →
        |outerChartWord (outerChartLetter (ε i)) (u.map some) (fun z ↦ G ((O i).graphPoint (ε i) z))
          (ε i ^ 2 * R₀, Y)| ≤ (ε i ^ q₀)⁻¹) →
      ∃ g : OuterChartPoint → ℝ, ContDiff ℝ ∞ g ∧ OuterChartPeriodic g ∧
        ∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (ε i ^ 2 * R₀) (3 / 2) → ζ.2.1 ∈ slowDisk C₀ (ε i) R₀ r o ζ.1 →
          bootRadius o ζ.2.1 ≤ r' → g =ᶠ[𝓝 ((O i).graphPoint (ε i) ζ)] G ∧
            OuterChartRefSolution (ε i) C (2 / 3 * ζ.1) M q (O i) (F i) g w p ζ ∧
              (ζ.1 ∈ Ioo (ε i ^ 2 * R₀) (3 / 2) → ∀ᶠ ζ in 𝓝 ζ,
                OuterProfile.flatResidual (F i) (ε i) L g ((O i).graphPoint (ε i) ζ) = 0) := by
  obtain ⟨qb, hqb, hQb⟩ := h.Q.bound
  refine ⟨8 * qb + 1, by linarith only [hqb], ?_⟩
  intro Q hQ R₀ hR₀
  have hR : 1 ≤ R₀ := le_trans (by linarith only [hqb]) hR₀
  obtain ⟨C, hC, hcb⟩ := h.exists_outerChartRef_chartBounds (M := M) (by omega) hQ hR
  obtain ⟨ε₂, hε₂, hprof⟩ := h.exists_outerChartRef_profile (n := M + 2) (by omega)
  obtain ⟨Cd, hCd, hdb⟩ := h.bounded_d.nonneg_bound
  obtain ⟨Cu, hCu, hub⟩ := h.bounded_speed.nonneg_bound
  choose Cq hCq hqs using fun l ↦ (h.Q.space l).nonneg_bound
  have hSq : 0 ≤ ∑ l, Cq l := Finset.sum_nonneg fun l _ ↦ hCq l
  have hD := ChartSystem.capConstant_nonneg j
  let Kw := 2 * Q * ChartSystem.capConstant j
  have hKw : 0 ≤ Kw := by positivity
  let Kp := 2 ^ (M + 2) * (Cd * (Cu + Kw))
  have hKp : 0 ≤ Kp := by positivity
  obtain ⟨K, hK, hunlift⟩ := exists_outerChartRef_unlift (M + 2) (C := Cd + ∑ l, Cq l) (by positivity)
  have hK₀ := zero_le_one.trans hK
  let c := 33 * qb + R₀ + 8 * Kw + K * (1 + Kp) + 1
  have hc : 0 < c := by positivity
  refine ⟨C, hC, fun q₀ ↦ ⟨3 * (M + 2) + 1 + (2 * (M + 2) + q₀ + 1), min ε₂ (1 / c), by positivity, ?_⟩⟩
  intro i hi J L C₀ r r' a o Gout G w₀ g₀ W w p hOp hC₀ hrr ha E hcyl hctrl hinit
  obtain ⟨hε, hε₁⟩ := h.small i
  have hsum : ε i * c ≤ 1 := (le_div_iff₀ hc).mp (hi.trans (min_le_right _ _))
  have hprof := hprof i (hi.trans (min_le_left _ _))
  have hO := h.smooth i
  set s₀ := ε i ^ 2 * R₀ with hs₀
  have hR₀p : 0 < R₀ := zero_lt_one.trans_le hR
  have hs₀p : 0 < s₀ := mul_pos (sq_pos_of_pos hε) hR₀p
  have hsq : ε i ^ 2 ≤ ε i := by
    rw [sq]
    exact mul_le_of_le_one_left hε.le hε₁
  have p₁ := mul_nonneg hε.le hqb
  have p₂ := mul_nonneg hε.le hR₀p.le
  have p₃ := mul_nonneg hε.le hKw
  have p₄ := mul_nonneg hε.le (mul_nonneg hK₀ (add_nonneg zero_le_one hKp))
  have hsum' : 33 * (ε i * qb) + ε i * R₀ + 8 * (ε i * Kw) + ε i * (K * (1 + Kp)) + ε i ≤ 1 := by
    refine le_trans (le_of_eq ?_) hsum
    simp only [c]
    ring
  have hs₀1 : s₀ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hsq hR₀p.le
    linarith only [this, hsum', p₁, p₃, p₄, hε]
  have hq2 : ε i ^ 2 * qb ≤ 1 / 33 := by
    have := mul_le_mul_of_nonneg_right hsq hqb
    linarith only [this, hsum', p₂, p₃, p₄, hε]
  have hq3 : 2 * (ε i ^ 2 * qb) < s₀ / 4 := by
    have h₁ := mul_lt_mul_of_pos_left (show 8 * qb < R₀ by linarith only [hR₀]) (sq_pos_of_pos hε)
    rw [hs₀]
    linarith only [h₁]
  -- The potential on the whole chart.
  obtain ⟨g, hg, hgp, hgG⟩ := exists_outerChartRef_extension (s₀ := s₀) (T := 3 / 2) (a' := 3 / 4 * s₀)
    (b' := 25 / 16) hO E.exact.isOpen E.exact.smooth E.exact.periodic E.mem
      (fun z hz ↦ hQb i z (hcyl z hz).1) (by linarith only [ha, hs₀p]) (by linarith only [hs₀1])
        (by norm_num) hrr (by positivity) (by linarith only [hq3]) (by linarith only [hq2])
  refine ⟨g, hg, hgp, fun ζ hζt hζd hζr ↦ ⟨hgG ζ hζt hζr, ?_, fun hζo ↦ ?_⟩⟩
  swap
  · -- The flat equation near the graphs.
    have hτ : ((ζ.1, ζ.2.1) : ℝ × (ℝ × ℝ)) ∈ slowCone C₀ (ε i) R₀ o r (3 / 2) := ⟨hζo, hζd⟩
    have h₁ : outerChartSlowPoint ⁻¹' slowCone C₀ (ε i) R₀ o r (3 / 2) ∈ 𝓝 ζ :=
      contDiff_outerChartSlowPoint.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_slowCone hε hR₀p).mem_nhds hτ)
    have h₂ := (OuterProfile.contDiff_graphPoint (ε := ε i) hO.Q).continuous.continuousAt.eventually
      (hgG ζ hζt hζr).eventuallyEq_nhds
    filter_upwards [h₁, h₂] with z hz hz'
    rw [OuterProfile.flatResidual_germ hz' L]
    exact E.exact.flat z hz
  have hgpc : Continuous ((O i).graphPoint (ε i)) := (OuterProfile.contDiff_graphPoint hO.Q).continuous
  have hcm {τ : ℝ} (hτ : τ ∈ Icc s₀ (3 / 2)) : ((τ, ζ.2.1) : ℝ × (ℝ × ℝ)) ∈ slowCylinder o r a (13 / 8) :=
    ⟨⟨by linarith only [ha, hs₀p, hτ.1], by linarith only [hτ.2]⟩, hζr.trans_lt hrr⟩
  have hlow {τ : ℝ} (hτ : τ ∈ Icc s₀ ζ.1) : ζ.2.1 ∈ slowDisk C₀ (ε i) R₀ r o τ :=
    slowDisk_antitone hC₀ hε hR₀p le_rfl hτ.1 hτ.2 hζd
  have hsub {τ : ℝ} (hτ : τ ∈ Icc s₀ ζ.1) : τ ∈ Icc s₀ (3 / 2) := ⟨hτ.1, hτ.2.trans hζt.2⟩
  -- The velocity near the graphs.
  have hvel {τ : ℝ} (hτ : τ ∈ Icc s₀ (3 / 2)) : ∀ᶠ z in 𝓝 ((τ, ζ.2) : OuterChartPoint),
      OuterProfile.radialVelocity g ((O i).graphPoint (ε i) z) = (O i).speed (F i) (ε i) z + w z := by
    have h₁ : outerChartSlowPoint ⁻¹' slowCylinder o r a (13 / 8) ∈ 𝓝 ((τ, ζ.2) : OuterChartPoint) :=
      contDiff_outerChartSlowPoint.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_slowCylinder o r a (13 / 8)).mem_nhds (hcm hτ))
    have h₂ := hgpc.continuousAt.eventually (OuterProfile.radialVelocity_germ (hgG (τ, ζ.2) hτ hζr))
    filter_upwards [h₁, h₂] with z hz hz'
    have h₃ := E.velocity z hz
    rw [hz']
    change w z = OuterProfile.radialVelocity G _ - OuterProfile.radialVelocity Gout _ at h₃
    rw [(hcyl z hz).2] at h₃
    linarith only [h₃]
  -- The representative of the angles.
  let x := outerChartCover ζ.2
  have hxΩ {τ : ℝ} (hτ : τ ∈ Icc s₀ (3 / 2)) : ((τ, outerChartSection x) : OuterChartPoint) ∈ Ω i := by
    have h₁ : outerChartSlowPoint ((τ, outerChartSection x) : OuterChartPoint) ∈ slowCylinder o r a (13 / 8) :=
      hcm hτ
    exact (hcyl _ h₁).1
  have hxd {τ : ℝ} (hτ : τ ∈ Icc s₀ ζ.1) : x ∈ bootSlabDisk C₀ (ε i) R₀ r o τ := cover_mem_slab (hlow hτ)
  have hsec {f : OuterChartPoint → ℝ} (hf : OuterChartPeriodic f) (τ : ℝ) :
      f (τ, outerChartSection x) = f (τ, ζ.2) := outerChartField_cover hf τ ζ.2
  have hwt {τ : ℝ} (hτ : τ ∈ Icc s₀ ζ.1) (u : List (Option BootLetter)) (hu : u.length ≤ M + 2) :
      |outerChartWord (outerChartLetter (ε i)) u w (τ, outerChartSection x)| ≤ Kw * ε i := by
    rw [word_eq_jet E.smooth_w]
    exact ((hctrl τ (hsub hτ)).abs_le hQ hε hε₁ hR hτ.1 (hsub hτ).2 (hxd hτ)
      (z := (u : Multiset ChartMixed)) (by rw [Multiset.coe_card]; omega)).1
  have ht₀ : ζ.1 ∈ Icc s₀ ζ.1 := ⟨hζt.1, le_rfl⟩
  have hwsmall : |w (ζ.1, outerChartSection x)| ≤ 1 / 8 := by
    refine (hwt ht₀ [] (Nat.zero_le _)).trans ?_
    linarith only [hsum', p₁, p₂, p₄, hε]
  have hwζ : |w ζ| ≤ 1 / 8 := by
    have h₁ := hsec E.periodic_w ζ.1
    rw [h₁] at hwsmall
    exact hwsmall
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hprof ζ (hcyl ζ (hcm hζt)).1 (hs₀p.le.trans hζt.1) (by linarith only [hζt.2])
  have hb := hcb i (p := p) E.smooth_w E.ne_zero hζt.1 hζt.2 (hctrl ζ.1 hζt) x (hxd ht₀) (hxΩ hζt)
    (hwsmall.trans (by norm_num))
  have hSp := hOp.speed (F := F i) (ε := ε i)
  have hAp : OuterChartPeriodic ((O i).system (F i) (ε i) w p).A := by
    have h₁ : OuterChartPeriodic fun z : OuterChartPoint ↦ z.1 := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    exact ((h₁.map₂ (hOp.a₁ (F := F i) (ε := ε i)) fun a b ↦ a + ε i ^ 2 * b).map₂
      (E.periodic_w.map₂ hSp fun a b ↦ (a, b)) fun a b ↦ a - b.1 * (b.2⁻¹ * (b.2 + b.1)⁻¹))
  have hd₁p := hOp.d₁ (ε := ε i)
  have hVp : OuterChartPeriodic fun ζ ↦ (O i).speed (F i) (ε i) ζ + w ζ := hSp.map₂ E.periodic_w (· + ·)
  have hA := abs_le.mp ((hctrl ζ.1 hζt).2 x (hxd ht₀)).1
  rw [outerChartRef_time_jet, hsec hAp ζ.1] at hA
  -- The products of the speed of the graph and the velocity.
  have hprod {τ : ℝ} (hτ : τ ∈ Icc s₀ ζ.1) : IsTameAt (M + 2) (ε i) 1 Kp (fun z ↦ (O i).d (ε i) z *
      ((O i).speed (F i) (ε i) z + w z)) (τ, ζ.2) := by
    refine tame_of_section ((hOp.d (ε := ε i)).map₂ hVp (· * ·)) ?_
    have hU : ContDiff ℝ ∞ ((O i).speed (F i) (ε i)) := hO.speed
    have hds : ContDiff ℝ ∞ ((O i).d (ε i)) := hO.d
    have t₁ := (isTameAt_of_scaled (n := M + 2) hds hε.le hε₁ fun u hu ↦
      hdb u (by omega) i _ (hxΩ (hsub hτ))).weaken hε₁
    have t₂ := (isTameAt_of_scaled (n := M + 2) hU hε.le hε₁ fun u hu ↦
      hub u (by omega) i _ (hxΩ (hsub hτ))).weaken hε₁
    have t₃ : IsTameAt (M + 2) (ε i) 1 Kw w (τ, outerChartSection x) := by
      have key (u : List (Option BootLetter)) (hu : u.length ≤ M + 2) :=
        (hwt hτ u hu).trans (mul_le_of_le_one_right hKw hε₁)
      exact fun u hu ↦ ⟨key u hu, fun _ ↦ (key u hu).trans_eq (mul_one _).symm⟩
    exact t₁.mul (t₂.add t₃ hU E.smooth_w) hds (hU.add E.smooth_w) zero_le_one
  -- The derivatives of the potential along the graphs.
  have hpot : IsTameAt (M + 2) (ε i) 1 ((ε i ^ q₀)⁻¹ + Kp) (fun z ↦ g ((O i).graphPoint (ε i) z)) (ζ.1, ζ.2) := by
    refine outerChartRef_potential_tame hO hg E.smooth_w hε hε₁ hζt.1 (by linarith only [hζt.2, hs₀p])
      (fun τ hτ ↦ hvel (hsub hτ)) (fun τ hτ ↦ hprod hτ) (fun u hu ↦ ?_) (by positivity)
    have h₁ : (fun z ↦ g ((O i).graphPoint (ε i) z)) =ᶠ[𝓝 ((s₀, ζ.2) : OuterChartPoint)]
        fun z ↦ G ((O i).graphPoint (ε i) z) :=
      hgpc.continuousAt.eventually (hgG (s₀, ζ.2) ⟨le_rfl, by linarith only [hs₀1]⟩ hζr)
    rw [(outerChartRef_word_congr h₁ _).self_of_nhds]
    exact hinit ζ.2 hζr u hu
  have hword : OuterChartRefBounded 1 1 (M + 2) (ε i ^ (3 * (M + 2) + 1 + (2 * (M + 2) + q₀ + 1)))⁻¹ g
      ((O i).graphPoint (ε i) ζ) := by
    have h₁ := hunlift hε hε₁ hO b₁ ?_ (fun l ↦ ?_) hg hpot
    · refine h₁.mono ?_
      have i₁ : 1 ≤ (ε i ^ q₀)⁻¹ := (one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)
      have i₂ : K * (1 + Kp) ≤ (ε i)⁻¹ := by
        rw [← one_div, le_div_iff₀ hε]
        linarith only [hsum', p₁, p₂, p₃, hε]
      have i₃ : (ε i ^ q₀)⁻¹ + Kp ≤ (ε i ^ q₀)⁻¹ * (1 + Kp) := by
        have := mul_le_mul_of_nonneg_right i₁ hKp
        linarith only [this]
      calc K * ((ε i)⁻¹ ^ (2 * (M + 2)) * ((ε i ^ q₀)⁻¹ + Kp)) ≤
            K * ((ε i)⁻¹ ^ (2 * (M + 2)) * ((ε i ^ q₀)⁻¹ * (1 + Kp))) := by gcongr
        _ = (ε i)⁻¹ ^ (2 * (M + 2)) * (ε i ^ q₀)⁻¹ * (K * (1 + Kp)) := by ring
        _ ≤ (ε i)⁻¹ ^ (2 * (M + 2)) * (ε i ^ q₀)⁻¹ * (ε i)⁻¹ := by gcongr
        _ = (ε i ^ (2 * (M + 2) + q₀ + 1))⁻¹ := by
          rw [pow_succ, pow_add, mul_inv, mul_inv, inv_pow]
        _ ≤ _ := inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_left _ _))
    · have t₁ := (isTameAt_of_scaled (n := M + 2) (z := ζ) hO.d hε.le hε₁ fun u hu ↦
        hdb u (by omega) i _ (hcyl ζ (hcm hζt)).1).weaken hε₁
      exact t₁.mono zero_le_one (le_add_of_nonneg_right hSq)
    · have t₁ := (isTameAt_of_scaled (n := M + 2) (z := ζ) ((h.Q.space l).1 i) hε.le hε₁ fun u hu ↦
        hqs l u (by omega) i _ (hcyl ζ (hcm hζt)).1).weaken hε₁
      refine t₁.mono zero_le_one ((Finset.single_le_sum (fun l _ ↦ hCq l) (Finset.mem_univ l)).trans ?_)
      exact le_add_of_nonneg_left hCd
  have hslope (v : Fin 2) := hOp.dir ((F i).Y (ε i) v)
  refine ⟨hO, hOp.Q, hg, hgp, h.ne_zero i, E.ne_zero, hvel hζt, b₁, b₂, ?_, ?_, ?_, b₄,
    ⟨hb.fast, hb.time.of_section hAp, hb.speed.of_section hd₁p, fun v ↦ (hb.slope v).of_section (hslope v),
      fun u v ↦ (hb.slope₂ u v).of_section ((hslope v).directional _),
      hb.speed_time.of_section (hd₁p.directional _), fun v ↦ (hb.speed_slope v).of_section (hd₁p.directional _),
      hb.react.of_section ((hVp.directional (1, 0)).map₂ hVp fun a b ↦ a * b⁻¹ ^ 2)⟩,
    b₅.mono (inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_right _ _))), hword⟩
  · linarith only [b₃, (abs_le.mp hwζ).1]
  · linarith only [hA.1]
  · linarith only [hA.2, hζt.2]

end OuterProfileBounds

end NLW
