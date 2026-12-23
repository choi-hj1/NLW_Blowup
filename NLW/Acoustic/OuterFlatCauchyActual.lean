module

public import NLW.Acoustic.OuterFlatCauchyExact
public import NLW.Acoustic.OuterChartDataActualSystem
public import NLW.Acoustic.OuterChartBootMatched

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact outgoing solution for the leading outgoing problem

Section 4.4, Proposition 4.6: for the actual outgoing potential `G^out` in the charts, Cauchy data
at `s₀ = ε² R₀` give an exact solution of the flat equation over the shrinking disks up to `s = 3 /
2`, with the bounds (4.23). This is conditional: the bounds of the chart input and of its shifts are
assumed, and it is assumed that every exact solution with these data on a short interval matches the
transition approximation at `s₀`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- The initial bounds with a larger constant. -/
theorem ChartSystem.IsInitialPointwise.mono_const {S : ChartSystem} {ε C R₀ r : ℝ} {o : ℝ × ℝ} {j : ℕ}
    {c c' c₁ : ℝ} (h : S.IsInitialPointwise ε C R₀ r o j c c₁) (hε : 0 < ε) (hR : 1 ≤ R₀)
    (hc : c ≤ c') : S.IsInitialPointwise ε C R₀ r o j c' c₁ := by
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have hl : 0 ≤ ChartSystem.layerLog R₀ := zero_le_one.trans (ChartSystem.one_le_layerLog hR)
  intro z hz x hx
  obtain ⟨h₁, h₂⟩ := h z hz x hx
  exact ⟨fun h₀ ↦ ⟨(h₁ h₀).1.trans (mul_le_mul_of_nonneg_right hc (by positivity)), (h₁ h₀).2⟩,
    fun h₀ ↦ ⟨(h₂ h₀).1.trans (mul_le_mul_of_nonneg_right hc (by positivity)),
      fun v ↦ ((h₂ h₀).2 v).trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩⟩

/-- Section 4.4, (4.24): matching at `s₀` gives the initial bounds on the disk for a solution of the
difference system over the shrinking disks on a short interval. -/
theorem OuterProfileBounds.exists_initialPointwise {P : Type*} {ε : P → ℝ}
    {Ω : P → Set OuterChartPoint} {O : P → OuterProfile} {F : P → OuterFrame} (J j : ℕ)
    (h : OuterProfileBounds j ε Ω O F) {Γmax D : ℝ} (hmax : 0 < Γmax) (hD : 0 ≤ D) :
    ∃ c, 0 ≤ c ∧ ∀ i {R₀ T : ℝ}, 1 ≤ R₀ → 0 ≤ T → T * ε i * R₀ ≤ 1 →
      ∀ {L : OuterInitialLayer} {C r s : ℝ} {o : ℝ × ℝ}, ε i ^ 2 * R₀ < s →
      (∀ z, (O i).speed (F i) (ε i) z + L.w z ≠ 0) →
      ((O i).system (F i) (ε i) L.w (L.p (F i) (ε i))).Solves (ε i)
        (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j) (outerChartRegion C (ε i) R₀ r o s) →
      (∀ x ∈ bootSlabDisk C (ε i) R₀ r o (ε i ^ 2 * R₀),
        (ε i ^ 2 * R₀, outerChartSection x) ∈ Ω i) →
      (∀ x ∈ bootSlabDisk C (ε i) R₀ r o (ε i ^ 2 * R₀),
        L.Matches (j + 1) (ε i) R₀ T Γmax D (outerChartSection x)) →
      ((O i).jetSystem (F i) (ε i) J L.w (L.p (F i) (ε i))).IsInitialPointwise (ε i) C R₀ r o j c
        (c * T) := by
  obtain ⟨c, hc, hdata⟩ := h.exists_initial_data j hmax hD
  refine ⟨c, hc, fun i R₀ T hR hT hsmall L C r s o hs hne hsol hΩ hmatch z hz x hx ↦ ?_⟩
  have hε := (h.small i).1
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have hs₀ : 0 < ε i ^ 2 * R₀ := by positivity
  have hopen : IsOpen (outerChartRegion C (ε i) R₀ r o s) :=
    (isOpen_slowCone (C := C) (o := o) (r := r) (s := s) hε hR₀).preimage
      contDiff_outerChartSlowPoint.continuous
  -- The initial point is a limit of points where the equations hold.
  have hcl : (ε i ^ 2 * R₀, outerChartSection x) ∈ closure (outerChartRegion C (ε i) R₀ r o s) := by
    have hx' : bootRadius o x.2 < r - outgoingReach C (ε i) R₀ (ε i ^ 2 * R₀) := by
      rw [bootSlabDisk_eq] at hx
      exact mem_chartDisk.mp hx
    have hc : ContinuousAt (fun t ↦ r - outgoingReach C (ε i) R₀ t) (ε i ^ 2 * R₀) :=
      (hasDerivAt_outgoingReach hε hR₀ hs₀).continuousAt.const_sub r
    have hev : ∀ᶠ t in 𝓝[>] (ε i ^ 2 * R₀),
        (t, outerChartSection x) ∈ outerChartRegion C (ε i) R₀ r o s := by
      filter_upwards [(hc.eventually_const_lt hx').filter_mono nhdsWithin_le_nhds,
        Ioo_mem_nhdsGT hs] with t h₁ h₂
      exact ⟨h₂, h₁⟩
    have hlim : Tendsto (fun t : ℝ ↦ (t, outerChartSection x)) (𝓝[>] (ε i ^ 2 * R₀))
        (𝓝 (ε i ^ 2 * R₀, outerChartSection x)) :=
      ((continuous_id.prodMk continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto hlim hev
  obtain ⟨h₁, h₂, h₃⟩ := hdata i hR hT hsmall hopen (hmatch x hx) hne hsol hcl (hΩ x hx) z hz
  exact ⟨fun h₀ ↦ ⟨h₁, fun v ↦ (h₃ v).1 h₀⟩, fun h₀ ↦
    ⟨h₂ (Nat.one_le_iff_ne_zero.mp h₀), fun v ↦ (h₃ v).2 (Nat.one_le_iff_ne_zero.mp h₀)⟩⟩

variable {P : Type*} {N Λ : ℕ} {ε a : P → ℝ} {I : P → OuterChartInput} {g : P → OuterChartShift}

/-- The properties of the outgoing profiles with the clamp `χ`, for the scales `ε i ≤ ε₂`: the uniform bounds
of all orders, the bounds of the slow parts, the lower bound of the velocity everywhere, and on the
region of the graphs the relation to the outgoing velocity and to the remainder of the equation. -/
structure OuterChartActualProfile {P : Type*} (N Λ : ℕ) (ε a : P → ℝ) (I : P → OuterChartInput)
    (g : P → OuterChartShift) (χ : ℝ → ℝ) (ε₂ : ℝ) : Prop where
  pos : 0 < ε₂
  bounds : ∀ n, OuterProfileBounds n (fun i : {i // ε i ≤ ε₂} ↦ ε i.1)
    (fun i ↦ outerChartGraphRegion (a i.1))
    (fun i ↦ outerChartActual N Λ (ε i.1) (I i.1) (g i.1) χ) fun _ ↦ outerChartActualFrame N Λ
  slow : ∀ n, OuterProfileSlow n (fun i : {i // ε i ≤ ε₂} ↦ ε i.1)
    (fun i ↦ outerChartGraphRegion (a i.1)) fun i ↦ outerChartActual N Λ (ε i.1) (I i.1) (g i.1) χ
  speed : ∀ i, ε i ≤ ε₂ → ∀ z, 3 / 4 ≤
    (outerChartActual N Λ (ε i) (I i) (g i) χ).speed (outerChartActualFrame N Λ) (ε i) z
  graph : ∀ i, ε i ≤ ε₂ → ∀ z ∈ outerChartGraphRegion (a i), ∀ x : OutgoingJetPoint,
    x = (((outerChartActual N Λ (ε i) (I i) (g i) χ).height (ε i) z - 1) / ε i, z.2) →
    x ∈ outerChartJetDomain (ε i) ∧ outerChartVelocity N Λ (ε i) (I i) x ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
    (outerChartActual N Λ (ε i) (I i) (g i) χ).speed (outerChartActualFrame N Λ) (ε i) z =
      outerChartVelocity N Λ (ε i) (I i) x ∧
    (outerChartActual N Λ (ε i) (I i) (g i) χ).e z = outerChartRemainder N Λ (ε i) (I i) x

/-- Section 4.4, Proposition 4.6, for the leading outgoing problem, with the exact solution
constructed. The order of the constants is: the clamp and the transport bound `κ`; the reach
constant `C`; the data bounds `Γmax`, `D`, `B₀`; `Q` and `Rmin`; `R₀`; `T`; and then `ε₁`. The
member `i`, that is the chart, the envelope and the scale, comes last. The data at `s₀ = ε² R₀` are
the differences `w₀`, `g₀` of the velocity and of the potential to those of `G^out` on the graphs,
smooth and periodic, with `|w₀| ≤ B₀ ε² (1 + log R₀)`. The hypothesis `hmatch` says that every exact
solution with these data on a short interval matches the transition approximation at `s₀`. Then
there is an exact solution over the shrinking disks up to `s = 3 / 2` with these data, and its
unknowns satisfy (4.23). No existence or continuation property is assumed. The properties of the
profiles with the clamp `χ` are part of the conclusion. -/
theorem exists_outerChartActual_exact_bounds (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N)
    (hΛ : 4 ≤ Λ) (hg : OuterChartShiftBounds N Λ ε a I g) (j : ℕ) (hj : 22 ≤ j) :
    ∃ χ : ℝ → ℝ, ∃ κ : ℝ, (∃ ε₂, OuterChartActualProfile N Λ ε a I g χ ε₂) ∧ ∀ C, 4 ≤ C → 3 * κ ≤ C → ∀ {Γmax D B₀ : ℝ}, 0 < Γmax → 0 ≤ D → 0 ≤ B₀ →
      ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ T ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ),
      ∀ i, ε i ≤ ε₁ → ∀ {r : ℝ} {o : ℝ × ℝ}, a i < ε i ^ 2 * R₀ → 5 + 4 * C ≤ r →
        (∀ y, bootRadius o y < r → y ∈ (I i).disk) →
        let O := outerChartActual N Λ (ε i) (I i) (g i) χ
        let F := outerChartActualFrame N Λ
        let Gout := outerChartPhysical N Λ (ε i) (I i)
        ∀ {w₀ g₀ : InwardTraceParameters → ℝ}, ContDiff ℝ ∞ w₀ →
        (OuterChartPeriodic fun z ↦ w₀ z.2) → ContDiff ℝ ∞ g₀ → (OuterChartPeriodic fun z ↦ g₀ z.2) →
        (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
          |w₀ Y| ≤ B₀ * (ε i ^ 2 * ChartSystem.layerLog R₀)) →
        (∀ {s : ℝ} {G : OuterChartPoint → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
          {p : Fin 2 → OuterChartPoint → ℝ}, ε i ^ 2 * R₀ < s → s ≤ 3 / 2 →
          IsExactOutgoing O F (ε i) (ε i ^ 2 * (I i).source) C R₀ o (r - 1) (a i) (13 / 8) s Gout
            w₀ g₀ G W w p →
          ∃ L : OuterInitialLayer, L.w = w ∧ L.p F (ε i) = p ∧
            ∀ x ∈ bootSlabDisk C (ε i) R₀ (r - 1) o (ε i ^ 2 * R₀),
              L.Matches (j + 1) (ε i) R₀ T Γmax D (outerChartSection x)) →
        ∃ G W w p, IsExactOutgoing O F (ε i) (ε i ^ 2 * (I i).source) C R₀ o (r - 2) (a i) (13 / 8)
            (3 / 2) Gout w₀ g₀ G W w p ∧
          (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ Y : InwardTraceParameters,
            Y.1 ∈ slowDisk C (ε i) R₀ (r - 2) o t → |w (t, Y)| ≤ 1 / 4) ∧
          ∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
            (O.jetSystem F (ε i) (10 * N) w p).IsOutControl Q (ε i) C R₀ (r - 2) o j t := by
  obtain ⟨χ, ε₀, hε₀, hb, hm, hs, hr⟩ := exists_outerChartActual h hN hΛ hg
  obtain ⟨B, hB⟩ := (hb 0).frame
  choose A hA₀ hA using fun v : Fin 2 ↦ ((hb 0).Q.dir (V := fun i ↦
    (outerChartActualFrame N Λ).Y (ε i.1) v) (C := B) fun i j ↦ (hB i j).2 v).bound
  refine ⟨χ, 2 * (A 0 + A 1), ⟨ε₀, hε₀, hb, hm, hs, hr⟩, fun C hC hCκ Γmax D B₀ hmax hD hB₀ ↦ ?_⟩
  have hκ (i : {i // ε i ≤ ε₀}) (v) (z) (hz : z ∈ outerChartGraphRegion (a i.1)) :
      |outerDir ((outerChartActualFrame N Λ).Y (ε i.1) v)
        (outerChartActual N Λ (ε i.1) (I i.1) (g i.1) χ).Q z| ≤ 2 * (A 0 + A 1) / 2 := by
    refine (hA v i z hz).trans ?_
    fin_cases v
    · change A 0 ≤ _
      linarith [hA₀ 1]
    · change A 1 ≤ _
      linarith [hA₀ 0]
  obtain ⟨c, hc, hpoint⟩ := (hb j).exists_initialPointwise (10 * N) j hmax hD
  obtain ⟨Q, hQ, Rmin, hRmin, hR⟩ := (hb _).exists_exact_of_cauchy (J := 10 * N)
    (by omega) j hj (hm _) (fun _ ↦ rfl) hC hCκ hκ (c₀ := c + B₀) (add_nonneg hc hB₀)
  refine ⟨Q, hQ, Rmin, hRmin, fun R₀ hR₀ T hT ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hmain⟩ := hR R₀ hR₀ (c * T) (mul_nonneg hc hT)
  have hR₁ : 1 ≤ R₀ := hRmin.trans hR₀
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR₁
  refine ⟨min ε₀ (min ε₁ (1 / (T * R₀ + 1))), by positivity, ?_⟩
  intro i hi r o ha hr' hdisk O F Gout w₀ g₀ hw₀ hw₀p hg₀ hg₀p hsize hmatch
  have hi₀ := hi.trans (min_le_left _ _)
  have hi₁ := hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hi₂ := hi.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε := (h.small i).1
  have hsmall : T * ε i * R₀ ≤ 1 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < T * R₀ + 1)).mp hi₂
    linarith only [h₁, hε]
  have hl : 0 ≤ ChartSystem.layerLog R₀ := zero_le_one.trans (ChartSystem.one_le_layerLog hR₁)
  -- The outgoing potential on the graphs.
  have hx (z : OuterChartPoint) (hz : outerChartSlowPoint z ∈ slowCylinder o r (a i) (13 / 8)) :=
    hr i hi₀ z hz.1 (outerChartUnscale (ε i) (O.graphPoint (ε i) z)) rfl
  have hdom (z : OuterChartPoint) (hz : outerChartSlowPoint z ∈ slowCylinder o r (a i) (13 / 8)) :
      O.graphPoint (ε i) z ∈ outerChartPhysicalDomain := by
    have h₄ : 1 + ε i * (outerChartUnscale (ε i) (O.graphPoint (ε i) z)).1 ∈ Ioo (-1 : ℝ) 1 :=
      (hx z hz).1
    rwa [outerChartUnscale_one hε.ne'] at h₄
  have hpot : IsGraphPotential O F (ε i) (ε i ^ 2 * (I i).source) (slowCylinder o r (a i) (13 / 8))
      outerChartPhysicalDomain Gout := by
    refine ⟨isOpen_outerChartPhysicalDomain, outerChartPhysical_smooth h hN hΛ i, hdom,
      fun z hz k ↦ outerChartPhysical_turn h hN hΛ i (hdom z hz) k, fun z hz ↦
        (outerChartPhysical_velocity h hN hΛ i (hdom z hz)).trans (hx z hz).2.2.1.symm,
      fun z hz ↦ ?_⟩
    have hv : outerChartVelocity N Λ (ε i) (I i)
        (outerChartUnscale (ε i) (O.graphPoint (ε i) z)) ≠ 0 :=
      ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hx z hz).2.1.1).ne'
    rw [outerChartPhysical_residual h hN hΛ i (hdom z hz) (hdisk _ hz.2) hv, (hx z hz).2.2.2]
  refine hmain ⟨i, hi₀⟩ hi₁ (r := r) (a := a i) (b := 13 / 8) (o := o) hr' ha (by norm_num)
    (fun z hz ↦ hz.1) hpot hw₀ hw₀p hg₀ hg₀p (fun Y hY ↦ (hsize Y hY).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by positivity))) ?_
  intro s G W w p hs hs' hE
  obtain ⟨L, hLw, hLp, hL⟩ := hmatch hs hs' hE
  subst hLw hLp
  exact (hpoint ⟨i, hi₀⟩ hR₁ hT hsmall hs hE.ne_zero hE.solves
    (fun x _ ↦ ⟨ha, (hs.trans_le hs').trans (by norm_num)⟩) hL).mono_const hε hR₁
      (le_add_of_nonneg_right hB₀)

/-- The conclusion of `exists_outerChartActual_exact_bounds` without the properties of the profiles. -/
theorem exists_outerChartActual_exact (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N)
    (hΛ : 4 ≤ Λ) (hg : OuterChartShiftBounds N Λ ε a I g) (j : ℕ) (hj : 22 ≤ j) :
    ∃ χ : ℝ → ℝ, ∃ κ : ℝ, ∀ C, 4 ≤ C → 3 * κ ≤ C → ∀ {Γmax D B₀ : ℝ}, 0 < Γmax → 0 ≤ D → 0 ≤ B₀ →
      ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ T ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ),
      ∀ i, ε i ≤ ε₁ → ∀ {r : ℝ} {o : ℝ × ℝ}, a i < ε i ^ 2 * R₀ → 5 + 4 * C ≤ r →
        (∀ y, bootRadius o y < r → y ∈ (I i).disk) →
        let O := outerChartActual N Λ (ε i) (I i) (g i) χ
        let F := outerChartActualFrame N Λ
        let Gout := outerChartPhysical N Λ (ε i) (I i)
        ∀ {w₀ g₀ : InwardTraceParameters → ℝ}, ContDiff ℝ ∞ w₀ →
        (OuterChartPeriodic fun z ↦ w₀ z.2) → ContDiff ℝ ∞ g₀ → (OuterChartPeriodic fun z ↦ g₀ z.2) →
        (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
          |w₀ Y| ≤ B₀ * (ε i ^ 2 * ChartSystem.layerLog R₀)) →
        (∀ {s : ℝ} {G : OuterChartPoint → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
          {p : Fin 2 → OuterChartPoint → ℝ}, ε i ^ 2 * R₀ < s → s ≤ 3 / 2 →
          IsExactOutgoing O F (ε i) (ε i ^ 2 * (I i).source) C R₀ o (r - 1) (a i) (13 / 8) s Gout
            w₀ g₀ G W w p →
          ∃ L : OuterInitialLayer, L.w = w ∧ L.p F (ε i) = p ∧
            ∀ x ∈ bootSlabDisk C (ε i) R₀ (r - 1) o (ε i ^ 2 * R₀),
              L.Matches (j + 1) (ε i) R₀ T Γmax D (outerChartSection x)) →
        ∃ G W w p, IsExactOutgoing O F (ε i) (ε i ^ 2 * (I i).source) C R₀ o (r - 2) (a i) (13 / 8)
            (3 / 2) Gout w₀ g₀ G W w p ∧
          (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ Y : InwardTraceParameters,
            Y.1 ∈ slowDisk C (ε i) R₀ (r - 2) o t → |w (t, Y)| ≤ 1 / 4) ∧
          ∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
            (O.jetSystem F (ε i) (10 * N) w p).IsOutControl Q (ε i) C R₀ (r - 2) o j t := by
  obtain ⟨χ, κ, -, hmain⟩ := exists_outerChartActual_exact_bounds h hN hΛ hg j hj
  exact ⟨χ, κ, hmain⟩

end NLW
