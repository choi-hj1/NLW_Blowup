module

public import NLW.Acoustic.OuterFlatCauchyJets
public import NLW.Acoustic.OuterFlatCauchyPotential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact solution from Cauchy data

Section 4.4, Proposition 4.6: Cauchy data at `s₀ = ε² R₀` for the velocity and for the potential on
the graphs give an exact solution of the flat equation near the graphs over the shrinking disks up
to `s = 3 / 2`, with the bounds (4.23). This assumes the profile bounds and that every exact
solution with these data on a short interval satisfies the initial bounds (4.24).
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The evolution variables between `a` and `b` over the disk of radius `r`. -/
@[expose] def slowCylinder (o : ℝ × ℝ) (r a b : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {x | x.1 ∈ Ioo a b ∧ bootRadius o x.2 < r}

/-- The shrinking disks of initial radius `r` over the times from `s₀` to `s`. -/
@[expose] def slowCone (C ε R₀ : ℝ) (o : ℝ × ℝ) (r s : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {x | x.1 ∈ Ioo (ε ^ 2 * R₀) s ∧ x.2 ∈ slowDisk C ε R₀ r o x.1}

/-- An outgoing potential over an open set of slow points: smooth near the graphs, periodic there,
with the velocity and the flat residual of the profile on the graphs. -/
structure IsGraphPotential (O : OuterProfile) (F : OuterFrame) (ε L : ℝ) (V : Set (ℝ × (ℝ × ℝ)))
    (W₀ : Set OuterChartPoint) (Gout : OuterChartPoint → ℝ) : Prop where
  isOpen : IsOpen W₀
  smooth : ContDiffOn ℝ ∞ Gout W₀
  mem : ∀ z, outerChartSlowPoint z ∈ V → O.graphPoint ε z ∈ W₀
  turn : ∀ z, outerChartSlowPoint z ∈ V → ∀ k,
    Gout (O.graphPoint ε z + outerChartTurn k) = Gout (O.graphPoint ε z)
  trace : ∀ z, outerChartSlowPoint z ∈ V →
    OuterProfile.radialVelocity Gout (O.graphPoint ε z) = O.speed F ε z
  residual : ∀ z, outerChartSlowPoint z ∈ V →
    OuterProfile.flatResidual F ε L Gout (O.graphPoint ε z) = ε ^ 2 * O.e z

/-- An exact solution `G` of the flat equation near the graphs over the shrinking disks up to time
`s`, with `|R - R^out| ≤ 1 / 2` there, and smooth near the graphs over the times from `a` to `b`.
The unknowns `w`, `p` are `R - R^out` and `∇_ω (G - G^out)` there. At `s₀ = ε² R₀` the differences
of the velocity and of the potential on the graphs are `w₀` and `g₀`. -/
structure IsExactOutgoing (O : OuterProfile) (F : OuterFrame) (ε L C R₀ : ℝ) (o : ℝ × ℝ)
    (r a b s : ℝ) (Gout : OuterChartPoint → ℝ) (w₀ g₀ : InwardTraceParameters → ℝ)
    (G : OuterChartPoint → ℝ) (W : Set OuterChartPoint) (w : OuterChartPoint → ℝ)
    (p : Fin 2 → OuterChartPoint → ℝ) : Prop where
  exact : OuterChartExact O F ε L (slowCone C ε R₀ o r s) W G
  mem : ∀ z, outerChartSlowPoint z ∈ slowCylinder o r a b → O.graphPoint ε z ∈ W
  smooth_w : ContDiff ℝ ∞ w
  periodic_w : OuterChartPeriodic w
  smooth_p : ∀ v, ContDiff ℝ ∞ (p v)
  periodic_p : ∀ v, OuterChartPeriodic (p v)
  ne_zero : ∀ z, O.speed F ε z + w z ≠ 0
  velocity : ∀ z, outerChartSlowPoint z ∈ slowCylinder o r a b →
    w z = O.graphDifference ε (OuterProfile.radialVelocity G) (OuterProfile.radialVelocity Gout) z
  gradient : ∀ z, outerChartSlowPoint z ∈ slowCylinder o r a b →
    ∀ v, p v z = outerDir (F.Y ε v) (O.graphDifference ε G Gout) z / ε
  solves : (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j)
    (outerChartRegion C ε R₀ r o s)
  start_velocity : ∀ Y : InwardTraceParameters, bootRadius o Y.1 < r → w (ε ^ 2 * R₀, Y) = w₀ Y
  start_potential : ∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
    O.graphDifference ε G Gout (ε ^ 2 * R₀, Y) = g₀ Y

/-- The scaled gradient at `s₀` of the potential difference. -/
@[expose] noncomputable def startGradient (F : OuterFrame) (ε s₀ : ℝ) (g₀ : InwardTraceParameters → ℝ)
    (v : Fin 2) (Y : InwardTraceParameters) : ℝ :=
  outerDir (F.Y ε v) (fun z : OuterChartPoint ↦ g₀ z.2) (s₀, Y) / ε

theorem isOpen_slowCylinder (o : ℝ × ℝ) (r a b : ℝ) : IsOpen (slowCylinder o r a b) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt ((continuous_bootRadius o).comp continuous_snd) continuous_const)

variable {O : OuterProfile} {F : OuterFrame} {ε L C R₀ r a b s : ℝ} {o : ℝ × ℝ}

theorem isOpen_slowCone (hε : 0 < ε) (hR : 0 < R₀) : IsOpen (slowCone C ε R₀ o r s) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t, y⟩ ⟨h₁, h₂⟩
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  have k₁ : ContinuousAt (outgoingReach C ε R₀) t :=
    (hasDerivAt_outgoingReach hε hR (hs₀.trans h₁.1)).continuousAt
  have k₃ : ContinuousAt (fun x : ℝ × (ℝ × ℝ) ↦ outgoingReach C ε R₀ x.1) (t, y) :=
    k₁.comp (f := fun x : ℝ × (ℝ × ℝ) ↦ x.1) (x := ((t, y) : ℝ × (ℝ × ℝ))) continuousAt_fst
  have k₄ : Continuous fun x : ℝ × (ℝ × ℝ) ↦ bootRadius o x.2 :=
    (continuous_bootRadius o).comp continuous_snd
  have k₂ : ContinuousAt (fun x : ℝ × (ℝ × ℝ) ↦ r - outgoingReach C ε R₀ x.1 - bootRadius o x.2)
      (t, y) := (k₃.const_sub r).sub k₄.continuousAt
  have h₃ : 0 < r - outgoingReach C ε R₀ t - bootRadius o y := by
    have : bootRadius o y < r - outgoingReach C ε R₀ t := h₂
    linarith only [this]
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
    (show ((t, y) : ℝ × (ℝ × ℝ)) ∈ Prod.fst ⁻¹' Ioo (ε ^ 2 * R₀) s from h₁),
    k₂.eventually_const_lt h₃] with x hx hx'
  refine ⟨hx, ?_⟩
  change bootRadius o x.2 < r - outgoingReach C ε R₀ x.1
  linarith only [hx']

/-- Section 4.4: a solution of the difference system over the shrinking disks, whose data at `s₀`
come from a velocity and a potential, is given by an exact solution. The second unknown is changed
only outside the disks. -/
theorem exists_exactOutgoing (hO : O.Smooth) (hO' : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0)
    (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀) (ha : a < ε ^ 2 * R₀) (hb : s ≤ b)
    (hs : ε ^ 2 * R₀ < s) (hd : ∀ z, outerChartSlowPoint z ∈ slowCylinder o r a b → 0 < O.d ε z)
    {W₀ : Set OuterChartPoint} {Gout : OuterChartPoint → ℝ}
    (hG : IsGraphPotential O F ε L (slowCylinder o r a b) W₀ Gout)
    {w₀ g₀ : InwardTraceParameters → ℝ} (hg₀ : ContDiff ℝ ∞ g₀)
    (hg₀p : OuterChartPeriodic fun z ↦ g₀ z.2) {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} (hw : ContDiff ℝ ∞ w) (hwp : OuterChartPeriodic w)
    (hp : ∀ v, ContDiff ℝ ∞ (p v))
    (hUw : ∀ z, O.speed F ε z + w z ≠ 0)
    (h₀ : ∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
      w (ε ^ 2 * R₀, Y) = w₀ Y ∧ ∀ v, p v (ε ^ 2 * R₀, Y) = startGradient F ε (ε ^ 2 * R₀) g₀ v Y)
    (hsmall : ∀ z ∈ outerChartRegion C ε R₀ r o s, |w z| ≤ 1 / 2)
    (hsol : (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j)
      (outerChartRegion C ε R₀ r o s)) :
    ∃ G W p', IsExactOutgoing O F ε L C R₀ o r a b s Gout w₀ g₀ G W w p' ∧
      ∀ z ∈ outerChartRegion C ε R₀ r o s, ∀ v, p v z = p' v z := by
  set s₀ := ε ^ 2 * R₀ with hs₀
  have hreach {t : ℝ} (ht : s₀ ≤ t) : 0 ≤ outgoingReach C ε R₀ t := by
    have := outgoingReach_mono (C := C) hC hε hR le_rfl ht
    rwa [outgoingReach_initial] at this
  have hrad {t : ℝ} (ht : s₀ ≤ t) {y : ℝ × ℝ} (hy : y ∈ slowDisk C ε R₀ r o t) : bootRadius o y < r := by
    have h₁ : bootRadius o y < r - outgoingReach C ε R₀ t := hy
    linarith only [h₁, hreach ht]
  have hsub : slowCone C ε R₀ o r s ⊆ slowCylinder o r a b := fun x hx ↦
    ⟨⟨ha.trans hx.1.1, hx.1.2.trans_le hb⟩, hrad hx.1.1.le hx.2⟩
  let g := graphPotential O ε s₀ g₀ w
  have hgs : ContDiff ℝ ∞ g := contDiff_graphPotential hO hg₀ hw
  have hgrad (z : OuterChartPoint) (hz : z.1 ∈ Ico s₀ s) (hzd : z.2.1 ∈ slowDisk C ε R₀ r o z.1)
      (v : Fin 2) : p v z = outerDir (F.Y ε v) g z / ε := by
    refine gradient_graphPotential hε.ne' hO hg₀ hw hp hz.1 (Y := z.2) v
      ((h₀ z.2 (hrad hz.1 hzd)).2 v) fun τ hτ ↦ ?_
    have hτ' : ((τ, z.2) : OuterChartPoint) ∈ outerChartRegion C ε R₀ r o s :=
      ⟨⟨hτ.1, hτ.2.trans hz.2⟩, slowDisk_antitone hC hε hR le_rfl hτ.1.le hτ.2.le hzd⟩
    exact ⟨fun q hq ↦ hsol.velocity q (by rw [mem_singleton_iff.mp hq]; exact hτ'),
      fun q hq ↦ hsol.gradient q (by rw [mem_singleton_iff.mp hq]; exact hτ')⟩
  have hord (y : ℝ × ℝ) : OrdConnected {t | (t, y) ∈ slowCylinder o r a b} := by
    refine ⟨fun t ht t' ht' τ hτ ↦ ⟨⟨ht.1.1.trans_le hτ.1, hτ.2.trans_lt ht'.1.2⟩, ht.2⟩⟩
  obtain ⟨G, W, hE, hag⟩ := exists_outerChartExact (F := F) (ε := ε) (L := L) (w := w) (g := g)
    (p := p) hε.ne' hO hO'.Q hU (isOpen_slowCylinder o r a b)
    (isOpen_slowCone (C := C) (o := o) (r := r) (s := s) hε hR) hsub
    hord hd hG.isOpen hG.smooth hG.mem hG.turn hG.trace (fun z hz ↦ hG.residual z (hsub hz)) hUw
    hgs (graphPotential_periodic hO'.d hg₀p hwp)
    (fun z _ ↦ outerChartTime_graphPotential hO hg₀ hw z)
    (fun z hz ↦ hgrad z (Ioo_subset_Ico_self hz.1) hz.2) (fun z hz ↦ hsmall z hz) hsol
  have hcyl : IsOpen (outerChartSlowPoint ⁻¹' slowCylinder o r a b) :=
    (isOpen_slowCylinder o r a b).preimage contDiff_outerChartSlowPoint.continuous
  have hreg {z : OuterChartPoint} (hz : z ∈ outerChartRegion C ε R₀ r o s) (v : Fin 2) :
      p v z = outerDir (F.Y ε v) g z / ε := hgrad z (Ioo_subset_Ico_self hz.1) hz.2 v
  have hgp : OuterChartPeriodic g := graphPotential_periodic hO'.d hg₀p hwp
  refine ⟨G, W, fun v z ↦ outerDir (F.Y ε v) g z / ε, ⟨hE, fun z hz ↦ (hag z hz).1, hw, hwp,
    fun v ↦ (contDiff_outerDir hgs _).div_const ε,
    fun v ↦ (hgp.directional (0, F.Y ε v)).map₂ (outerChartPeriodic_const (0 : ℝ)) fun u _ ↦ u / ε,
    hUw, fun z hz ↦ (hag z hz).2.1, fun z hz v ↦ ?_, ?_, fun Y hY ↦ (h₀ Y hY).1, fun Y hY ↦ ?_⟩,
    fun z hz v ↦ hreg hz v⟩
  · have e : O.graphDifference ε G Gout =ᶠ[𝓝 z] g := by
      filter_upwards [hcyl.mem_nhds hz] with q hq using (hag q hq).2.2
    unfold outerDir inwardTraceDirectional
    rw [e.fderiv_eq]
  · have key (z : OuterChartPoint) (hz : z ∈ outerChartRegion C ε R₀ r o s) :
        (O.system F ε w fun v z ↦ outerDir (F.Y ε v) g z / ε).Solves ε
          (fun j v ↦ outerCoeff (F.Y ε v) j) {z} := by
      refine OuterProfile.solves_singleton_congr (w := w) (p := p) (Eventually.of_forall fun _ ↦ rfl)
        (fun v ↦ ?_) ⟨fun q hq ↦ hsol.velocity q (by rw [mem_singleton_iff.mp hq]; exact hz),
          fun q hq ↦ hsol.gradient q (by rw [mem_singleton_iff.mp hq]; exact hz)⟩
      filter_upwards [(isOpen_chartRegion hε hR).mem_nhds hz] with q hq using (hreg hq v).symm
    exact ⟨fun z hz ↦ (key z hz).velocity z rfl, fun z hz ↦ (key z hz).gradient z rfl⟩
  · rw [(hag (s₀, Y) ⟨⟨ha, hs.trans_le hb⟩, hY⟩).2.2]
    exact graphPotential_start Y

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

/-- Section 4.4, Proposition 4.6, with the exact solution constructed. The data at `s₀ = ε² R₀` are
the differences `w₀` of the velocities and `g₀` of the potentials on the graphs, smooth and
periodic, with `w₀` of the size of (4.24) on the initial disk. The hypothesis `hinit` says that
every exact solution with these data on a short interval satisfies the initial bounds (4.24),
including the derivatives in `s` at `s₀`. Then there is an exact solution over the shrinking disks
up to `s = 3 / 2`, and the differences to the outgoing velocity and scaled gradients satisfy (4.23)
there. No existence or continuation property is assumed. The order of the constants is `Q`, `R₀`,
`c₁`, `ε`. -/
theorem exists_exact_of_cauchy {J : ℕ} (hJ : 0 < J) (j : ℕ) (hj : 22 ≤ j)
    (h : OuterProfileBounds (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O)
    (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) {κ C : ℝ} (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C)
    (hκ : ∀ i v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ c₁ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ →
      ∀ {r a b L : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ r → a < ε i ^ 2 * R₀ → 3 / 2 < b →
      (∀ z, outerChartSlowPoint z ∈ slowCylinder o r a b → z ∈ Ω i) →
      ∀ {W₀ : Set OuterChartPoint} {Gout : OuterChartPoint → ℝ},
      IsGraphPotential (O i) (F i) (ε i) L (slowCylinder o r a b) W₀ Gout →
      ∀ {w₀ g₀ : InwardTraceParameters → ℝ},
      ContDiff ℝ ∞ w₀ → (OuterChartPeriodic fun z ↦ w₀ z.2) → ContDiff ℝ ∞ g₀ →
      (OuterChartPeriodic fun z ↦ g₀ z.2) →
      (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
        |w₀ Y| ≤ c₀ * (ε i ^ 2 * ChartSystem.layerLog R₀)) →
      (∀ {s : ℝ} {G : OuterChartPoint → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
        {p : Fin 2 → OuterChartPoint → ℝ}, ε i ^ 2 * R₀ < s → s ≤ 3 / 2 →
        IsExactOutgoing (O i) (F i) (ε i) L C R₀ o (r - 1) a b s Gout w₀ g₀ G W w p →
        ((O i).jetSystem (F i) (ε i) J w p).IsInitialPointwise (ε i) C R₀ (r - 1) o j c₀ c₁) →
      ∃ G W w p,
        IsExactOutgoing (O i) (F i) (ε i) L C R₀ o (r - 2) a b (3 / 2) Gout w₀ g₀ G W w p ∧
        (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ Y : InwardTraceParameters,
          Y.1 ∈ slowDisk C (ε i) R₀ (r - 2) o t → |w (t, Y)| ≤ 1 / 4) ∧
        ∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
          ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ (r - 2) o j t := by
  have hper (i : P) : (O i).Periodic := ⟨hm.Q i, hm.r i, hm.e i⟩
  obtain ⟨Q, hQ, Rmin, hRmin, hmain⟩ := h.exists_solution_of_cauchy hJ j hj hm hF hC hCκ hκ hc₀
  obtain ⟨D, hD, hd₁⟩ := h.bounded_d₁.bound
  refine ⟨Q, hQ, Rmin, hRmin, fun R₀ hR c₁ hc₁ ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hcauchy⟩ := hmain R₀ hR c₁ hc₁
  refine ⟨min ε₁ (1 / (D + 1)), by positivity, ?_⟩
  intro i hi r a b L o hr ha hb hΩ W₀ Gout hG w₀ g₀ hw₀ hw₀p hg₀ hg₀p hsize hinit
  have hi₁ := hi.trans (min_le_left _ _)
  have hiD := hi.trans (min_le_right _ _)
  have hε := (h.small i).1
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (hRmin.trans hR)
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hO := h.smooth i
  have hd (z : OuterChartPoint) (hz : outerChartSlowPoint z ∈ slowCylinder o r a b) :
      0 < (O i).d (ε i) z := by
    have k₁ := (abs_le.mp (hd₁ i z (hΩ z hz))).1
    have k₂ := (le_div_iff₀ (by positivity : 0 < D + 1)).mp hiD
    have k₃ := mul_le_mul_of_nonneg_left k₁ hε.le
    change 0 < 1 + ε i * (O i).d₁ (ε i) z
    linarith only [k₂, k₃, hε]
  -- Restriction to smaller disks.
  have hcyl {r' : ℝ} (hr' : r' ≤ r) : slowCylinder o r' a b ⊆ slowCylinder o r a b :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_le hr'⟩
  have hGr {r' : ℝ} (hr' : r' ≤ r) :
      IsGraphPotential (O i) (F i) (ε i) L (slowCylinder o r' a b) W₀ Gout :=
    ⟨hG.isOpen, hG.smooth, fun z hz ↦ hG.mem z (hcyl hr' hz), fun z hz ↦ hG.turn z (hcyl hr' hz),
      fun z hz ↦ hG.trace z (hcyl hr' hz), fun z hz ↦ hG.residual z (hcyl hr' hz)⟩
  -- The scaled gradient at the initial time.
  have hg₀' : ContDiff ℝ ∞ fun z : OuterChartPoint ↦ g₀ z.2 := hg₀.comp contDiff_snd
  have hp₀ (v : Fin 2) : ContDiff ℝ ∞ (startGradient (F i) (ε i) (ε i ^ 2 * R₀) g₀ v) :=
    ((contDiff_outerDir hg₀' _).comp (contDiff_const.prodMk contDiff_id)).div_const _
  have hp₀p (v : Fin 2) : OuterChartPeriodic fun z ↦
      startGradient (F i) (ε i) (ε i ^ 2 * R₀) g₀ v z.2 := by
    have k := hg₀p.directional (0, (F i).Y (ε i) v)
    exact ⟨fun _ y b α ↦ congrArg (· / ε i) (k.first _ y b α),
      fun _ y α b ↦ congrArg (· / ε i) (k.second _ y α b)⟩
  obtain ⟨w, p, hsol, hdata, hsz, hctrl⟩ := hcauchy i hi₁ (r := r) (o := o) hr
    (fun t ht x hx ↦ hΩ _ ⟨⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩, by
      have k₁ : bootRadius o x.2 < ChartSystem.chartRadius C (ε i) R₀ r t := by
        rw [bootSlabDisk_eq] at hx
        exact mem_chartDisk.mp hx
      have k₂ := outgoingReach_mono (C := C) hC₀ hε hR₀ le_rfl ht.1
      rw [outgoingReach_initial] at k₂
      change bootRadius o x.2 < r
      unfold ChartSystem.chartRadius at k₁
      linarith only [k₁, k₂]⟩) hw₀ hw₀p hp₀ hp₀p hsize
    (fun {s w p} h₁ h₂ k₁ k₂ k₃ _ k₅ k₆ k₇ k₈ ↦ by
      obtain ⟨G, W, p', hGW, hpp'⟩ := exists_exactOutgoing (L := L) (b := b) hO (hper i) (h.ne_zero i) hC₀ hε
        hR₀ ha (h₂.trans hb.le) h₁ (fun z hz ↦ hd z (hcyl (sub_le_self r zero_le_one) hz))
        (hGr (sub_le_self r zero_le_one)) hg₀ hg₀p k₁ k₂ k₃ k₅ k₆ k₇ k₈
      exact IsInitialPointwise_congr hC₀ hε hR₀ h₁ hGW.smooth_p k₃
        (fun z hz v ↦ (hpp' z hz v).symm) (hinit h₁ h₂ hGW))
  obtain ⟨G, W, p', hGW, hpp'⟩ := exists_exactOutgoing (L := L) (b := b) hO (hper i) (h.ne_zero i) hC₀ hε
    hR₀ ha hb.le hsol.start (fun z hz ↦ hd z (hcyl (sub_le_self r zero_le_two) hz))
    (hGr (sub_le_self r zero_le_two)) hg₀ hg₀p hsol.smooth_w hsol.periodic_w hsol.smooth_p
    hsol.ne_zero hdata (fun z hz ↦
      (hsz z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2).trans (by norm_num)) hsol.solves
  exact ⟨G, W, w, p', hGW, hsz, fun t ht ↦ IsOutControl_congr hC₀ hε hR₀ hsol.start hsol.smooth_p
    hGW.smooth_p hpp' ht (hctrl t ht)⟩

end OuterProfileBounds

end NLW
