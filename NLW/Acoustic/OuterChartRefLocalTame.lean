module

public import NLW.Acoustic.OuterChartRefModel
import all NLW.Acoustic.OuterChartRefModel
import all NLW.Acoustic.OuterChartRefLocal
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar estimates over a chart in a cap

Section 6.3, (6.9), on the angular charts: with the letters `ε ^ (1 / 2)` for the angles and the
rotations divided by `J` and `ε ^ (9 / 4)` for `∂ₛ`, the words of positive order of the time
coefficient are `O(ε ^ (9 / 4))`, those of the speed, the slopes and the derivatives of the
multiplier are `O(ε ^ (1 / 2))`, and the words of the reaction coefficient are bounded. The metric
error is controlled by the slow coordinates divided by the radius `ε J`. The height need only be
that of the profile near the graphs at times converging to the given one, so that the last graph `s
= 3 / 2` of the comparison is included.
-/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

/-- A function which agrees with a member of the class near points at times converging to `t`. -/
theorem OuterChartRefTame.congr_frequently {J lam tau η C : ℝ} {M : ℕ} {f f' : ℝ × E → ℝ} {t : ℝ} {x : E}
    (h : OuterChartRefTame J lam tau η M C f (t, x)) (hf' : ∀ᶠ z in 𝓝 (t, x), ContDiffAt ℝ ∞ f' z)
    (he : ∃ᶠ τ in 𝓝 t, f' =ᶠ[𝓝 (τ, x)] f) : OuterChartRefTame J lam tau η M C f' (t, x) := by
  have hw (w : List AcousticMixedLetter) := outerChartRef_word_eq_of_frequently (J := J) hf' h.smooth he w
  refine ⟨hf', ?_, fun w hw₀ hw' ↦ ?_⟩
  · have h₁ : f' (t, x) = f (t, x) := hw []
    rw [h₁]
    exact h.value
  · rw [hw w]
    exact h.word w hw₀ hw'

/-- The words of the height at a time which is a limit of times where the height is that of the
profile. -/
theorem outerChartRef_words_of_frequently {ε J : ℝ} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile}
    {h : Phys → ℝ} {t : ℝ} {y : UnitSphere} (H : ∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ y)
    (hh : ContDiff ℝ ∞ h) (hhp : AcousticPhysicalPeriodic h) (hO : O.Smooth) (hOp : OuterChartPeriodic O.Q)
    (θ : Angles) (v : List AcousticMixedLetter) : dampingAmbientWord J h v (t, (θ, (y : Space))) =
      dampingAmbientWord J (fun z ↦ O.height ε (outerChartRefMap ε (ε * J) e F z)) v (t, (θ, (y : Space))) := by
  have hH : ContDiff ℝ ∞ fun z ↦ O.height ε (outerChartRefMap ε (ε * J) e F z) :=
    (outerChartRef_contDiff_height hO).comp (outerChartRefMap _ _ e F).contDiff
  have c {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u) :
      ContinuousAt (fun τ : ℝ ↦ dampingAmbientWord J u v (τ, (θ, (y : Space)))) t :=
    ((contDiff_outerExactWord hu v).continuous.comp (Continuous.prodMk_left (θ, (y : Space)))).continuousAt
  by_contra hne
  have h₁ := ((c hh).sub (c hH)).eventually_ne (sub_ne_zero.mpr hne)
  exact H (h₁.mono fun τ hτ h' ↦ hτ (sub_eq_zero.mpr
    ((h'.words hh hhp hO hOp v.length).self_of_nhds v le_rfl θ)))

/-- The scalars of a smooth background are smooth where the speed and the velocity do not vanish. -/
theorem contDiffAt_outerChartRef_scalars {B : ℝ × E → FiniteAcousticBackground} (ε L : ℝ) {z : ℝ × E}
    (hB : ContDiffAt ℝ ∞ B z) (hd : (B z).1.1.1.1 ≠ 0) (hR : (B z).2.1.1.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ outerChartRefTimeOf ε (B z)) z ∧
      (∀ j, ContDiffAt ℝ ∞ (fun z ↦ outerChartRefSlopeOf (B z) j) z) ∧
      ContDiffAt ℝ ∞ (fun z ↦ outerChartRefReactionOf ε (B z)) z ∧
      ContDiffAt ℝ ∞ (fun z ↦ outerChartRefResidualOf L (B z)) z := by
  have cκ : ContDiffAt ℝ ∞ (fun z ↦ (B z).1.1.1.2) z := hB.fst.fst.fst.snd
  have cd : ContDiffAt ℝ ∞ (fun z ↦ (B z).1.1.1.1) z := hB.fst.fst.fst.fst
  have cR : ContDiffAt ℝ ∞ (fun z ↦ (B z).2.1.1.1) z := hB.snd.fst.fst.fst
  have cs (k : Fin 4) : ContDiffAt ℝ ∞ (fun z ↦ (B z).1.1.2.1 k) z := contDiffAt_pi.mp hB.fst.fst.snd.fst k
  have cX (i : Fin 2) (j : Fin 3) : ContDiffAt ℝ ∞ (fun z ↦ (B z).1.1.2.2 i j) z :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hB.fst.fst.snd.snd i) j
  have cY (k : Fin 4) : ContDiffAt ℝ ∞ (fun z ↦ (B z).1.2.1.1 k) z := contDiffAt_pi.mp hB.fst.snd.fst.fst k
  have cb : ContDiffAt ℝ ∞ (fun z ↦ (B z).1.2.1.2) z := hB.fst.snd.fst.snd
  have cΓ (i j : Fin 4) : ContDiffAt ℝ ∞ (fun z ↦ (B z).1.2.2.1 i j 0) z :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hB.fst.snd.snd.fst i) j) 0
  have cH (k : Fin 10) : ContDiffAt ℝ ∞ (fun z ↦ (B z).2.1.2 k) z := contDiffAt_pi.mp hB.snd.fst.snd k
  have cRi : ContDiffAt ℝ ∞ (fun z ↦ 1 / (B z).2.1.1.1) z := contDiffAt_const.div cR hR
  have csum (i : Fin 2) : ContDiffAt ℝ ∞ (fun z ↦ ∑ k : Fin 3, (B z).1.1.2.2 i k * (B z).1.1.2.1 k.succ) z :=
    ContDiffAt.sum fun k _ ↦ (cX i k).mul (cs k.succ)
  have ct : ContDiffAt ℝ ∞ (fun z ↦ outerChartRefTimeOf ε (B z)) z :=
    ((cRi.sub cκ).add (contDiffAt_const.mul (cs 0))).sub
      ((((contDiffAt_const.mul (csum 0)).pow 2).add ((contDiffAt_const.mul (csum 1)).pow 2)).div_const 4)
  have cg (j : Fin 3) : ContDiffAt ℝ ∞ (fun z ↦ outerChartRefSlopeOf (B z) j) z := by
    have h : ContDiffAt ℝ ∞ (fun z ↦ ∑ i : Fin 2, (B z).1.1.2.2 i j *
        ∑ k : Fin 3, (B z).1.1.2.2 i k * (B z).1.1.2.1 k.succ) z :=
      ContDiffAt.sum fun i _ ↦ (cX i j).mul (csum i)
    exact h
  have cT (i : Fin 4) : ContDiffAt ℝ ∞ (fun z ↦ outerChartRefTransport ε (B z).1.1.1.1
      (outerChartRefSlopeOf (B z)) i) z :=
    Fin.cases (cd.mul contDiffAt_const) (fun j ↦ ((cd.mul (cg j)).neg).div_const _) i
  have ctr : ContDiffAt ℝ ∞ (fun z ↦ outerChartRefTrace (B z).1.1.1.2 (B z).2.1.1.1 (B z).1.2.2.1 0) z :=
    (((contDiffAt_const.mul (cκ.sub cRi)).mul (cΓ 0 0)).add ((cΓ 0 1).add (cΓ 1 0))).add
      (((cΓ 2 2).add (cΓ 3 3)).div_const 2)
  have cde : ContDiffAt ℝ ∞ (fun z ↦ 2 * ε / (B z).1.1.1.1) z := contDiffAt_const.div cd hd
  refine ⟨ct, cg, ?_, ?_⟩
  · exact (((cde.mul (ct.mul cb)).add (cde.mul (ContDiffAt.sum fun i _ ↦ (cT i).mul (cY i)))).add
      (cd.mul ((cH 0).div (cR.pow 2) (pow_ne_zero 2 hR)))).sub (((cd.pow 2).div_const 2).mul ctr)
  · exact (((cH 1).add ((cκ.sub cRi).mul (cH 0))).add (((cH 7).add (cH 9)).div_const 2)).add contDiffAt_const

/-- Section 6.3, (6.9), for the scalars over a chart in a cap. The constant depends on the
retraction, the order `M` and the constant `C` of the chart bounds only. -/
theorem exists_outerChartRef_local_tame {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (M : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ C₁ ≥ (0 : ℝ), ∀ {ε J κ : ℝ} {Ω : Angles} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile}
      {g w : OuterChartPoint → ℝ} {h : Phys → ℝ} (p : Fin 2 → OuterChartPoint → ℝ) {t : ℝ} {θ : Angles}
      {y : UnitSphere}, OuterChartRefSetting ε J Ω e F → O.Smooth → OuterChartPeriodic O.Q →
      ContDiff ℝ ∞ g → (∀ ζ, O.speed F ε ζ ≠ 0) → (∀ ζ, O.speed F ε ζ + w ζ ≠ 0) →
      ContDiff ℝ ∞ h → AcousticPhysicalPeriodic h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) →
      J⁻¹ ≤ κ → κ ≤ ε ^ 2 → (∀ v, |⟪e v, (ρ (y : Space) : Space)⟫_ℝ| ≤ κ) →
      (∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ (ρ (y : Space))) →
      let Ψ := outerChartRefMap ε (ε * J) e F
      let ζ₀ := Ψ (t, (θ, (ρ (y : Space) : Space)))
      let B := outerExactCapBackground .outgoing ε J Ω h (fun z ↦ g (Ψ z)) pole ρ
      let q : ℝ × E := (t, (θ, (y : Space)))
      let lam := ε ^ (1 / 2 : ℝ)
      let tau := ε ^ (9 / 4 : ℝ)
      (∀ᶠ ζ in 𝓝 ζ₀, OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ) →
      OuterChartRefChartBounds ε C M O F w p ζ₀ →
      (∃ (d₁ : ℝ × E → ℝ) (g₁ : Fin 3 → ℝ × E → ℝ), OuterChartRefScalars J lam tau lam M ε C₁
        (fun z ↦ outerChartRefTimeOf ε (B z)) (fun z ↦ (B z).1.1.1.1) (fun z ↦ outerChartRefSlopeOf (B z))
          (fun z ↦ (B z).1.2.1.1) d₁ g₁ q) ∧
      OuterChartRefTame J lam tau tau M C₁ (fun z ↦ outerChartRefTimeOf ε (B z)) q ∧
      OuterChartRefTame J lam tau 1 M C₁ (fun z ↦ outerChartRefReactionOf ε (B z)) q ∧
      (∀ᶠ z in 𝓝 q, OuterChartRefGeometry (B z)) ∧ (B q).1.1.1.1 = O.d ε ζ₀ ∧
      (B q).2.1.1.1 = O.speed F ε ζ₀ + w ζ₀ ∧
      |outerChartRefTimeOf ε (B q) - (O.system F ε w p).A ζ₀| ≤ C₁ * κ ^ 2 := by
  obtain ⟨K, hK, hread⟩ := exists_outerChartRef_read hρ M C
  have hK₀ := zero_le_one.trans hK
  let k : ℝ := 2 ^ M
  have hk : 1 ≤ k := one_le_pow₀ one_le_two
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  -- The sum of the slow coordinates times a bounded function, and the constants.
  let a := K * C
  have ha : 0 ≤ a := mul_nonneg hK₀ hC
  let s := 2 * (k * (K * a))
  have hs : 0 ≤ s := by positivity
  let cA := a + k * (s * s)
  let cR := a + k * ((1 + a) * (2 * a + (2 * (k * (K * s)) + 2 * s)))
  let cs := 2 * (k * (K * a))
  have hcA : 0 ≤ cA := by positivity
  have hcR : 0 ≤ cR := by positivity
  refine ⟨cA + cR + cs + a, by positivity, ?_⟩
  set C₁ := cA + cR + cs + a with hC₁
  intro ε J κ Ω e F O g w h p t θ y S hO hOp hg hU hUw hh hhp hrate hJκ hκε hX hgraph Ψ ζ₀ B q lam tau hR
    HB
  have hε := S.eps_pos
  have hε₁ := S.eps_le
  have hl : 0 < lam := Real.rpow_pos_of_pos hε _
  have ht : 0 < tau := Real.rpow_pos_of_pos hε _
  have hl₁ : lam ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have ht₁ : tau ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have htl : tau ≤ lam := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hnat (n : ℕ) (r : ℝ) (hr : r ≤ n) : ε ^ n ≤ ε ^ r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hr
  have hκ₀ : 0 ≤ κ := (inv_pos.mpr (zero_lt_one.trans_le S.one_le)).le.trans hJκ
  have hκl : κ ≤ lam := hκε.trans (hnat 2 _ (by norm_num))
  have hκ₁ : κ ≤ 1 := hκl.trans hl₁
  have hκt : κ ^ 2 ≤ tau := by
    calc κ ^ 2 ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ hκ₀ hκε 2
      _ = ε ^ 4 := by ring
      _ ≤ tau := hnat 4 _ (by norm_num)
  have he (v : Fin 2) : ‖e v‖ ≤ 1 := by
    have h₁ := S.frame v v
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h₁
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h₁.le
  obtain ⟨r₁, r₂, r₃⟩ := hread (e := e) (F := F) (t := t) (θ := θ) (y := y) hε.ne' S.one_le hl hl₁ ht ht₁ he
    HB.fast hJκ hX
  -- The identities near points at times converging to `t`, and the smoothness of all scalars.
  let x : E := (θ, (y : Space))
  have hBs : ContDiff ℝ ∞ B := contDiff_outerExactCapBackground hε.ne' hh (hg.comp Ψ.contDiff) hrate hρ hcap
  have hXs : ContDiff ℝ ∞ (outerSlowRetract ρ) := contDiff_outerSlowRetract hρ
  have hnear : ∀ᶠ τ in 𝓝 t, ∀ᶠ ζ in 𝓝 (Ψ (outerSlowRetract ρ (τ, x))),
      OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ :=
    ((Ψ.continuous.comp hXs.continuous).comp (Continuous.prodMk_left x)).continuousAt.eventually
      hR.eventually_nhds
  have hloc := (hgraph.and_eventually hnear).mono fun τ hτ ↦ outerChartRef_local S hρ hcap hO hOp hg hU hUw hh
    hhp hrate p (θ := θ) (y := y) hτ.1 hτ.2
  have hds : ContDiff ℝ ∞ (O.d ε) := OuterProfile.Smooth.d hO
  have hlim {f f' : ℝ × E → ℝ} (hf : ContinuousAt f q) (hf' : ContinuousAt f' q)
      (hff : ∃ᶠ τ in 𝓝 t, f (τ, x) = f' (τ, x)) : f q = f' q := by
    have c {u : ℝ × E → ℝ} (hu : ContinuousAt u q) : ContinuousAt (fun τ : ℝ ↦ u (τ, x)) t :=
      ContinuousAt.comp (g := u) (f := fun τ : ℝ ↦ ((τ, x) : ℝ × E)) hu (by fun_prop)
    by_contra hne
    exact hff (((c hf).sub (c hf')).eventually_ne (sub_ne_zero.mpr hne) |>.mono fun τ hτ h' ↦
      hτ (sub_eq_zero.mpr h'))
  have hrv : ContDiff ℝ ∞ fun ζ ↦ OuterProfile.radialVelocity g (O.graphPoint ε ζ) :=
    (contDiff_const.mul ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).comp
      (OuterProfile.contDiff_graphPoint hO.Q)
  have qd : (B q).1.1.1.1 = O.d ε ζ₀ := hlim (f := fun z ↦ (B z).1.1.1.1)
    (f' := fun z ↦ O.d ε (Ψ (outerSlowRetract ρ z))) hBs.fst.fst.fst.fst.continuous.continuousAt
      ((hds.continuous.comp Ψ.continuous).comp hXs.continuous).continuousAt
        (hloc.mono fun τ hτ ↦ hτ.self_of_nhds.2.1)
  have qR : (B q).2.1.1.1 = O.speed F ε ζ₀ + w ζ₀ := by
    refine (hlim (f := fun z ↦ (B z).2.1.1.1) (f' := fun z ↦ OuterProfile.radialVelocity g
      (O.graphPoint ε (Ψ (outerSlowRetract ρ z)))) hBs.snd.fst.fst.fst.continuous.continuousAt
        ((hrv.continuous.comp Ψ.continuous).comp hXs.continuous).continuousAt ?_).trans hR.self_of_nhds
    exact (hloc.and_eventually hnear).mono fun τ hτ ↦
      hτ.1.self_of_nhds.2.2.1.trans hτ.2.self_of_nhds.symm
  have hRn : ∀ᶠ z in 𝓝 q, (B z).2.1.1.1 ≠ 0 :=
    hBs.snd.fst.fst.fst.continuous.continuousAt.eventually_ne (qR ▸ hUw ζ₀)
  have hsm := hRn.mono fun z hz ↦
    contDiffAt_outerChartRef_scalars ε 0 hBs.contDiffAt (neg_ne_zero.mpr (hrate _)) hz
  have hgeo : ∀ᶠ z in 𝓝 q, OuterChartRefGeometry (B z) := hRn.mono fun z hz ↦
    (outerChartRef_capBackground (Ω := Ω) hε.ne' hh (hg.comp Ψ.contDiff) hrate pole (ρ z.2.2) (hcap z.2.2) z.1
      z.2.1 (by
        have h₁ := outerChartRef_capBackground_velocity (ε := ε) (J := J) (Ω := Ω) (h := h)
          (G := fun z ↦ g (Ψ z)) pole (ρ z.2.2 : Space) (z.1, z.2.1, (ρ z.2.2 : Space))
        exact h₁ ▸ hz)).1
  have hone : (0 : ℝ) ≤ 1 := zero_le_one
  let X := outerSlowRetract ρ
  have hΨ (z : ℝ × E) : Ψ (X z) = outerChartRefMap ε (ε * J) e F (outerSlowRetract ρ z) := rfl
  -- The functions of the chart.
  have bA := r₁ ht.le HB.time
  have bd := r₁ hl.le HB.speed
  have bS (v : Fin 2) := r₁ hl.le (HB.slope v)
  have bS₂ (u v : Fin 2) := r₁ hone (HB.slope₂ u v)
  have bT := r₁ hl.le HB.speed_time
  have bY (v : Fin 2) := r₁ hl.le (HB.speed_slope v)
  have bR := r₁ hone HB.react
  -- Combinations with the coefficients of the rotations.
  have comb {f : Fin 2 → ℝ × E → ℝ} (hf : ∀ v, OuterChartRefTame J lam tau lam M a (f v) q) (j : Fin 3) :
      OuterChartRefTame J lam tau lam M cs (fun z ↦ ∑ v, outerChartRefCoef e j v (X z).2.2 * f v z) q := by
    have h₁ := OuterChartRefTame.sum Finset.univ hl.le hl ht fun (v : Fin 2) _ ↦
      (r₂ hκl j v).mul (hf v) hl ht hl.le hl₁
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    exact h₁.mono hl.le (le_of_eq (by push_cast; rfl))
  -- Combinations with the slow coordinates.
  have slow {f : Fin 2 → ℝ × E → ℝ} {c : ℝ} (hf : ∀ v, OuterChartRefTame J lam tau 1 M c (f v) q) :
      OuterChartRefTame J lam tau 1 M (2 * (k * (K * c)) * κ) (fun z ↦ ∑ v, ⟪e v, (X z).2.2⟫_ℝ * f v z) q := by
    have h₁ := OuterChartRefTame.sum Finset.univ hone hl ht fun (v : Fin 2) _ ↦
      (r₃ v).mul (hf v) hl ht hone le_rfl
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    refine h₁.mono hone (le_of_eq ?_)
    push_cast
    simp only [k]
    ring
  have hE := slow fun v ↦ (bS v).weaken hl₁
  change OuterChartRefTame J lam tau 1 M (s * κ) _ q at hE
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  -- The time coefficient.
  have hEA : OuterChartRefTame J lam tau tau M (k * (s * s)) (fun z ↦ ε ^ 2 / 4 *
      (∑ v, ⟪e v, (X z).2.2⟫_ℝ * outerDir (F.Y ε v) O.Q (Ψ (X z))) ^ 2) q := by
    refine OuterChartRefTame.of_small (δ := κ ^ 2) ?_ (by positivity) hκt ht₁
    refine (((hE.mul hE hl ht hone le_rfl).const_mul (ε ^ 2 / 4)).mono hone ?_).congr
      (Eventually.of_forall fun z ↦ by simp only [sq]; rfl)
    rw [abs_of_nonneg (by positivity)]
    refine le_trans (mul_le_of_le_one_left (by positivity) (by linarith only [hε2])) (le_of_eq ?_)
    simp only [k]
    ring
  have hA : OuterChartRefTame J lam tau tau M cA (fun z ↦ outerChartRefTimeOf ε (B z)) q :=
    (bA.add hEA hl ht).congr_frequently (hsm.mono fun z hz ↦ hz.1)
      (hloc.mono fun τ hτ ↦ hτ.mono fun z hz ↦ hz.2.2.2.2.1)
  have hcA₁ : cA ≤ C₁ := by
    rw [hC₁]
    have : 0 ≤ cs := by positivity
    linarith only [hcR, ha, this]
  have hcR₁ : cR ≤ C₁ := by
    rw [hC₁]
    have : 0 ≤ cs := by positivity
    linarith only [hcA, ha, this]
  have hcs₁ : cs ≤ C₁ := by
    rw [hC₁]
    linarith only [hcA, hcR, ha]
  have ha₁ : a ≤ C₁ := by
    rw [hC₁]
    have : 0 ≤ cs := by positivity
    linarith only [hcA, hcR, this]
  -- The reaction coefficient.
  have hreact : OuterChartRefTame J lam tau 1 M cR (fun z ↦ outerChartRefReactionOf ε (B z)) q := by
    have d₁ : OuterChartRefTame J lam tau 1 M (1 + a) (fun z ↦ O.d ε (Ψ (X z))) q := by
      have h₁ := (OuterChartRefTame.const (J := J) (lam := lam) (tau := tau) (M := M) (q := q) hone 1).add
        ((bd.weaken hl₁).const_mul ε) hl ht
      refine h₁.mono hone ?_
      rw [abs_one, abs_of_pos hε]
      exact add_le_add_right (mul_le_of_le_one_left ha hε₁) 1
    have l₁ := OuterChartRefTame.sum Finset.univ hone hl ht fun (v : Fin 2) _ ↦ bS₂ v v
    have l₂ := slow fun v ↦ (slow fun u ↦ bS₂ u v).mono hone (mul_le_of_le_one_right hs hκ₁)
    have l₃ := (hE.const_mul (2 * J⁻¹))
    have hJi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ S.one_le
    have hJp : 0 ≤ J⁻¹ := (inv_pos.mpr (zero_lt_one.trans_le S.one_le)).le
    have l₄ : OuterChartRefTame J lam tau 1 M (2 * a + (2 * (k * (K * s)) + 2 * s)) _ q :=
      (l₁.sub (l₂.add l₃ hl ht) hl ht).mono hone (by
        rw [Finset.card_univ, Fintype.card_fin, abs_of_nonneg (by positivity)]
        push_cast
        have e₁ : 2 * (k * (K * s)) * κ ≤ 2 * (k * (K * s)) := mul_le_of_le_one_right (by positivity) hκ₁
        have e₂ : 2 * J⁻¹ * (s * κ) ≤ 2 * 1 * (s * 1) := by gcongr
        change 2 * a + _ ≤ _
        linarith only [e₁, e₂])
    have l₅ := bR.neg.sub ((d₁.mul l₄ hl ht hone le_rfl).const_mul (1 / 4)) hl ht
    refine (l₅.mono hone ?_).congr_frequently (hsm.mono fun z hz ↦ hz.2.2.1)
      (hloc.mono fun τ hτ ↦ hτ.mono fun z hz ↦ ?_)
    · rw [abs_of_nonneg (by norm_num)]
      have e₁ : 0 ≤ k * ((1 + a) * (2 * a + (2 * (k * (K * s)) + 2 * s))) := by positivity
      change a + 1 / 4 * (k * ((1 + a) * (2 * a + (2 * (k * (K * s)) + 2 * s)))) ≤ _
      simp only [cR]
      linarith only [e₁]
    · refine hz.2.2.2.2.2.1.trans ?_
      simp only [hΨ]
      ring
  refine ⟨⟨fun z ↦ ((B z).1.1.1.1 - 1) / ε, fun j z ↦ outerChartRefSlopeOf (B z) j / ε ^ 2, ?_⟩,
    hA.mono ht.le hcA₁, hreact.mono hone hcR₁, hgeo, qd, qR, ?_⟩
  · refine ⟨(hA.weaken htl).mono hl.le hcA₁, Eventually.of_forall fun z ↦ ?_, (bd.mono hl.le ha₁).congr_frequently
      (Eventually.of_forall fun z ↦ (hBs.fst.fst.fst.fst.contDiffAt.sub contDiffAt_const).div_const ε)
        (hloc.mono fun τ hτ ↦ hτ.mono fun z hz ↦ ?_), fun j ↦ Eventually.of_forall fun z ↦ ?_,
      fun j ↦ ((comb bS j).mono hl.le hcs₁).congr_frequently (hsm.mono fun z hz ↦ (hz.2.1 j).div_const _)
        (hloc.mono fun τ hτ ↦ hτ.mono fun z hz ↦ ?_), fun i ↦ ?_⟩
    · field_simp
      ring
    · change ((B z).1.1.1.1 - 1) / ε = O.d₁ ε (Ψ (X z))
      rw [hz.2.1]
      change (1 + ε * O.d₁ ε (Ψ (X z)) - 1) / ε = _
      field_simp
      ring
    · field_simp
    · change outerChartRefSlopeOf (B z) j / ε ^ 2 = _
      rw [hz.2.2.2.1 j]
      field_simp
      rfl
    · have hYs : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ (fun z ↦ (B z).1.2.1.1 i) z :=
        Eventually.of_forall fun z ↦ (contDiff_pi.mp hBs.fst.snd.fst.fst i).contDiffAt
      refine Fin.cases (motive := fun i ↦ (∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ (fun z ↦ (B z).1.2.1.1 i) z) →
        OuterChartRefTame J lam tau lam M C₁ (fun z ↦ (B z).1.2.1.1 i) q) (fun hYs ↦ ?_) (fun j hYs ↦ ?_) i hYs
      · refine ((bT.const_mul (1 / 2)).mono hl.le ?_).congr_frequently hYs
          (hloc.mono fun τ hτ ↦ hτ.mono fun z hz ↦ hz.2.2.2.2.2.2.1)
        rw [abs_of_nonneg (by norm_num)]
        change 1 / 2 * a ≤ C₁
        linarith only [ha₁, ha]
      · refine (((comb bY j).const_mul (1 / 2)).mono hl.le ?_).congr_frequently hYs
          (hloc.mono fun τ hτ ↦ hτ.mono fun z hz ↦ hz.2.2.2.2.2.2.2.1 j)
        rw [abs_of_nonneg (by norm_num)]
        have : 0 ≤ cs := by positivity
        linarith only [hcs₁, this]
  · have h₀ : outerChartRefTimeOf ε (B q) = (O.system F ε w p).A ζ₀ + ε ^ 2 / 4 *
        (∑ v, ⟪e v, (X q).2.2⟫_ℝ * outerDir (F.Y ε v) O.Q (Ψ (X q))) ^ 2 :=
      outerChartRef_word_eq_of_frequently (J := J) (hsm.mono fun z hz ↦ hz.1) (bA.add hEA hl ht).smooth
        (hloc.mono fun τ hτ ↦ hτ.mono fun z hz ↦ hz.2.2.2.2.1) []
    have h₁ : outerChartRefTimeOf ε (B q) - (O.system F ε w p).A ζ₀ = ε ^ 2 / 4 *
        (∑ v, ⟪e v, (X q).2.2⟫_ℝ * outerDir (F.Y ε v) O.Q (Ψ (X q))) ^ 2 := by
      rw [h₀]
      exact add_sub_cancel_left _ _
    have h₂ := hE.value
    rw [h₁, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 / 4)]
    have h₃ : |∑ v, ⟪e v, (X q).2.2⟫_ℝ * outerDir (F.Y ε v) O.Q (Ψ (X q))| ^ 2 ≤ (s * κ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    calc _ ≤ 1 * (s * κ) ^ 2 := mul_le_mul (by linarith only [hε2]) h₃ (by positivity) zero_le_one
      _ = s * s * κ ^ 2 := by ring
      _ ≤ C₁ * κ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hcA₁) (sq_nonneg κ)
        have e₁ : s * s ≤ k * (s * s) := le_mul_of_one_le_left (mul_nonneg hs hs) hk
        simp only [cA]
        linarith only [e₁, ha]

end NLW
