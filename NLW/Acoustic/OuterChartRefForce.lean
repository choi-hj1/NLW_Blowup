module

public import NLW.Acoustic.OuterChartRefForcing
public import NLW.Acoustic.OuterChartRefLocalTame
import all NLW.Acoustic.OuterChartRefForcing
import all NLW.Acoustic.OuterChartRefLocalTame
import all NLW.Acoustic.OuterChartRefModel
import all NLW.Acoustic.OuterChartRefLocal
import all NLW.Acoustic.OuterChartRefRead
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.OuterDampingPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the forcing of a chart solution

The residual `F` in the proof of Corollary 6.4. The forcing is minus the speed of the graph times
the residual of the leading equation. For a chart solution its words through a fixed order are at
most any fixed power of `ε`, under the hypotheses of `exists_outerChartRef_forcing`. The height need
only be that of the profile, and the flat equation need only hold, near the graphs at a sequence of
evolution times converging to the given one, so that the end points of the interval are included. -/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- Near a point the forcing is the product of the speed of the graph with the flat residual and the
metric error. -/
private theorem forcing_eq {ε J L : ℝ} {Ω : Angles} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile}
    {g w : OuterChartPoint → ℝ} {h : Phys → ℝ} (S : OuterChartRefSetting ε J Ω e F) {pole : UnitSphere}
    {ρ : Space → UnitSphere} (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (hO : O.Smooth) (hOp : OuterChartPeriodic O.Q)
    (hg : ContDiff ℝ ∞ g) (hU : ∀ ζ, O.speed F ε ζ ≠ 0)
    (hUw : ∀ ζ, O.speed F ε ζ + w ζ ≠ 0) (hh : ContDiff ℝ ∞ h) (hhp : AcousticPhysicalPeriodic h)
    (hrate : ∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) (p : Fin 2 → OuterChartPoint → ℝ) {t : ℝ} {θ : Angles}
    {y : UnitSphere} (hgraph : OuterChartRefGraph ε J e F O h t (ρ (y : Space)))
    (hR : ∀ᶠ ζ in 𝓝 (outerChartRefMap ε (ε * J) e F (t, (θ, (ρ (y : Space) : Space)))),
      OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ) :
    let Ψ := outerChartRefMap ε (ε * J) e F
    let X := outerSlowRetract ρ
    let B := outerExactCapBackground .outgoing ε J Ω h (fun z ↦ g (Ψ z)) pole ρ
    ∀ᶠ z in 𝓝 ((t, (θ, (y : Space))) : ℝ × E), -(B z).1.1.1.1 * outerChartRefResidualOf L (B z) =
      -O.d ε (Ψ (X z)) * OuterProfile.flatResidual F ε L g (O.graphPoint ε (Ψ (X z))) +
        -O.d ε (Ψ (X z)) * outerChartRefMetric ε J e F g (outerExactFoot h ρ z) := by
  intro Ψ X B
  have hρc : Continuous ρ := Continuous.subtype_mk (f := fun y ↦ (ρ y : Space)) hρ.continuous fun y ↦ (ρ y).2
  have hc₁ : ContinuousAt (fun z : ℝ × E ↦ ((z.1, ρ z.2.2) : ℝ × UnitSphere)) (t, (θ, (y : Space))) :=
    (continuous_fst.prodMk (hρc.comp continuous_snd.snd)).continuousAt
  filter_upwards [outerChartRef_local S hρ hcap hO hOp hg hU hUw hh hhp hrate p hgraph hR,
    hc₁.eventually hgraph] with z hz hz'
  have hy : ‖(outerExactFoot h ρ z).2.2‖ = 1 := mem_sphere_zero_iff_norm.mp (ρ z.2.2).2
  have h₁ : Ψ (outerExactFoot h ρ z) = O.graphPoint ε (Ψ (X z)) := Prod.ext (hz' z.2.1) rfl
  have h₂ : outerChartRefResidualOf L (B z) = OuterProfile.flatResidual F ε L g (O.graphPoint ε (Ψ (X z))) +
      outerChartRefMetric ε J e F g (outerExactFoot h ρ z) := by
    refine (hz.2.2.2.2.2.2.2.2 L).trans ?_
    refine (outerChartRef_model S hg (x := outerExactFoot h ρ z) hy).trans ?_
    rw [← h₁]
  rw [hz.2.1, h₂]
  ring

/-- The residual `F` in the proof of Corollary 6.4: the words of the forcing of a chart solution are
smaller than any power of `ε`. For the order `M`, the power `q` of the polynomial bounds, the
constant `C` of the chart bounds and the accuracy `a` there are `N` and `ε₀` such that the words
through order `M` are at most `ε ^ (a + 1)` for `ε < ε₀` when `J⁻¹` and the slow coordinates divided
by the radius `ε J` are at most `ε ^ N`. Assumed are the chart bounds at the point, bounds `ε ^
(-q)` for the words of the height and the derivatives of the potential, and that at times converging
to `t` the height is that of the profile and the flat equation holds. -/
theorem exists_outerChartRef_forcing {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (M q : ℕ) {C : ℝ} (hC : 0 ≤ C) (a : ℕ) :
    ∃ N : ℕ, ∃ ε₀ > (0 : ℝ), ∀ {ε J L : ℝ} {Ω : Angles} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile}
      {g w : OuterChartPoint → ℝ} {h : Phys → ℝ} (p : Fin 2 → OuterChartPoint → ℝ) {t : ℝ} {θ : Angles}
      {y : UnitSphere}, ε < ε₀ → OuterChartRefSetting ε J Ω e F → O.Smooth → OuterChartPeriodic O.Q →
      ContDiff ℝ ∞ g → (∀ ζ, O.speed F ε ζ ≠ 0) → (∀ ζ, O.speed F ε ζ + w ζ ≠ 0) →
      ContDiff ℝ ∞ h → AcousticPhysicalPeriodic h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) →
      J⁻¹ ≤ ε ^ N → (∀ v, |⟪e v, (ρ (y : Space) : Space)⟫_ℝ| ≤ ε ^ N) →
      let Ψ := outerChartRefMap ε (ε * J) e F
      let ζ₀ := Ψ (t, (θ, (ρ (y : Space) : Space)))
      let B := outerExactCapBackground .outgoing ε J Ω h (fun z ↦ g (Ψ z)) pole ρ
      (∀ᶠ ζ in 𝓝 ζ₀, OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ) →
      OuterChartRefChartBounds ε C M O F w p ζ₀ →
      (∀ v : List MixedLetter, 0 < v.length → v.length ≤ M →
        ‖dampingAmbientWord J h v (t, (θ, (ρ (y : Space) : Space)))‖ ≤ (ε ^ q)⁻¹) →
      OuterChartRefBounded 1 1 (M + 2) (ε ^ q)⁻¹ g (O.graphPoint ε ζ₀) →
      (∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ (ρ (y : Space)) ∧ ∀ᶠ ζ in 𝓝 ((τ, ζ₀.2) : OuterChartPoint),
        OuterProfile.flatResidual F ε L g (O.graphPoint ε ζ) = 0) →
      ∀ v : List MixedLetter, v.length ≤ M → |dampingAmbientWord J
        (fun z ↦ -(B z).1.1.1.1 * outerChartRefResidualOf L (B z)) v (t, (θ, (y : Space)))| ≤ ε ^ (a + 1) := by
  obtain ⟨K₁, hK₁, hread⟩ := exists_outerChartRef_read hρ M C
  obtain ⟨K₂, hK₂, hmetric⟩ := exists_outerChartRefMetric_le M hC
  obtain ⟨K₃, hK₃, hfoot⟩ := exists_outerExactFoot_word_le hρ M
  have hK₁₀ := zero_le_one.trans hK₁
  have hK₃₀ := zero_le_one.trans hK₃
  let k : ℝ := 2 ^ M
  let K := k * ((1 + K₁ * C) * (K₃ * K₂))
  have hK : 0 ≤ K := by positivity
  refine ⟨3 * M + q * M + 2 + q + (a + 1) + 1, 1 / (K + 1), by positivity, ?_⟩
  set N := 3 * M + q * M + 2 + q + (a + 1) + 1 with hN
  intro ε J L Ω e F O g w h p t θ y hεm S hO hOp hg hU hUw hh hhp hrate hJ hX Ψ ζ₀ B hR HB Hh Hg
    hres v hv
  have hε := S.eps_pos
  have hε₁ := S.eps_le
  have hKε : ε * (K + 1) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hεm).le
  have hone : (0 : ℝ) ≤ 1 := zero_le_one
  have hJ₀ : 0 < J := zero_lt_one.trans_le S.one_le
  have hκ₁ : ε ^ N ≤ 1 := pow_le_one₀ hε.le hε₁
  let X := outerSlowRetract ρ
  let x : E := (θ, (y : Space))
  let q₀ : ℝ × E := (t, x)
  have hXs : ContDiff ℝ ∞ X := contDiff_outerSlowRetract hρ
  have hΨX : ContDiff ℝ ∞ fun z ↦ Ψ (X z) := Ψ.contDiff.comp hXs
  have hds : ContDiff ℝ ∞ fun z ↦ -O.d ε (Ψ (X z)) := ((OuterProfile.Smooth.d (ε := ε) hO).comp hΨX).neg
  have hE : ContDiff ℝ ∞ (outerChartRefMetric ε J e F g) := by
    have k₁ (v : Fin 2) : ContDiff ℝ ∞ fun x : Phys ↦ ⟪e v, x.2.2⟫_ℝ := contDiff_const.inner ℝ contDiff_snd.snd
    have k₂ (v : Fin 2) : ContDiff ℝ ∞ (outerDir (F.Y ε v) g) := contDiff_outerDir hg _
    have k₃ (u v : Fin 2) : ContDiff ℝ ∞ (outerDir (F.Y ε u) (outerDir (F.Y ε v) g)) := contDiff_outerDir (k₂ v) _
    unfold outerChartRefMetric
    exact contDiff_const.mul ((ContDiff.sum fun v _ ↦ (k₁ v).mul (ContDiff.sum fun u _ ↦ (k₁ u).mul
      ((k₃ u v).comp Ψ.contDiff))).add (contDiff_const.mul (ContDiff.sum fun v _ ↦ (k₁ v).mul
        ((k₂ v).comp Ψ.contDiff))))
  have hfs : ContDiff ℝ ∞ (outerExactFoot h ρ) := contDiff_outerExactFoot hh hρ
  -- The forcing has the words of the metric term.
  let f' : ℝ × E → ℝ := fun z ↦ -O.d ε (Ψ (X z)) * outerChartRefMetric ε J e F g (outerExactFoot h ρ z)
  have hf's : ContDiff ℝ ∞ f' := hds.mul (hE.comp hfs)
  have hgr : ∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ (ρ (y : Space)) := hres.mono fun τ hτ ↦ hτ.1
  have hBs : ContDiff ℝ ∞ B := contDiff_outerExactCapBackground hε.ne' hh (hg.comp Ψ.contDiff) hrate hρ hcap
  have hnear : ∀ᶠ τ in 𝓝 t, ∀ᶠ ζ in 𝓝 (Ψ (X (τ, x))),
      OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ :=
    (hΨX.continuous.comp (Continuous.prodMk_left x)).continuousAt.eventually hR.eventually_nhds
  have hfreq : ∃ᶠ τ in 𝓝 t, (fun z ↦ -(B z).1.1.1.1 * outerChartRefResidualOf L (B z)) =ᶠ[𝓝 (τ, x)] f' := by
    refine (hres.and_eventually hnear).mono fun τ hτ ↦ ?_
    have h₁ := forcing_eq (L := L) S hρ hcap hO hOp hg hU hUw hh hhp hrate p (θ := θ) (y := y) hτ.1.1 hτ.2
    have h₂ : Tendsto (fun z ↦ Ψ (X z)) (𝓝 ((τ, x) : ℝ × E)) (𝓝 ((τ, ζ₀.2) : OuterChartPoint)) :=
      hΨX.continuous.tendsto' _ _ rfl
    filter_upwards [h₁, h₂.eventually hτ.1.2] with z hz hz'
    refine hz.trans ?_
    change -O.d ε (Ψ (X z)) * OuterProfile.flatResidual F ε L g (O.graphPoint ε (Ψ (X z))) + f' z = f' z
    rw [hz', mul_zero, zero_add]
  -- The forcing is smooth near the point.
  have hfs' : ∀ᶠ z in 𝓝 q₀, ContDiffAt ℝ ∞ (fun z ↦ -(B z).1.1.1.1 * outerChartRefResidualOf L (B z)) z := by
    have h₁ : (B q₀).2.1.1.1 = O.speed F ε ζ₀ + w ζ₀ := by
      have h₂ : (B q₀).2.1.1.1 = 2 * dampingAmbientWord J (fun z ↦ g (Ψ z)) [none] (outerExactFoot h ρ q₀) :=
        outerChartRef_capBackground_velocity pole (ρ (y : Space) : Space) (t, θ, (ρ (y : Space) : Space))
      have h₃ := (outerChartRef_letter (J := J) (e := e) (F := F) hε.ne' hJ₀.ne' hg (outerExactFoot h ρ q₀)).1
      have h₄ : Ψ (outerExactFoot h ρ q₀) = O.graphPoint ε ζ₀ :=
        Prod.ext (outerChartRef_words_of_frequently hgr hh hhp hO hOp θ []) rfl
      rw [h₂, h₃]
      change 2 * outerChartTime g (Ψ (outerExactFoot h ρ q₀)) = _
      rw [h₄]
      exact hR.self_of_nhds
    have h₂ : ∀ᶠ z in 𝓝 q₀, (B z).2.1.1.1 ≠ 0 :=
      hBs.snd.fst.fst.fst.continuous.continuousAt.eventually_ne (h₁ ▸ hUw ζ₀)
    filter_upwards [h₂] with z hz
    exact hBs.fst.fst.fst.fst.contDiffAt.neg.mul
      (contDiffAt_outerChartRef_scalars ε L hBs.contDiffAt (neg_ne_zero.mpr (hrate _)) hz).2.2.2
  have hword := outerChartRef_word_eq_of_frequently (J := J) hfs' (Eventually.of_forall fun z ↦ hf's.contDiffAt)
    hfreq v
  change |dampingAmbientWord J _ v (t, x)| ≤ _
  rw [hword]
  -- The words of the metric term.
  have he (v : Fin 2) : ‖e v‖ ≤ 1 := by
    have h₁ := S.frame v v
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h₁
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h₁.le
  have hμ : 0 < ε ^ 3 := pow_pos hε 3
  have hnat (r : ℝ) (hr : r ≤ 3) : ε ^ 3 ≤ ε ^ r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by exact_mod_cast hr)
  set P := ((ε ^ 3) ^ M)⁻¹ with hP
  have hP₁ : 1 ≤ P := (one_le_inv₀ (pow_pos hμ M)).mpr (pow_le_one₀ hμ.le (pow_le_one₀ hε.le hε₁))
  have b₁ : OuterChartRefTame J 1 1 1 M ((1 + K₁ * C) * P) (fun z ↦ -O.d ε (Ψ (X z))) q₀ := by
    have hl₁ : ε ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
    have h₁ : OuterChartRefBounded 1 1 M (C * P) (O.d₁ ε) ζ₀ :=
      OuterChartRefGain.unweighted ⟨HB.speed.smooth, HB.speed.value, fun u hu₀ hu ↦ (HB.speed.word u hu₀ hu).trans
        (mul_le_mul_of_nonneg_left hl₁ hC)⟩ hμ (pow_le_one₀ hε.le hε₁) (hnat _ (by norm_num)) (hnat _ (by norm_num))
    have h₂ := (hread (e := e) (F := F) (t := t) (θ := θ) (y := y) (κ := ε ^ N) hε.ne' S.one_le one_pos le_rfl
      one_pos le_rfl he HB.fast hJ hX).1 hone h₁.gain
    have h₃ := ((OuterChartRefTame.const (J := J) (lam := 1) (tau := 1) (M := M) (q := q₀) hone 1).add
      (h₂.const_mul ε) one_pos one_pos).neg
    refine (h₃.mono hone ?_).congr (Eventually.of_forall fun z ↦ rfl)
    rw [abs_one, abs_of_pos hε]
    have h₄ : ε * (K₁ * (C * P)) ≤ K₁ * (C * P) := mul_le_of_le_one_left (by positivity) hε₁
    linarith only [h₄, hP₁]
  have hy : ‖(ρ (y : Space) : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (ρ (y : Space)).2
  let x₁ : Phys := outerExactFoot h ρ q₀
  have hx₁ : Ψ x₁ = O.graphPoint ε ζ₀ := Prod.ext (outerChartRef_words_of_frequently hgr hh hhp hO hOp θ []) rfl
  have b₂ : OuterChartRefTame J 1 1 1 M (K₂ * (ε⁻¹ ^ 2 * (ε ^ N * (ε ^ q)⁻¹))) (outerChartRefMetric ε J e F g) x₁ :=
    hmetric S HB.fast hy hJ hκ₁ hX (hx₁ ▸ Hg)
  have hH : 1 ≤ (ε ^ q)⁻¹ := (one_le_inv₀ (pow_pos hε q)).mpr (pow_le_one₀ hε.le hε₁)
  have b₃ : OuterChartRefTame J 1 1 1 M (K₃ * ((ε ^ q)⁻¹) ^ M * (K₂ * (ε⁻¹ ^ 2 * (ε ^ N * (ε ^ q)⁻¹))))
      (fun z ↦ outerChartRefMetric ε J e F g (outerExactFoot h ρ z)) q₀ := by
    have h₁ := hfoot S.one_le hH hh hE t θ y Hh fun u hu ↦ by
      have h₂ := b₂.all le_rfl u hu
      rw [mixedWordWeight_one_one, one_mul] at h₂
      exact h₂
    refine ⟨Eventually.of_forall fun z ↦ (hE.comp hfs).contDiffAt, h₁ [] (Nat.zero_le _), fun u _ hu ↦ ?_⟩
    rw [mixedWordWeight_one_one, one_mul, mul_one]
    exact h₁ u hu
  have b₄ := (b₁.mul b₃ one_pos one_pos hone le_rfl).all le_rfl v hv
  rw [mixedWordWeight_one_one, one_mul] at b₄
  refine b₄.trans ?_
  have hpow : P * (((ε ^ q)⁻¹) ^ M * (ε⁻¹ ^ 2 * (ε ^ N * (ε ^ q)⁻¹))) = ε * ε ^ (a + 1) := by
    have e₁ : ε ^ N = (ε ^ 3) ^ M * (ε ^ q) ^ M * ε ^ 2 * ε ^ q * ε ^ (a + 1) * ε := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ, hN]
    rw [e₁, hP, inv_pow, inv_pow]
    field_simp
  calc _ = K * (P * (((ε ^ q)⁻¹) ^ M * (ε⁻¹ ^ 2 * (ε ^ N * (ε ^ q)⁻¹)))) := by
        simp only [K, k]
        ring
    _ = (ε * K) * ε ^ (a + 1) := by
      rw [hpow]
      ring
    _ ≤ 1 * ε ^ (a + 1) := mul_le_mul_of_nonneg_right (by linarith only [hKε, hε]) (pow_pos hε _).le
    _ = _ := one_mul _

end NLW
