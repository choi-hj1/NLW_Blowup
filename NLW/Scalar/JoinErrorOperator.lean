module

public import NLW.Scalar.JoinFullComparison
public import NLW.Scalar.JoinCycleData
public import NLW.Scalar.JoinSpatialSpectral

import NLW.Scalar.JoinMainLinear
import NLW.Scalar.JoinTruncationLinear
import NLW.Scalar.JoinOuterCutoff
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalProduct
import NLW.Scalar.RegularSchedule
import NLW.Scalar.TemporalScheduledEstimate
import Mathlib.Tactic.Ring

/-! # The low joining error on linear weak input fields

The error is the outer cutoff of the main and kernel truncation commutators
on the localized Fourier displacement and its weak time derivative.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "ν[" a "]" => Measure.restrict (volume : Measure ℝ) (Ioi a)
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "castB(" b ")" => (fun i a ↦ ((b i a : ℝ) : ℂ))
local notation "preError(" ρ "," h "," δ "," c₁ "," c₂ "," b₁ "," g "," v ")" =>
  (joinMainCommutator h δ c₁ c₂ castB(b₁) g v +
    joinTruncationCommutator ρ h δ c₁ c₂ b₁ g v)

private theorem tail_prod (a : ℝ) : μ[a] = (ν[a]).prod (volume : Measure Space) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]

private theorem ae_shift_congr {ν : Measure ℝ} [SFinite ν]
    {u v : ST → ℂ} (h : u =ᵐ[ν.prod volume] v) :
    ∀ᵐ x ∂(ν.prod (volume : Measure Space)),
      ∀ᵐ z : Space, u (x.1, x.2 - z) = v (x.1, x.2 - z) := by
  have hs := Measure.ae_ae_of_ae_prod h
  exact (Measure.quasiMeasurePreserving_fst (μ := ν)
    (ν := (volume : Measure Space))).ae hs |>.mono fun x hx ↦
      (volume.measurePreserving_sub_left x.2).quasiMeasurePreserving.ae hx

private theorem preError_congr_ae {ν : Measure ℝ} [SFinite ν]
    (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ)
    (b₁ : I₁ → ℝ → ℝ) {u uDt v vDt : ST → ℂ}
    (hu : u =ᵐ[ν.prod volume] v) (hDt : uDt =ᵐ[ν.prod volume] vDt) :
    preError(ρ, h, δ, c₁, c₂, b₁, u, uDt) =ᵐ[ν.prod volume] preError(ρ, h, δ, c₁, c₂, b₁, v, vDt) := by
  filter_upwards [hu, hDt, ae_shift_congr hu, ae_shift_congr hDt] with x hx hxDt hs hsDt
  have hc (c : Space → ℂ) (k : Space → ℂ) {w w' : ST → ℂ}
      (he : ∀ᵐ z : Space, w (x.1, x.2 - z) = w' (x.1, x.2 - z)) :
      complexConvolution c (fun ξ ↦ k ξ * w (x.1, ξ)) x.2 =
        complexConvolution c (fun ξ ↦ k ξ * w' (x.1, ξ)) x.2 :=
    integral_congr_ae (he.mono fun z hz ↦ by dsimp only; rw [hz])
  have hmain (c : ST → ℂ) (p : Space → ℂ) {w w' : ST → ℂ}
      (he : ∀ᵐ z : Space, w (x.1, x.2 - z) = w' (x.1, x.2 - z)) :
      joinSpatialCommutator h δ x.1 c w p x.2 = joinSpatialCommutator h δ x.1 c w' p x.2 := by
    simp only [joinSpatialCommutator, ← mul_assoc, hc _ _ he]
  have htrunc (e c p : ST → ℂ) {w w' : ST → ℂ}
      (he : ∀ᵐ z : Space, w (x.1, x.2 - z) = w' (x.1, x.2 - z)) :
      joinTruncationBracket e c p w x = joinTruncationBracket e c p w' x := by
    simp only [joinTruncationBracket, ← mul_assoc, hc _ _ he]
  have htrans (e c : ST → ℂ) (p : Space → ℂ) (b : ℝ → ℝ) :
      joinTruncationTransport e b c p u x = joinTruncationTransport e b c p v x := by
    simp only [joinTruncationTransport, hx, ← mul_assoc, hc _ _ hs]
  have ha : ∀ᵐ z ∂joinMainShiftMeasure, u (x.1, x.2 - z) = v (x.1, x.2 - z) := by
    rw [joinMainShiftMeasure, ae_add_measure_iff, ae_dirac_eq]
    exact ⟨hs, by simpa only [eventually_pure, sub_zero, Prod.eta] using hx⟩
  have hatom : joinMainTransportTerm h δ c₁ castB(b₁) u x =
      joinMainTransportTerm h δ c₁ castB(b₁) v x :=
    integral_congr_ae (ha.mono fun _ hz ↦ by dsimp only; rw [hz])
  simp only [joinMainCommutator, joinMainTimeTerms_eq_add_transport, joinT1T2Bracket,
    joinTruncationCommutator, Pi.add_apply, Finset.sum_apply, hx, hxDt, hatom,
    hmain _ _ hs, hmain _ _ hsDt, htrunc _ _ _ hs, htrunc _ _ _ hsDt, htrans]

/-- The actual five-term error followed by the outer cutoff is independent
of the joint representatives of the displacement and velocity. -/
theorem joinFullCommutator_congr_ae {ν : Measure ℝ} [SFinite ν]
    (χ ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ)
    (b₁ : I₁ → ℝ → ℝ) {u uDt v vDt : ST → ℂ}
    (hu : u =ᵐ[ν.prod volume] v) (hDt : uDt =ᵐ[ν.prod volume] vDt) :
    joinFullCommutator χ ρ h δ c₁ c₂ b₁ u uDt =ᵐ[ν.prod volume]
      joinFullCommutator χ ρ h δ c₁ c₂ b₁ v vDt :=
  joinOuterCutoff_congr_ae χ (preError_congr_ae ρ h δ c₁ c₂ b₁ hu hDt)

private theorem measurable_cutoff (χ : 𝓢(Space, ℂ)) {F : ST → ℂ} (hF : Measurable F) :
    Measurable (joinOuterCutoff χ F) := by
  have hc : Measurable (𝓕 (χ : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable
  exact measurable_complexConvolution (f := fun _ ξ ↦ 𝓕 (χ : Space → ℂ) ξ)
    (g := fun a ξ ↦ F (a, ξ)) (hc.comp measurable_snd) hF

private theorem cutoff_linear_ae {ν : Measure ℝ} [SFinite ν]
    (χ : 𝓢(Space, ℂ)) {H f : ℝ → ℝ} (hH : Measurable H) (hf : Measurable f)
    (hpos : ∀ᵐ a ∂ν, 0 < H a ∧ H a < 1)
    {F G : ST → ℂ} (r s : ℝ) (hF : AEStronglyMeasurable F (ν.prod volume))
    (hG : AEStronglyMeasurable G (ν.prod volume))
    (hWF : MemLp (joinedErrorProfile H f F) 2 (ν.prod volume))
    (hWG : MemLp (joinedErrorProfile H f G) 2 (ν.prod volume)) :
    joinOuterCutoff χ (r • F + s • G) =ᵐ[ν.prod volume]
      r • joinOuterCutoff χ F + s • joinOuterCutoff χ G := by
  suffices hmeas : ∀ {U V : ST → ℂ}, Measurable U → Measurable V →
      MemLp (joinedErrorProfile H f U) 2 (ν.prod volume) →
      MemLp (joinedErrorProfile H f V) 2 (ν.prod volume) →
      joinOuterCutoff χ (r • U + s • V) =ᵐ[ν.prod volume]
      r • joinOuterCutoff χ U + s • joinOuterCutoff χ V by
    have hW {u v : ST → ℂ} (hv : u =ᵐ[ν.prod volume] v) :
        joinedErrorProfile H f u =ᵐ[ν.prod volume] joinedErrorProfile H f v :=
      hv.mono fun x hx ↦ by simp only [joinedErrorProfile, hx]
    exact (joinOuterCutoff_congr_ae χ
      ((hF.ae_eq_mk.fun_comp (r • ·)).add (hG.ae_eq_mk.fun_comp (s • ·)))).trans
        ((hmeas hF.measurable_mk hG.measurable_mk (hWF.ae_eq (hW hF.ae_eq_mk))
          (hWG.ae_eq (hW hG.ae_eq_mk))).trans
          (((joinOuterCutoff_congr_ae χ hF.ae_eq_mk).fun_comp (r • ·)).add
            ((joinOuterCutoff_congr_ae χ hG.ae_eq_mk).fun_comp (s • ·))).symm)
  intro U V hU hV hWU hWV
  have hc : Measurable (𝓕 (χ : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable
  have hslices {u : ST → ℂ} (hu : Measurable u)
      (hw : MemLp (joinedErrorProfile H f u) 2 (ν.prod volume)) :
      ∀ᵐ a ∂ν, ∀ᵐ x : Space, Integrable (fun z ↦ 𝓕 (χ : Space → ℂ) z * u (a, x - z)) := by
    let Q (p : ST) := (lam p.2)⁻¹ * d4 (H p.1) (lam p.2)
    let W (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
    have hL := lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : ST → Space))
    have hQ : Measurable Q :=
      hL.inv.mul (measurable_const.add
        ((((hH.comp measurable_fst).pow_const (5 : ℕ)).mul hL).pow_const (4 : ℕ)))
    have hW : Measurable W :=
      (hH.inv.log.pow_const (1 / 4 : ℝ)).mul (Real.measurable_exp.comp hf)
    have hWpos : ∀ᵐ a ∂ν, 0 < W a := hpos.mono fun a ha ↦
      mul_pos (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ ha.1).2 ha.2)) _)
        (Real.exp_pos _)
    have hw' : MemLp (fun p : ST ↦ W p.1 • (Q p • u p)) 2 (ν.prod volume) := by
      have heq : (fun p : ST ↦ W p.1 • (Q p • u p)) = joinedErrorProfile H f u := by
        funext p
        simp only [W, Q, joinedErrorProfile, smul_smul, mul_assoc]
      rwa [heq]
    filter_upwards [((memLp_two_prod_smul_iff_slice (hQ.smul hu) hW hWpos).1 hw').1]
      with a ha
    exact (joinOuterCutoff_slice_bound hc (hu.comp measurable_prodMk_left)
      (integrable_joinOuterCutoff_moment χ) (H a) ha).1
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_cutoff χ
    ((hU.const_smul r).add (hV.const_smul s)))
      (((measurable_cutoff χ hU).const_smul r).add ((measurable_cutoff χ hV).const_smul s)))).2
  filter_upwards [hslices hU hWU, hslices hV hWV] with a ha hb
  filter_upwards [ha, hb] with x hx hy
  simp only [joinOuterCutoff, complexConvolution, Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm]
  simpa only [Pi.smul_apply, integral_smul] using integral_add (hx.smul r) (hy.smul s)

private theorem lpNorm_two_congr {μ : Measure ST} {F G : ST → ℂ} (h : F =ᵐ[μ] G) :
    lpNorm F 2 μ = lpNorm G 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

private theorem error_profile_congr {μ : Measure ST} {H f : ℝ → ℝ} {U V : ST → ℂ}
    (h : U =ᵐ[μ] V) : joinedErrorProfile H f U =ᵐ[μ] joinedErrorProfile H f V :=
  h.mono fun x hx ↦ by simp only [joinedErrorProfile, hx]

private theorem preError_aestronglyMeasurable {ν : Measure ℝ} [SFinite ν]
    {H f : ℝ → ℝ} (hH : Measurable H) (hf : Measurable f)
    (hscale : ∀ᵐ a ∂ν, 0 < H a ∧ H a < 1) {F : ST → ℂ}
    (hF : MemLp (joinedErrorProfile H f F) 2 (ν.prod volume)) :
    AEStronglyMeasurable F (ν.prod volume) := by
  let Q (p : ST) := sourceTimeWeight H p.1 *
    (Real.exp (f p.1) * ((lam p.2)⁻¹ * d4 (H p.1) (lam p.2)))
  have hHt := hH.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
  have hlam := lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  have hQ : Measurable Q :=
    (hHt.inv.log.pow_const _).mul ((Real.measurable_exp.comp (hf.comp measurable_fst)).mul
      (hlam.inv.mul (measurable_const.add (((hHt.pow_const 5).mul hlam).pow_const 4))))
  refine (hQ.inv.aestronglyMeasurable.smul hF.aestronglyMeasurable).congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν)
    (ν := (volume : Measure Space))).ae hscale] with p hp
  have ht : 0 < sourceTimeWeight H p.1 :=
    Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hp.1).2 hp.2)) _
  have hd : 0 < d4 (H p.1) (lam p.2) :=
    add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg
      (mul_nonneg (pow_nonneg hp.1.le _) (japaneseBracket_pos _).le) _)
  have hpos : 0 < Q p :=
    mul_pos ht (mul_pos (Real.exp_pos _) (mul_pos (inv_pos.mpr (japaneseBracket_pos _)) hd))
  rw [Pi.smul_apply', Pi.inv_apply]
  have heq : joinedErrorProfile H f F p = Q p • F p := by rw [joinedErrorProfile, smul_smul]
  rw [heq, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- The unscaled cycles density of a real coefficient slot, with its
exterior constant subtracted. The derivative factor belongs to the density. -/
@[expose] noncomputable def joinRealCycleDensity (n : ℕ) (U : ST → ℝ) (b : ℝ → ℝ)
    (x : ST) : ℂ :=
  joinCycleDensity n (fun a y ↦ (U (a, y) : ℂ)) (fun a ↦ (b a : ℂ)) x.1 x.2

/-- Joint measurability of a real coefficient passes to its cycles density. -/
theorem measurable_joinRealCycleDensity (n : ℕ) {U : ST → ℝ} {b : ℝ → ℝ}
    (hU : Measurable U) (hb : Measurable b) : Measurable (joinRealCycleDensity n U b) :=
  measurable_joinCycleDensity n (Complex.continuous_ofReal.measurable.comp hU)
    (Complex.continuous_ofReal.measurable.comp hb)

/-- The real coefficient and its real exterior constant give a Hermitian
cycles density. -/
theorem joint_hermitian_ae_joinRealCycleDensity {ν : Measure ℝ}
    (n : ℕ) {U : ST → ℝ} {b : ℝ → ℝ} (hU : Measurable U) (hb : Measurable b) :
    joint_hermitian_ae (ν.prod volume) (joinRealCycleDensity n U b) := by
  apply joint_hermitian_ae.of_ae_slice (measurable_joinRealCycleDensity n hU hb)
  apply Eventually.of_forall
  intro a
  have hd : (fun ξ ↦ joinRealCycleDensity n U b (a, ξ)) =
      fun ξ ↦ ((2 * Real.pi : ℝ) ^ n) • 𝓕 (fun y ↦ ((U (a, y) - b a : ℝ) : ℂ)) ξ := by
    funext ξ
    simp only [joinRealCycleDensity, joinCycleDensity, Complex.ofReal_sub]
  change hermitian_ae (fun ξ ↦ joinRealCycleDensity n U b (a, ξ))
  rw [hd]
  exact (hermitian_ae_fourier_ofReal (fun y ↦ U (a, y) - b a)).smul_even
    (Eventually.of_forall fun _ ↦ rfl)

/-- The actual finite coefficient families in the joining error. Each
derivative slot uses its own cycles factor, including the exterior first-order
constants in the transport term. -/
@[expose] noncomputable def joinLowError (χ ρ : 𝓢(Space, ℂ)) (h δ : ℝ)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ)
    (b₁ : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ) (g v : ST → ℂ) : ST → ℂ :=
  joinFullCommutator χ ρ h δ
    (fun i ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁ i))
    (fun i ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i))
    (fun i a ↦ joinTransportCoefficientScale i * b₁ i a) g v

/-- The low error with the graph wave's physical coefficients grouped in the
finite first- and second-order monomial slots. The exterior coefficients are
grouped by the same rules. -/
@[expose] noncomputable def joinGraphLowError (χ ρ : 𝓢(Space, ℂ)) (h δ b : ℝ)
    (B : ST → Space) (d : Fin 3 → Fin 3 → ST → ℝ) (W : ℝ → Space → ℝ)
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    (g v : ST → ℂ) : ST → ℂ :=
  joinLowError χ ρ h δ
    (fun i x ↦ (joinT1JetIndex i).coefficient b B d W x.1 x.2)
    (fun i x ↦ joinT2JetSlot (fun j ↦ j.coefficient b B d W x.1 x.2) i)
    (fun i ↦ (joinT1JetIndex i).exteriorConstant b β βt dInf WInf)
    (fun i a ↦ joinT2JetSlot (fun j ↦ j.exteriorConstant b β βt dInf WInf a) i) g v

/-- The actual density agrees with the temporal coefficient chart on each
slice where the physical coefficient and its exterior constant are identified. -/
theorem TemporalCoefficientSlice.joinDensity_eq_joinRealCycleDensity
    {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ} {r : ℕ}
    {U : ST → ℝ} {b : ℝ → ℝ}
    (hj : JoinCoefficientJetBounds K T H r (fun a y ↦ U (a, y)) b)
    (hK : IsCompact K) {t : ℝ} (ht : t ∈ T) (d : JoinSpatialMonomial)
    (A : TemporalCoefficientSlice) (hphys : ∀ x, A.physical x = (U (t, x) : ℂ)) :
    A.joinDensity d = fun ξ ↦ joinRealCycleDensity d.order U b (t, ξ) :=
  TemporalCoefficientSlice.joinDensity_eq_joinCycleDensity hj hK ht d A hphys

local notation "L[" a "]" => Lp ℂ 2 (μ[a])

/-- Construct the measurable low error for the joined-wave correction from
the localized weak displacement and velocity. The input maps are real-linear
as a.e. classes. The comparison uses the same full exponential profile,
decoded source, and logarithmic rate as the Neumann correction. -/
theorem exists_joinLowError_operator {h δ C_b M N a₀ : ℝ}
    (χ ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hχreal : ∀ x, (χ x).im = 0) (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ) (b₁r : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ)
    (hU₁ : ∀ i, Measurable (U₁ i)) (hU₂ : ∀ i, Measurable (U₂ i))
    (hb₁r : ∀ i, Measurable (b₁r i)) (hb₂ : ∀ i, Measurable (b₂ i)) :
    let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁r i)
    let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i)
    let b₁ := fun (i : I₁) a ↦ joinTransportCoefficientScale i * b₁r i a
    ∀ (C : ℕ → ℝ), (∀ n, 0 ≤ C n) →
    (∀ i, ∀ᵐ a ∂ν[a₀],
      Integrable (fun z ↦ ‖z‖ * ‖c₁ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₁ i (a, z)‖) ≤ M) →
    (∀ i, ∀ᵐ a ∂ν[a₀],
      Integrable (fun z ↦ ‖z‖ * ‖c₂ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₂ i (a, z)‖) ≤ M) →
    (∀ i n, ∀ᵐ a ∂ν[a₀], Integrable (fun z ↦ lam z ^ n * ‖c₁ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₁ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) →
    (∀ i n, ∀ᵐ a ∂ν[a₀], Integrable (fun z ↦ lam z ^ n * ‖c₂ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₂ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) →
    ∀ (B : Space → ℝ),
    (∀ᵐ a ∂ν[a₀], ∀ᵐ z ∂joinMainShiftMeasure,
      ‖joinMainShiftCoefficient c₁ castB(b₁) none (a, z)‖ + (1 + lam z / 2) *
        ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ castB(b₁)) (a, z)‖ ≤ B z) →
    (∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ B z * (2 * lam z) ^ n) joinMainShiftMeasure) →
    (∀ n ∈ ({2, 4} : Set ℕ), (∫ z, B z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) →
    ∃ (b : ℕ → ℝ) (T D : ℝ), (∀ i, b₀ i ≤ b i) ∧ 0 ≤ T ∧ a₀ ≤ T ∧
      1 ≤ Real.log (H[h, δ] T)⁻¹ ∧ 0 ≤ D ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
        (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, b i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      ∀ (Ttemporal Ctemporal : ℝ), 0 ≤ Ctemporal →
      let Ccomm := (8 * ∫ ξ, lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖) * D * Ctemporal
      0 ≤ Ccomm ∧
      ∀ a ≥ max T Ttemporal,
        let H := H[h, δ]
        let f := smoothLevelLimit (100 * δ) (δ / 32) A t
        let plus := sourcePlusWeight (sourceActiveLevels _ hB) K
          (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H C_b
        let decode := fun u : L[a] ↦ sourceDecode H f plus u
        let W := sourceTemporalWeightedProfile hB t K (100 * δ) h δ (2 * C_b)
        ∀ (g v : L[a] → ST → ℂ),
        (∀ (r s : ℝ) u w, g (r • u + s • w) =ᵐ[μ[a]] r • g u + s • g w) →
        (∀ (r s : ℝ) u w, v (r • u + s • w) =ᵐ[μ[a]] r • v u + s • v w) →
        (∀ u, joint_hermitian_ae μ[a] (decode u) →
          joint_hermitian_ae μ[a] (g u) ∧ joint_hermitian_ae μ[a] (v u)) →
        (∀ u, MemLp (W 0 (g u)) 2 μ[a] ∧ MemLp (W 1 (v u)) 2 μ[a] ∧
          lpNorm (W 0 (g u)) 2 μ[a] + lpNorm (W 1 (v u)) 2 μ[a] ≤
            Ctemporal * sourceX0 μ[a] H plus (decode u)) →
        ∃ E₁ : L[a] → ST → ℂ,
          (∀ u, Measurable (E₁ u) ∧
            E₁ u =ᵐ[μ[a]] joinLowError χ ρ h δ U₁ U₂ b₁r b₂ (g u) (v u)) ∧
          (∀ u w, E₁ (u + w) =ᵐ[μ[a]] E₁ u + E₁ w) ∧
          (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[μ[a]] r • E₁ u) ∧
          (∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 μ[a]) ∧
          (∀ u, lpNorm (joinedErrorProfile H f (E₁ u)) 2 μ[a] ≤
            (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
              sourceX0 μ[a] H plus (decode u)) ∧
          (∀ u, joint_hermitian_ae μ[a] (decode u) → joint_hermitian_ae μ[a] (E₁ u)) := by
  intro c₁ c₂ b₁ C hC hm₁ hm₂ hfull₁ hfull₂ B hcoeff hmoment hbound
  have hc₁ (i : I₁) : Measurable (c₁ i) := measurable_joinRealCycleDensity _ (hU₁ i) (hb₁r i)
  have hc₂ (i : I₂) : Measurable (c₂ i) := measurable_joinRealCycleDensity _ (hU₂ i) (hb₂ i)
  have hb₁ (i : I₁) : Measurable (b₁ i) := (hb₁r i).const_mul _
  have hs : 0 < 2 * C_b := mul_pos zero_lt_two (zero_lt_one.trans_le hCb)
  obtain ⟨b, ε, hb, hε, D, hD, hmain⟩ :=
    exists_join_main_and_truncation_comparison_bound ρ hρ b₀ hh hh₁ hδ hs hM hN
      c₁ c₂ b₁ hc₁ hc₂ hb₁ C hC hm₁ hm₂ hfull₁ hfull₂ B hcoeff hmoment hbound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hmain
  let Tε (i : ℕ) := -Real.log (ε i / h) / δ
  let b' (i : ℕ) := max 0 (max (b i) (Tε (i + 1)))
  let Tlog := (1 - Real.log h⁻¹) / δ
  let T := max (max (max T₀ a₀) 0) (max Tlog (Tε 0))
  have hTlog : Tlog ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTε : Tε 0 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT₀T : T₀ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hTa : a₀ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT : 0 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hlog {a : ℝ} (ha : T ≤ a) : 1 ≤ Real.log (H[h, δ] a)⁻¹ := by
    have h := (div_le_iff₀ hδ).mp (hTlog.trans ha)
    rw [log_inv_sourceScheduleScale hh]
    linarith only [h]
  let Cχ := 8 * ∫ ξ, lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖
  have hCχ : 0 ≤ Cχ := mul_nonneg (by norm_num)
    (integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) (norm_nonneg _))
  refine ⟨b', T, D, fun i ↦ (hb i).trans ((le_max_left _ _).trans (le_max_right _ _)),
    hT, hTa, hlog le_rfl, hD, ?_⟩
  intro A t K ht hA hB hmono hb' hdelay Ttemporal Ctemporal hCtemporal Ccomm
  refine ⟨mul_nonneg (mul_nonneg hCχ hD) hCtemporal, ?_⟩
  intro a ha' H f plus decode W g v hg hv hreal htemporal
  have ha : T ≤ a := (le_max_left _ _).trans ha'
  let ν := ν[a]
  have htail : ∀ᵐ s ∂ν, a < s := ae_restrict_mem measurableSet_Ioi
  have hlog' : ∀ᵐ s ∂ν, 1 < Real.log (H s)⁻¹ := by
    filter_upwards [htail] with s htime
    have hbase := hlog ha
    rw [log_inv_sourceScheduleScale hh] at hbase
    change 1 < Real.log (H[h, δ] s)⁻¹
    rw [log_inv_sourceScheduleScale hh]
    linarith only [hbase, mul_lt_mul_of_pos_left htime hδ]
  have hH : Measurable H := (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  have hlim : Tendsto A atTop atTop := tendsto_atTop.mpr fun r ↦
    (hB.eventually_ge_atTop r).mono fun i hi ↦ hi.trans (sub_le_self _ (Real.sqrt_nonneg _))
  have hf : Measurable f := (contDiff_smoothLevelLimit (100 * δ) (δ / 32) ht hlim).continuous.measurable
  have hscale : ∀ᵐ s ∂ν, 0 < H s ∧ H s < 1 := hlog'.mono fun s hls ↦ by
    have hp : 0 < H s := mul_pos hh (Real.exp_pos _)
    exact ⟨hp, (one_lt_inv₀ hp).mp
      ((Real.log_pos_iff (inv_pos.mpr hp).le).mp (zero_lt_one.trans hls))⟩
  have hsmall : ∀ᵐ s ∂ν, H s ≤ ε ((sourceActiveLevels _ hB s).card) := by
    filter_upwards [htail] with s htime
    apply sourceScheduleScale_le_of_time_ge hh hδ (hε _).1
    change Tε _ ≤ s
    generalize hn : (sourceActiveLevels _ hB s).card = n
    cases n with
    | zero => exact hTε.trans (ha.trans htime.le)
    | succ i =>
        have hi : i ∈ sourceActiveLevels _ hB s := by
          rw [sourceActiveLevels_eq_range hB hmono s, Finset.mem_range, hn]
          exact Nat.lt_succ_self i
        exact ((le_max_right _ _).trans ((le_max_right _ _).trans (hb' i))).trans
          (mem_sourceActiveLevels.mp hi)
  let w₀ := sourcePlusWeight (sourceActiveLevels _ hB) K (smoothStageIncrement A t δ)
    (fun s ↦ (100 * δ) * s) H (2 * C_b)⁻¹
  have hW₀ (F : ST → ℂ) : W 0 F = fun x ↦ w₀ x • F x := by
    funext x
    simp only [W, sourceTemporalWeightedProfile, pow_zero, mul_one, w₀, sourcePlusWeight,
      thresholdWeightPlus, inv_inv, smoothScheduleWeight, H]
  have hW₁ (F : ST → ℂ) : W 1 F =
      fun x ↦ (w₀ x * (lam x.2 + (H x.1)⁻¹)⁻¹) • F x := by
    funext x
    simp only [W, sourceTemporalWeightedProfile, pow_one, sourceTemporalMultiplier, w₀,
      sourcePlusWeight, thresholdWeightPlus, inv_inv, smoothScheduleWeight, H]
  have hm₁' (i : I₁) : ∀ᵐ s ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (s, z)‖) :=
    (hfull₁ i 2).filter_mono (ae_mono (Measure.restrict_mono
      (Ioi_subset_Ioi (hTa.trans ha)) le_rfl)) |>.mono fun _ hm ↦ hm.1
  have hm₂' (i : I₂) : ∀ᵐ s ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₂ i (s, z)‖) :=
    (hfull₂ i 2).filter_mono (ae_mono (Measure.restrict_mono
      (Ioi_subset_Ioi (hTa.trans ha)) le_rfl)) |>.mono fun _ hm ↦ hm.1
  have htime : ∀ᵐ s ∂ν, 0 ≤ s := htail.mono fun _ hs ↦ (hT.trans ha).trans hs.le
  have hμ : μ[a] = ν.prod volume := tail_prod a
  have hAE {F G : ST → ℂ} : F =ᵐ[μ[a]] G ↔ F =ᵐ[ν.prod volume] G := by rw [hμ]
  have hHerm {F : ST → ℂ} :
      joint_hermitian_ae μ[a] F ↔ joint_hermitian_ae (ν.prod volume) F := by rw [hμ]
  have hMem {F : ST → ℂ} : MemLp F 2 μ[a] ↔ MemLp F 2 (ν.prod volume) := by rw [hμ]
  have hNorm (F : ST → ℂ) : lpNorm F 2 μ[a] = lpNorm F 2 (ν.prod volume) := by rw [hμ]
  have hX (F : ST → ℂ) : sourceX0 μ[a] H plus F = sourceX0 (ν.prod volume) H plus F := by
    rw [hμ]
  have hweights : ∀ u, MemLp (W 0 (g u)) 2 (ν.prod volume) ∧
      MemLp (W 1 (v u)) 2 (ν.prod volume) ∧
      lpNorm (W 0 (g u)) 2 (ν.prod volume) + lpNorm (W 1 (v u)) 2 (ν.prod volume) ≤
        Ctemporal * sourceX0 (ν.prod volume) H plus (decode u) := by
    intro u
    obtain ⟨hm, hd, hb⟩ := htemporal u
    exact ⟨hMem.mp hm, hMem.mp hd, by simpa only [hNorm, hX] using hb⟩
  have hwm : Measurable w₀ := by
    change Measurable (fun x ↦ w₀ x)
    simpa only [w₀, sourcePlusWeight, thresholdWeightPlus, inv_inv, H] using
      (measurable_pos_smooth_schedule_thresholdWeight ht hB K (100 * δ) h δ (2 * C_b)).1
  have hwpos (x : ST) : 0 < w₀ x := by
    simpa only [w₀, sourcePlusWeight, thresholdWeightPlus, inv_inv, H] using
      (measurable_pos_smooth_schedule_thresholdWeight ht hB K (100 * δ) h δ (2 * C_b)).2 x
  let k (x : ST) := w₀ x * (lam x.2 + (H x.1)⁻¹)⁻¹
  have hk : Measurable k :=
    hwm.mul ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).add
      ((hH.comp measurable_fst).inv)).inv
  have hkpos (x : ST) : 0 < k x :=
    mul_pos (hwpos x) (inv_pos.mpr (add_pos (japaneseBracket_pos _)
      (inv_pos.mpr (mul_pos hh (Real.exp_pos _)))))
  have hunweight {F : ST → ℂ} {q : ST → ℝ} (hq : Measurable q) (hp : ∀ x, 0 < q x)
      (hm : MemLp (fun x ↦ q x • F x) 2 (ν.prod volume)) :
      AEStronglyMeasurable F (ν.prod volume) := by
    refine (hq.inv.aestronglyMeasurable.smul hm.aestronglyMeasurable).congr (.of_forall fun x ↦ ?_)
    change (q x)⁻¹ • (q x • F x) = F x
    rw [inv_smul_smul₀ (hp x).ne']
  have hgm (u : L[a]) : AEStronglyMeasurable (g u) (ν.prod volume) :=
    hunweight hwm hwpos (hW₀ (g u) ▸ (hweights u).1)
  have hvm (u : L[a]) : AEStronglyMeasurable (v u) (ν.prod volume) :=
    hunweight hk hkpos (hW₁ (v u) ▸ (hweights u).2.1)
  let G := fun u ↦ (hgm u).mk (g u)
  let V := fun u ↦ (hvm u).mk (v u)
  have hG (u : L[a]) : Measurable (G u) := (hgm u).measurable_mk
  have hV (u : L[a]) : Measurable (V u) := (hvm u).measurable_mk
  have hge (u : L[a]) : g u =ᵐ[ν.prod volume] G u := (hgm u).ae_eq_mk
  have hve (u : L[a]) : v u =ᵐ[ν.prod volume] V u := (hvm u).ae_eq_mk
  have hWe {F F' : ST → ℂ} (j : ℕ) (he : F =ᵐ[ν.prod volume] F') :
      W j F =ᵐ[ν.prod volume] W j F' :=
    he.mono fun x hx ↦ by simp only [W, sourceTemporalWeightedProfile, hx]
  have hU (u : L[a]) := (hweights u).1.ae_eq (hWe 0 (hge u))
  have hDU (u : L[a]) := (hweights u).2.1.ae_eq (hWe 1 (hve u))
  let P := fun u ↦ preError(ρ, h, δ, c₁, c₂, b₁, G u, V u)
  have hP (u : L[a]) :
      MemLp (joinedErrorProfile H f (P u)) 2 (ν.prod volume) ∧
      lpNorm (joinedErrorProfile H f (P u)) 2 (ν.prod volume) ≤
        (D * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
          (lpNorm (W 0 (G u)) 2 (ν.prod volume) + lpNorm (W 1 (V u)) 2 (ν.prod volume)) := by
    have he := hT₀ a (hT₀T.trans ha) A t K (100 * δ) ht hA hB hmono
      (fun i ↦ ((le_max_left _ _).trans (le_max_right _ _)).trans (hb' i))
      hdelay hsmall (hG u) (hV u) (hW₀ (G u) ▸ hU u) (hW₁ (V u) ▸ hDU u)
    simpa only [P, hW₀, hW₁] using he
  have hPm (u : L[a]) := preError_aestronglyMeasurable hH hf hscale (hP u).1
  have hslices (u : L[a]) :
      (∀ᵐ s ∂ν, MemLp (fun ξ ↦ G u (s, ξ)) 2 volume) ∧
      (∀ᵐ s ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • V u (s, ξ)) 2 volume) :=
    ae_joinMain_input_slices_of_schedule hh hδ.le htime (hlog'.mono fun _ hs ↦ hs.le)
      ht hA hB (hG u) (hV u) (hW₀ (G u) ▸ hU u) (hW₁ (V u) ▸ hDU u)
  have htrunc (u : L[a]) := ae_joinTruncationIntegrableAt_of_slices ρ hρ hh hlog'
    hc₁ hc₂ (hG u) (hV u) hm₁' hm₂' (hslices u).1 (hslices u).2
  have hlin (r s : ℝ) (u w : L[a]) :
      P (r • u + s • w) =ᵐ[ν.prod volume] r • P u + s • P w := by
    have hgl := hAE.mp (hg r s u w)
    have hvl := hAE.mp (hv r s u w)
    have hgr : G (r • u + s • w) =ᵐ[ν.prod volume] r • G u + s • G w :=
      (hge (r • u + s • w)).symm.trans
        (hgl.trans (((hge u).fun_comp (r • ·)).add ((hge w).fun_comp (s • ·))))
    have hvr : V (r • u + s • w) =ᵐ[ν.prod volume] r • V u + s • V w :=
      (hve (r • u + s • w)).symm.trans
        (hvl.trans (((hve u).fun_comp (r • ·)).add ((hve w).fun_comp (s • ·))))
    have hmainLin := joinMainCommutator_ae_linear_combination castB(b₁) r s hh
      (hlog'.mono fun _ hs ↦ hs.le) hc₁ hc₂ (hG u) (hV u) (hG w) (hV w) hm₁' hm₂'
      (hslices u).1 (hslices u).2 (hslices w).1 (hslices w).2
    have htruncLin := joinTruncationCommutator_ae_linear_combination ρ h δ c₁ c₂ b₁ r s
      (htrunc u) (htrunc w)
    refine (preError_congr_ae ρ h δ c₁ c₂ b₁ hgr hvr).trans ?_
    filter_upwards [hmainLin, htruncLin] with x hx hy
    simp only [P, Pi.add_apply, Pi.smul_apply] at hx hy ⊢
    rw [hx, hy, smul_add, smul_add]
    abel
  have hPReal (u : L[a]) (hu : joint_hermitian_ae μ[a] (decode u)) :
      joint_hermitian_ae (ν.prod volume) (P u) := by
    obtain ⟨hgr, hvr⟩ := hreal u hu
    have hGReal := (hHerm.mp hgr).congr (hge u)
    have hVReal := (hHerm.mp hvr).congr (hve u)
    have hc₁R (i : I₁) : joint_hermitian_ae (ν.prod volume) (c₁ i) :=
      joint_hermitian_ae_joinRealCycleDensity _ (hU₁ i) (hb₁r i)
    have hc₂R (i : I₂) : joint_hermitian_ae (ν.prod volume) (c₂ i) :=
      joint_hermitian_ae_joinRealCycleDensity _ (hU₂ i) (hb₂ i)
    have hbR (i : I₁) : ∀ᵐ s ∂ν, castB(b₁) i s = conj (castB(b₁) i s) :=
      .of_forall fun _ ↦ (Complex.conj_ofReal _).symm
    exact (joinMainCommutator_hermitian hh (hlog'.mono fun _ hs ↦ hs.le) hc₁ (hG u) hm₁'
      (hslices u).1 hc₁R hc₂R hbR hGReal hVReal).add
      (joinTruncationCommutator_hermitian hρeven hρreal h δ b₁ hc₁R hc₂R hGReal hVReal)
  let E := fun u ↦ joinOuterCutoff χ ((hPm u).mk (P u))
  have hE (u : L[a]) : Measurable (E u) := measurable_cutoff χ (hPm u).measurable_mk
  have hEe (u : L[a]) : joinOuterCutoff χ (P u) =ᵐ[ν.prod volume] E u :=
    joinOuterCutoff_congr_ae χ (hPm u).ae_eq_mk
  have hElinear (r s : ℝ) (u w : L[a]) :
      E (r • u + s • w) =ᵐ[ν.prod volume] r • E u + s • E w :=
    (hEe _).symm.trans ((joinOuterCutoff_congr_ae χ (hlin r s u w)).trans
      ((cutoff_linear_ae χ hH hf hscale r s (hPm u) (hPm w) (hP u).1 (hP w).1).trans
        (((hEe u).fun_comp (r • ·)).add ((hEe w).fun_comp (s • ·)))))
  have hprofile (u : L[a]) := error_profile_congr (H := H) (f := f) (hEe u)
  have hcmp (u : L[a]) :=
    joinOuterCutoff_joinedErrorProfile_bound_of_memLp hH hf hscale χ (hP u).1
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨hE u, ?_⟩
    apply hAE.mpr
    exact (hEe u).symm.trans
      ((joinFullCommutator_congr_ae χ ρ h δ c₁ c₂ b₁ (hge u) (hve u)).symm)
  · intro u w
    apply hAE.mpr
    simpa only [one_smul] using hElinear 1 1 u w
  · intro r u
    apply hAE.mpr
    simpa only [zero_smul, add_zero] using hElinear r 0 u u
  · intro u
    exact hMem.mpr ((hcmp u).2.1.ae_eq (hprofile u))
  · intro u
    rw [hNorm, hX]
    have hUV : lpNorm (W 0 (G u)) 2 (ν.prod volume) + lpNorm (W 1 (V u)) 2 (ν.prod volume) ≤
        Ctemporal * sourceX0 (ν.prod volume) H plus (decode u) := by
      rw [← lpNorm_two_congr (hWe 0 (hge u)), ← lpNorm_two_congr (hWe 1 (hve u))]
      exact (hweights u).2.2
    have hrate : 0 ≤ Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ) :=
      Real.rpow_nonneg (zero_le_one.trans (hlog ha)) _
    calc
      lpNorm (joinedErrorProfile H f (E u)) 2 (ν.prod volume) =
          lpNorm (joinedErrorProfile H f (joinOuterCutoff χ (P u))) 2 (ν.prod volume) :=
        (lpNorm_two_congr (hprofile u)).symm
      _ ≤ Cχ * lpNorm (joinedErrorProfile H f (P u)) 2 (ν.prod volume) := (hcmp u).2.2
      _ ≤ Cχ * ((D * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
          (Ctemporal * sourceX0 (ν.prod volume) H plus (decode u))) :=
        mul_le_mul_of_nonneg_left ((hP u).2.trans
          (mul_le_mul_of_nonneg_left hUV (mul_nonneg hD hrate))) hCχ
      _ = _ := by change _ = (Cχ * D * Ctemporal * _) * _; ring
  · intro u hu
    apply hHerm.mpr
    exact ((hPReal u hu).congr (hPm u).ae_eq_mk).joinOuterCutoff χ hχreal (hPm u).measurable_mk

end NLW
