module

public import NLW.Acoustic.GraphJoinFiniteEquation
public import NLW.Acoustic.GraphFiniteSpatialJets

import NLW.Scalar.JoinGraphErrorBounds
import NLW.Scalar.JoinedErrorWeights

/-! # The regular graph join from corrected branch representatives -/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set FourierTransform
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μ[" a "]" => backwardSourceMeasure a

variable {p : ℕ} {h δ t₀ a₀ R Cb : ℝ}

local notation "scale" => sourceScheduleScale h δ
local notation "bδ" => graphTrialDensityRate p δ
local notation "Ω[" a "," graph "]" => Set.prod (Ioi a) (ball (0 : Space) (@RegularGraphTrial.r h δ t₀ graph))
local notation "V₀[" graph "]" => (fun s ↦ (p : ℝ) * ((@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * scale s))) ^ (p - 1))
local notation "V[" graph "," W "]" => (fun q : ST ↦ W q + scale (Prod.fst q) ^ (-2 : ℤ) * V₀[graph] (Prod.fst q))
local notation "graph₁[" B "," d "," W "]" =>
  (fun i (q : ST) ↦ JoinTemporalCoefficient.coefficient (joinT1JetIndex i) (-bδ) B d W (Prod.fst q) (Prod.snd q))
local notation "graph₂[" B "," d "," W "]" =>
  (fun i (q : ST) ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.coefficient j (-bδ) B d W (Prod.fst q) (Prod.snd q)) i)
local notation "ext₁[" β "," βt "," dInf "," WInf "]" =>
  (fun i ↦ JoinTemporalCoefficient.exteriorConstant (joinT1JetIndex i) (-bδ) β βt dInf WInf)
local notation "ext₂[" β "," βt "," dInf "," WInf "]" =>
  (fun i s ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.exteriorConstant j (-bδ) β βt dInf WInf s) i)
local notation "localized[" g "," U "]" => TemporalFourierCoefficient.applyCutoff (temporalPhysicalCutoffCoefficient (GraphJoinCutoffGeometry.χ₁ g)) U
local notation "error[" g "," B "," d "," W "," β "," βt "," dInf "," WInf "," w "," dw "]" =>
  joinGraphLowError (GraphJoinCutoffGeometry.ψ g) (GraphJoinCutoffGeometry.ρ g) h δ (-bδ) B d (curry W) β βt dInf WInf w dw


private theorem integrable_join_symbol_mul
    {m f : Space → ℂ} {k : ℕ} {D : ℝ} (hm : Measurable m) (hf : Measurable f)
    (hbound : ∀ ξ, ‖m ξ‖ ≤ D * (japaneseBracket ξ ^ (2 + k))⁻¹)
    (hLp : MemLp (fun ξ ↦ (japaneseBracket ξ ^ k)⁻¹ • f ξ) 2 volume) :
    Integrable (fun ξ ↦ m ξ * f ξ) := by
  apply (integrable_fourier_of_memLp_japaneseBracket_sq_weighted ?_).1
  have hbr : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  refine hLp.of_le_mul (c := D) ((hbr.pow_const (2 : ℕ)).smul (hm.mul hf)).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  have hbr_pos := japaneseBracket_pos ξ
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hbr_pos.le _),
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hbr_pos.le _)), norm_mul, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ japaneseBracket ξ ^ 2 * (D * (japaneseBracket ξ ^ (2 + k))⁻¹) :=
      mul_le_mul_of_nonneg_left (hbound ξ) (pow_nonneg hbr_pos.le _)
    _ = D * (japaneseBracket ξ ^ k)⁻¹ := by
      rw [mul_left_comm, pow_add, mul_inv, ← mul_assoc (japaneseBracket ξ ^ 2),
        mul_inv_cancel₀ (pow_ne_zero _ hbr_pos.ne'), one_mul]

private theorem ae_integrable_join_outer_cutoff {a h δ : ℝ}
    (ψ ρ : 𝓢(Space, ℂ)) (hρe : Function.Even ρ) (hρr : ∀ x, (ρ x).im = 0)
    (symbols : JoinWaveTailSymbolBounds ρ h δ a)
    {w dw z dz : ST → ℂ} (hwm : Measurable w) (hdwm : Measurable dw)
    (hzm : Measurable z) (hdzm : Measurable dz)
    (hw : MemLp w 2 (sourceTailMeasure a))
    (hdw : MemLp (fun x : ST ↦ (japaneseBracket x.2)⁻¹ • dw x) 2 (sourceTailMeasure a))
    (hz : MemLp (fun x : ST ↦ japaneseBracket x.2 ^ (3 : ℕ) • z x) 2 (sourceTailMeasure a))
    (hdz : MemLp (fun x : ST ↦ japaneseBracket x.2 ^ (3 : ℕ) • dz x) 2 (sourceTailMeasure a)) :
    ∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w x), (fun x ↦ joinLowSymbol ρ h δ x * dw x),
      (fun x ↦ joinLowSymbolDt ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
      ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun η ↦ 𝓕 (ψ : Space → ℂ) η * u (x.1, x.2 - η)) := by
  have hbr : Measurable (fun x : ST ↦ japaneseBracket x.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hwS := ((memLp_two_prod_iff_slice (μ := ν[a]) (ν := (volume : Measure Space)) hwm).mp hw).1
  have hdwS := ((memLp_two_prod_iff_slice (μ := ν[a]) (ν := (volume : Measure Space)) (hbr.inv.smul hdwm)).mp hdw).1
  have hzS := ((memLp_two_prod_iff_slice (μ := ν[a]) (ν := (volume : Measure Space)) ((hbr.pow_const (3 : ℕ)).smul hzm)).mp hz).1
  have hdzS := ((memLp_two_prod_iff_slice (μ := ν[a]) (ν := (volume : Measure Space)) ((hbr.pow_const (3 : ℕ)).smul hdzm)).mp hdz).1
  obtain ⟨Dp, _, hp₃⟩ := symbols.localized_bound 3
  obtain ⟨Dq, _, hq₂⟩ := symbols.localized_bound 2
  obtain ⟨Dt, _, ht₂⟩ := symbols.localized_dt_bound 2
  have hslice : ∀ᵐ s ∂ν[a], ∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w x),
      (fun x ↦ joinLowSymbol ρ h δ x * dw x), (fun x ↦ joinLowSymbolDt ρ h δ x * w x),
      z, dz} : Set (ST → ℂ)), Integrable (fun ξ ↦ u (s, ξ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hwS, hdwS, hzS, hdzS]
      with s (hs : s ∈ Ioi a) hws hdws hzs hdzs
    have hp (ξ : Space) : joinLowSymbol ρ h δ (s, ξ) =
        ((joinSymbol h δ (s, ξ) + (joinError ρ h δ s ξ).re : ℝ) : ℂ) := by
      rw [joinLowSymbol, Complex.ofReal_add, ofReal_re_joinError hρe hρr]
    have ht (ξ : Space) : joinLowSymbolDt ρ h δ (s, ξ) =
        ((symbols.cutoffDt (s, ξ) + symbols.errorDt (s, ξ) : ℝ) : ℂ) := by
      have hr := ofReal_re_iteratedDeriv_joinError (h := h) (δ := δ) (a := s) hρe hρr 1 ξ
      simp only [iteratedDeriv_one] at hr
      rw [joinLowSymbolDt, Complex.ofReal_add, symbols.cutoffDt_eq (s, ξ) hs,
        symbols.errorDt_eq (s, ξ) hs, hr]
    have harg : Measurable (fun ξ : Space ↦ (s, ξ)) := measurable_const.prodMk measurable_id
    have hpM : Measurable (fun ξ ↦ joinLowSymbol ρ h δ (s, ξ)) := by
      simp_rw [hp]
      exact Complex.continuous_ofReal.measurable.comp
        (((measurable_joinSymbol h δ).add
          (Complex.continuous_re.measurable.comp (measurable_joinError ρ h δ))).comp harg)
    have htM : Measurable (fun ξ ↦ joinLowSymbolDt ρ h δ (s, ξ)) := by
      simp_rw [ht]
      exact Complex.continuous_ofReal.measurable.comp
        ((symbols.measurable_cutoffDt.add symbols.measurable_errorDt).comp harg)
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · apply integrable_join_symbol_mul (k := 0) (D := Dq * sourceScheduleScale h δ s ^ (-(5 * (2 : ℝ)))) hpM (hwm.comp harg) ?_
        (by simp only [pow_zero, inv_one, one_smul, Function.comp_apply]; exact hws)
      intro ξ
      rw [hp, Complex.norm_real]
      exact hq₂ (s, ξ) hs
    · apply integrable_join_symbol_mul (k := 1) (D := Dp * sourceScheduleScale h δ s ^ (-(5 * (3 : ℝ)))) hpM (hdwm.comp harg) ?_
        (by simp only [pow_one, Function.comp_apply]; exact hdws)
      intro ξ
      rw [hp, Complex.norm_real]
      exact hp₃ (s, ξ) hs
    · apply integrable_join_symbol_mul (k := 0) (D := Dt * sourceScheduleScale h δ s ^ (-(5 * (2 : ℝ)))) htM (hwm.comp harg) ?_
        (by simp only [pow_zero, inv_one, one_smul, Function.comp_apply]; exact hws)
      intro ξ
      rw [ht, Complex.norm_real]
      exact ht₂ (s, ξ) hs
    · exact integrable_fourier_of_memLp_japaneseBracket_cube_weighted
        (by simp only [zpow_ofNat]; exact hzs)
    · exact integrable_fourier_of_memLp_japaneseBracket_cube_weighted
        (by simp only [zpow_ofNat]; exact hdzs)
  intro u hu
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure a) ν[a] :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae hslice] with x hx
  let kernel : 𝓢(Space, ℂ) := 𝓕 ψ
  rw [← SchwartzMap.fourier_coe]
  exact ((hx u hu).comp_sub_left x.2).bdd_mul kernel.continuous.aestronglyMeasurable
    (ae_of_all _ (kernel.norm_le_seminorm ℝ))

/-- On the delayed tails the corrected branches give a regular graph join
with the original selection, source, and branch representatives. The
finite spatial Fourier slices of that selection are available at orders two
and one. The weak equation uses the finite weak spatial partials, and the
backward gain uses the physical graph inverse at the corrected source.
The branch estimates give absolute convergence of the cutoff convolutions. -/
theorem RegularGraphTrial.exists_join_of_finite_branches
    (graph : RegularGraphTrial h δ t₀) (g : GraphJoinCutoffGeometry R)
    (b₀ : ℕ → ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ Cb)
    (hr : graph.r ≤ g.r₁) (hp : 1 < p)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W₀ : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    {K₀ : Set Space} (hK : IsCompact K₀) (hH : ∀ s ∈ Ioi a₀, scale s ∈ Ioc (0 : ℝ) 1)
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hWInf : Measurable WInf)
    (hBj : ∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 2 (fun s x ↦ B (s, x) i) (β i))
    (hBtj : ∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 1
      (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) (βt i))
    (hdj : ∀ i j, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 1
      (fun s x ↦ d i j (s, x)) (dInf i j))
    (hWj : JoinCoefficientJetBounds K₀ (Ioi a₀) scale 0 (curry W₀) WInf)
    {R₂ : ℝ} (hR : g.r + graph.r < R₂)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[B,d,curry W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[B,d,curry W₀] i q : ℂ)))
    (hV : ContDiff ℝ ∞ (fun s ↦ scale s ^ (-2 : ℤ) * V₀[graph] s))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ)
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    {Kphys : Set Space} (hKphys : IsCompact Kphys)
    (hB_out : ∀ s x, x ∉ Kphys → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ Kphys → d i j (s, x) = dbase i j s)
    {M ell : ℝ}
    (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ t ∈ Ioi a₀, ∀ i, ‖Bbase t i‖ ≤ M)
    (hgc : ∀ t ∈ Ioi a₀, ∀ i j, ‖dbase i j t‖ ≤ M ∧ ‖deriv (dbase i j) t‖ ≤ M)
    (hβjet : ∀ t ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ M)
    (hgjet : ∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤ M)
    (hgdjet : ∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (t, y) (1, 0) - deriv (dbase i j) t) x‖ ≤ M)
    (helliptic : ∀ t ∈ Ioi a₀, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (t, x) * (z i * z j))
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ t ∈ Ioi a₀, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤
        Jβ n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (hggrow : ∀ t ∈ Ioi a₀, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤
        Jg n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2)) :
    ∃ (delay : ℕ → ℝ) (T : ℝ), (∀ i, b₀ i ≤ delay i) ∧ 0 ≤ T ∧ a₀ ≤ T ∧
      1 ≤ Real.log (scale T)⁻¹ ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (_hAn : ∀ i, 0 ≤ A i)
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
    Monotone (fun i ↦ A i - Real.sqrt (A i)) →
    (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
    (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
    ∀ {a : ℝ}, T ≤ a → ∀ (_ht₀ : t₀ ≤ a) (ha : 0 ≤ a) (hlog : Real.log h / δ < a)
    (hA : Tendsto A atTop atTop),
    let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
    let Δ := smoothStageIncrement A t δ
    let plus := sourcePlusWeight levels K Δ (fun s ↦ 100 * δ * s) scale Cb
    let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
    let weighted := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb)
    let backWeight := backwardWaveWeight h δ (100 * δ) A t
    ∀ (sel : GraphRegularSelection h δ Cb t₀ levels K Δ)
    (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (Ghigh : L[a] →L[ℝ] (L[a] × L[a]))
    (_hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := 100 * δ) bδ hB hd hh hδ ht hA hlog z,
        (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
          backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
      (fun y ↦ Ghigh y).graph)
    (_hRcorr : ∀ f : L[a], joint_hermitian_ae μ[a] f → joint_hermitian_ae μ[a] (Rcorr f))
    {D₀ D₁ : ℝ} (_hD₀ : 0 ≤ D₀) (_hD₁ : 0 ≤ D₁)
    (_hcoeff : JoinWavePotentialBounds (tsupport (fun x : Space ↦ (g.ψ x).re)) a D₀ D₁
      (fun x ↦ ((g.ψ x).re : ℂ)) (fun s _ ↦ (V₀[graph] s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (_hDrift : ∀ i, EqOn (fun x ↦ B x i) (graphTrialDrift graph.ψ i) Ω[a,graph])
    (_hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix graph.ψ i j) Ω[a,graph])
    (_hWplateau : EqOn W₀ (graphTrialPotential p graph.ψ graph.V scale
      (fun s ↦ graph.P (1 / (δ * scale s)))) Ω[a,graph])
    (S : E[a] →L[ℝ] E[a])
    (_hS : ∀ f : E[a], S (jointConjReflection ν[a] f) = jointConjReflection ν[a] (S f))
    (_hPair : ∀ (test : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) R₂)) f,
      let adj := weightedLevelWaveAdjoint (Ioi a ×ˢ ball (0 : Space) R₂)
        (V := V[graph,W₀]) hB (contDiff_backwardHalfDivergenceShift hB (-bδ)) hd
      let l := fun q ↦ ((minus q)⁻¹ • S f q) * conj (weightedLevelTestFourier (adj test) q)
      let r := fun q ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus q • f q) *
        conj (weightedLevelTestFourier (test : ST → ℝ) q)
      Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
        (∫ q, (l q).re ∂sourceTailMeasure a) = ∫ q, (r q).re ∂sourceTailMeasure a)
    (_hjets : ∀ T ⊆ Ioi a, IsCompact T → ∀ j : JoinTemporalCoefficient,
      JoinCoefficientJetBounds K₀ T scale 0 (j.coefficient (-bδ) B d (curry W₀))
        (j.exteriorConstant (-bδ) β βt dInf WInf))
    (_hb₁ : ∀ i, ContinuousOn (ext₁[β,βt,dInf,WInf] i) (Ioi a))
    (_hb₂ : ∀ i, ContinuousOn (ext₂[β,βt,dInf,WInf] i) (Ioi a))
    (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)
    (_hP : ∀ s ∈ Ioi a, ∀ i, (P i s).physical = fun x ↦ (B (s, x) i : ℂ))
    (_hPt : ∀ s ∈ Ioi a, ∀ i,
      (Pt i s).physical = fun x ↦ ((fderiv ℝ B (s, x) (1, 0)) i : ℂ))
    (_hD : ∀ s ∈ Ioi a, ∀ i j, (D i j s).physical = fun x ↦ (d j i (s, x) : ℂ))
    (_hQ : ∀ s ∈ Ioi a, (Q s).physical = fun x ↦ (W₀ (s, x) : ℂ))
    (F : E[a]) (_hF : joint_hermitian_ae (sourceTailMeasure a) F)
    (symbols : JoinWaveTailSymbolBounds g.ρ h δ a)
    (velocity : E[a] → ST → ℂ) (q dq : ℝ → L²),
    let χ := fun x : Space ↦ (g.ψ x).re
    let u := Rcorr ((graphJoinSourceEquiv a).symm F)
    let F' := graphJoinSourceEquiv a u
    let z := backwardDecode backWeight 0 (Ghigh (Qhigh u)).1
    let dz := backwardDecode backWeight 1 (Ghigh (Qhigh u)).2
    let f' := weightedTemporalJoinSourceEncode (K := K) (C_b := Cb) hs ht hh hh₁ hδ ha F'
    let w := localized[g,fun x ↦ (minus x)⁻¹ • S f' x]
    let dw := velocity f'
    let comm := error[g,B,d,W₀,β,βt,dInf,WInf,w,dw]
    let pre := graphJoinUncutPair g.ρ h δ w dw z dz
    let v := fun s ↦ 𝓕 (joinWavePhysicalCoefficient scale χ V₀[graph] W₀ s)
    Measurable w → Measurable dw →
    (∀ᵐ s ∂ν[a], q s =ᵐ[volume] fun ξ ↦ w (s, ξ)) →
    (∀ᵐ s ∂ν[a], dq s =ᵐ[volume] fun ξ ↦ temporalHnegTwoProfile dw (s, ξ)) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ s, deriv φ s • backwardBesselLower 2 (q s)) = -(∫ s, φ s • dq s)) →
    MemLp (weighted 0 w) 2 (sourceTailMeasure a) →
    MemLp (weighted 1 dw) 2 (sourceTailMeasure a) →
    (∀ src : L[a], Qhigh src =ᵐ[backwardSourceMeasure a] backwardEncode backWeight 1
      (joinBackwardSource g.ρ h δ (sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus src))) →
    (let decodeBack := sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus
      let E := joinWavePotential scale (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀[graph] s : ℂ))
        (fun s x ↦ (W₀ (s, x) : ℂ)) z
      decodeBack u =ᵐ[backwardSourceMeasure a] decodeBack ((graphJoinSourceEquiv a).symm F) - (comm + E)) →
    (uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.1) →
    (uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.2) →
    ∃ join : RegularGraphJoin p h δ Cb t₀ levels K Δ graph sel (100 * δ) A t a F
        (terminalGraphCutoff_of_joinWaveSymbols g.ψ hh symbols) v,
      join.correctedSource = F' ∧ join.w = w ∧ join.dw = dw ∧
      join.z = z ∧ join.dz = dz ∧ join.comm = comm ∧
      (∀ j : List (Fin 3), j.length ≤ 2 →
        (∀ᵐ s ∂ν[a], Integrable (spatialFourierWord j (sel.q a F s))) ∧
        MemLp (fun s ↦ ∫ ξ, ‖spatialFourierWord j (sel.q a F s) ξ‖) 2 ν[a]) ∧
      (∀ j : List (Fin 3), j.length ≤ 1 →
        (∀ᵐ s ∂ν[a], Integrable (spatialFourierWord j (sel.q' a F s))) ∧
        MemLp (fun s ↦ ∫ ξ, ‖spatialFourierWord j (sel.q' a F s) ξ‖) 2 ν[a]) := by
  obtain ⟨delay, T, hdelay, hT, hTa, hTlog, heq⟩ :=
    graph.exists_weak_graph_equation_of_finite_branches g b₀ hh hh₁ hδ hCb hr hp
      hB hd hW₀ hsym β βt dInf WInf hK hH hβ hβt hdInf hWInf hBj hBtj hdj hWj hR hs₁ hs₂ hV
  let T' := max T ((8 * Cb - Real.log h⁻¹) / δ)
  have hTT' : T ≤ T' := le_max_left _ _
  have hlog_mono : Monotone (fun s ↦ Real.log (scale s)⁻¹) := by
    intro s t hst
    simp only [log_inv_sourceScheduleScale hh]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hst hδ.le) _
  refine ⟨delay, T', hdelay, hT.trans hTT', hTa.trans hTT', hTlog.trans (hlog_mono hTT'), ?_⟩
  intro A t K ht hAn hs hmono hstage hKdelay a haT ht₀ ha hlog hA
    levels Δ plus minus weighted backWeight sel Rcorr Qhigh Ghigh
    hgraph hRcorr D₀ D₁ hD₀ hD₁ hcoeff hDrift hMatrix hWplateau S hS hPair hjets hb₁ hb₂
    P Pt D Q hP hPt hD hQ F hF symbols velocity q dq χ u F' z dz f' w dw comm pre v
    hwm hdwm hq hdq htime hw hdw hQhigh hNeumann hsel hsel'
  have haT' := hTT'.trans haT
  have hweak := heq A t K ht hAn hs hmono hstage hKdelay haT' ht₀ ha hlog hA
    sel Rcorr Qhigh Ghigh hgraph hRcorr hD₀ hD₁ hcoeff hDrift hMatrix hWplateau
    S hS hPair hjets hb₁ hb₂ P Pt D Q hP hPt hD hQ F hF velocity q dq
    hwm hdwm hq hdq htime hw hdw hQhigh hNeumann hsel hsel'
  have hcap i s (hi : A i - Real.sqrt (A i) ≤ s) :
      K i ≤ Real.log (scale s)⁻¹ ^ (1 / 16 : ℝ) := by
    have hpow : K i ^ 16 ≤ Real.log (scale s)⁻¹ := by
      have hstage' := (div_le_iff₀ hδ).mp ((hKdelay i).trans hi)
      rw [log_inv_sourceScheduleScale hh, mul_comm δ s]
      exact sub_le_iff_le_add.mp hstage'
    have hnonneg : 0 ≤ K i ^ 16 := Even.pow_nonneg (by decide : Even (16 : ℕ)) _
    by_cases hKi : 0 ≤ K i
    · calc
        K i = (K i ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
          simpa only [one_div, Nat.cast_ofNat] using
            (Real.pow_rpow_inv_natCast hKi (by decide : (16 : ℕ) ≠ 0)).symm
        _ ≤ _ := Real.rpow_le_rpow hnonneg hpow (by positivity)
    · exact (le_of_not_ge hKi).trans (Real.rpow_nonneg (hnonneg.trans hpow) _)
  obtain ⟨hw₂, hhigh, hdwloc⟩ :=
    graphJoin_low_integrability hs ht hh hδ ha (zero_le_one.trans hCb) hcap hwm hdwm hw hdw
  have hW (j : ℤ) : Measurable (backWeight j) := measurable_backwardWaveWeight ht hA j
  have hmeas (j : ℤ) (f : L[a]) : Measurable (backwardDecode backWeight j f) :=
    (measurable_backwardTotalWeight (loss := j) fun i _ ↦ hW i.2).inv.smul
      (Lp.stronglyMeasurable f).measurable
  have hzM : Measurable z := hmeas 0 _
  have hdzM : Measurable dz := hmeas 1 _
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure
    (γ := 100 * δ) (A := A) (t := t) hh hδ hlog
  obtain ⟨hz₄, hdz₄, _⟩ :=
    backwardDecode_d4_memLp_and_lpNorm_le (fun i _ ↦ hW i.2) hpos (Ghigh (Qhigh u))
  have htail {g : ST → ℂ} (hg : MemLp g 2 μ[a]) : MemLp g 2 (sourceTailMeasure a) :=
    (backwardSourceMeasure_eq_sourceTailMeasure a) ▸ hg
  have hχc : HasCompactSupport χ := g.outer_compact.comp_left Complex.zero_re
  have hcorrect := graphJoin_corrected_forcing_ae hs hh hδ ht hA hlog hχc hD₀ hD₁ hcoeff
    F u hzM hz₄ hNeumann
  have hlogC : 8 * Cb ≤ Real.log (scale a)⁻¹ := by
    have hb : (8 * Cb - Real.log h⁻¹) / δ ≤ a := (le_max_right _ _).trans haT
    have hb' := (div_le_iff₀ hδ).mp hb
    rw [log_inv_sourceScheduleScale hh, mul_comm δ a]
    exact sub_le_iff_le_add.mp hb'
  have hcomm := joinGraphLowError_representative_tail_decay (b := -bδ)
    hh hh₁ hδ (zero_le_one.trans hCb) ha (hTa.trans haT') (hTlog.trans (hlog_mono haT'))
    hlogC hH hs ht hAn hKdelay g.ψ g.ρ g.kernel_plateau g.kernel_even g.kernel_real g.outer_compact
    hK hB hd (by rwa [uncurry_curry]) hβ hβt hdInf hWInf hBj hBtj hdj hWj hwm hdwm hw hdw
    (EventuallyEq.rfl : comm =ᵐ[sourceTailMeasure a] _)
  have hgain := terminalGraphCutoff_backward_gain_of_physical_jets hB hd Bbase dbase hBbase hdbase
    hKphys hB_out hd_out hh hδ ht hA (hTa.trans haT') hlog bδ hM hell hβc hgc hβjet hgjet hgdjet
    hsym helliptic hJβ hJg hβgrow hggrow g.ψ g.ρ g.kernel_even g.kernel_real symbols plus Qhigh Ghigh
    hgraph hQhigh hs F' u (graphJoinSourceEquiv_apply_ae u).symm
  have hlate : ∀ s ∈ Ioi a, 1 ≤ Real.log (scale s)⁻¹ := by
    intro s hs'
    exact hTlog.trans (hlog_mono (haT'.trans (mem_Ioi.mp hs').le))
  have ⟨hz₃, hdz₃⟩ :=
    graphJoin_backward_order_three hs hAn hh ht hδ ha hlate hzM hdzM hz₄ hdz₄
  have hdw₁ := memLp_join_localized_velocity hs ht hh hδ.le ha hdwm hdw
  have hint := ae_integrable_join_outer_cutoff g.ψ g.ρ g.kernel_even g.kernel_real
    symbols hwm hdwm hzM hdzM hw₂ hdw₁ (htail hz₃) (htail hdz₃)
  obtain ⟨hfield, hvelocity⟩ :=
    graphJoin_cutoff_representations hh g.ψ g.ρ g.kernel_even g.kernel_real symbols w dw z dz hint
  have hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels s, 0 ≤ Δ i s :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun s (hs' : s ∈ Ioi a) i hi ↦
      (smooth_schedule_active_bounds ht hAn hs hh hh₁ hδ (ha.trans hs'.le) hKdelay i hi).1
  refine ⟨{
    correctedSource := F'
    w := w
    dw := dw
    z := z
    dz := dz
    comm := comm
    measurable_w := hwm
    measurable_dw := hdwm
    measurable_z := hzM
    measurable_dz := hdzM
    memLp_w := hw₂
    high_w := hhigh
    local_dw := hdwloc
    weighted_z := htail hz₄
    weighted_dz := htail hdz₄
    commutator_decay := fun n _ ↦ hcomm n
    corrected_forcing := hcorrect
    backward_gain := hgain
    field_rep := hsel.trans hfield
    derivative_rep := hsel'.trans hvelocity
    weak_graph_equation := hweak },
    rfl, rfl, rfl, rfl, rfl, rfl, sel.graphJoin_finite_fourier_slices ht₀ hh hh₁ hδ.le ha hΔ F⟩

end NLW
