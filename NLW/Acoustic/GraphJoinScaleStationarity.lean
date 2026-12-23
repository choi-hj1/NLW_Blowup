module

public import NLW.Acoustic.GraphJoinScaleFaceTubes
public import NLW.Acoustic.GraphJoinLocalizedBalance
public import NLW.Acoustic.GraphJoinFailureSequence

/-! # Localized weak stationarity on the finite-scale face

Sections 8.9 and 8.11. The ray-tube constructor `graphJoinScaleFaceTube_of_path_geometry` requires
`hstat`, the localized weak stationarity of the sign measures `(p.restrict D).map eP` and
`(m.restrict D).map eM` along the lifted scale-face control field `graphJoinScaleFaceField`.

This module supplies `hstat` from three ingredients:

* smooth localization in carrier coordinates: multiplying a test `f` by a smooth
  cutoff `χ` adds the cutoff flux `f * fderiv ℝ χ _ v` to the transport of the
  localized test `χ * f` (`graph_join_smooth_localization_pointwise`,
  `integral_graph_join_pair_smooth_localization`,
  `integral_graph_join_pair_localized_of_cutoff_flux`);
* the summed weak-stationarity transfer
  `graph_join_summed_weak_stationarity_of_logBand_comparison` fed with the five
  physical rows `V + drift + root + rapid + lower = 0` (`edge + top + defect =
  lower`), yielding `graphJoinScaleFace_weak_stationarity_of_logBand_comparison`
  and its specialization to `GraphJoinFailureSequence`;
* `graphJoinScaleFaceTube_of_row_limits`, which calls
  `graphJoinScaleFaceTube_of_path_geometry` and discharges its `hstat`
  assumption from the row limits.

The only analytical hypotheses that remain are the limits of the individual
rows, the comparison between the radian pairings and the principal/drift/root
rows, and (in the smooth-localization route) the vanishing of the cutoff flux.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology NNReal InnerProductSpace ComplexConjugate

namespace NLW

local notation "FT" => ℝ × Space
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

section SmoothLocalization

/-- Pointwise product rule for smooth localization of a scalar transport
expression: multiplying a test `f` by a smooth cutoff `χ` adds the flux term
`f x * fderiv ℝ χ x (v x)` to produce the transport of the localized test
`χ * f`. -/
theorem graph_join_smooth_localization_pointwise {d : ℕ}
    {v : (Fin d → ℝ) → (Fin d → ℝ)} {c f χ : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ) (x : Fin d → ℝ) :
    χ x * (fderiv ℝ f x (v x) + c x * f x) + f x * fderiv ℝ χ x (v x) =
      fderiv ℝ (χ * f) x (v x) + c x * (χ x * f x) := by
  have hD := ((hχ.differentiable (by simp) x).hasFDerivAt.mul
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hD]
  change χ x * (fderiv ℝ f x (v x) + c x * f x) + f x * fderiv ℝ χ x (v x) =
    χ x * fderiv ℝ f x (v x) + f x * fderiv ℝ χ x (v x) + c x * (χ x * f x)
  ring

/-- Smooth localization of a summed transport identity on a pair of measures:
the localized bulk sum equals the negative sum of the cutoff fluxes. -/
theorem integral_graph_join_pair_smooth_localization {d : ℕ}
    {νP νM : Measure (Fin d → ℝ)}
    {vP vM : (Fin d → ℝ) → (Fin d → ℝ)}
    {cP cM f χ : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (hstat : ∀ g : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (vP x) + cP x * g x ∂νP) +
      (∫ x, fderiv ℝ g x (vM x) + cM x * g x ∂νM) = 0)
    (hbulkP : Integrable (fun x ↦ χ x * (fderiv ℝ f x (vP x) + cP x * f x)) νP)
    (hbulkM : Integrable (fun x ↦ χ x * (fderiv ℝ f x (vM x) + cM x * f x)) νM)
    (hfluxP : Integrable (fun x ↦ f x * fderiv ℝ χ x (vP x)) νP)
    (hfluxM : Integrable (fun x ↦ f x * fderiv ℝ χ x (vM x)) νM) :
    (∫ x, χ x * (fderiv ℝ f x (vP x) + cP x * f x) ∂νP) +
      (∫ x, χ x * (fderiv ℝ f x (vM x) + cM x * f x) ∂νM) =
      -((∫ x, f x * fderiv ℝ χ x (vP x) ∂νP) +
        (∫ x, f x * fderiv ℝ χ x (vM x) ∂νM)) := by
  apply eq_neg_of_add_eq_zero_left
  have hP : (∫ x, χ x * (fderiv ℝ f x (vP x) + cP x * f x) ∂νP) +
      (∫ x, f x * fderiv ℝ χ x (vP x) ∂νP) =
      ∫ x, fderiv ℝ (χ * f) x (vP x) + cP x * (χ x * f x) ∂νP := by
    rw [← integral_add hbulkP hfluxP]
    exact integral_congr_ae (.of_forall (graph_join_smooth_localization_pointwise hf hχ))
  have hM : (∫ x, χ x * (fderiv ℝ f x (vM x) + cM x * f x) ∂νM) +
      (∫ x, f x * fderiv ℝ χ x (vM x) ∂νM) =
      ∫ x, fderiv ℝ (χ * f) x (vM x) + cM x * (χ x * f x) ∂νM := by
    rw [← integral_add hbulkM hfluxM]
    exact integral_congr_ae (.of_forall (graph_join_smooth_localization_pointwise hf hχ))
  have hsum := hstat (χ * f) (hχ.mul hf)
  simp only [Pi.mul_apply] at hsum
  linarith only [hP, hM, hsum]

/-- Localization of a global summed weak stationarity on `Carrier outer` to a
measurable region `D` via smooth cutoffs `χ J` converging a.e. to
`D.indicator 1` in carrier coordinates. If the combined cutoff flux tends to
zero, the localized pushforwards satisfy weak stationarity. -/
theorem integral_graph_join_pair_localized_of_cutoff_flux {outer : ℝ}
    {p m : Measure ↥(Carrier outer)} {d : ℕ}
    {D : Set ↥(Carrier outer)} (hD : MeasurableSet D)
    {eP eM : ↥(Carrier outer) → Fin d → ℝ}
    (heP : Measurable eP) (heM : Measurable eM)
    {A : (Fin d → ℝ) → ℝ →ᵃ[ℝ] ((Fin d → ℝ) × ℝ)}
    {uP uM : (Fin d → ℝ) → ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {χ : ℕ → (Fin d → ℝ) → ℝ} (hχ : ∀ J, ContDiff ℝ ∞ (χ J))
    (hstat : ∀ g : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (A x (uP x)).1 + (A x (uP x)).2 * g x ∂p.map eP) +
      (∫ x, fderiv ℝ g x (A x (uM x)).1 + (A x (uM x)).2 * g x ∂m.map eM) = 0)
    (hχ₁ : ∀ J x, ‖χ J x‖ ≤ 1)
    (hχP : ∀ᵐ x ∂p, Tendsto (fun J ↦ χ J (eP x)) atTop (𝓝 (D.indicator (fun _ ↦ (1 : ℝ)) x)))
    (hχM : ∀ᵐ x ∂m, Tendsto (fun J ↦ χ J (eM x)) atTop (𝓝 (D.indicator (fun _ ↦ (1 : ℝ)) x)))
    (hbulkP : Integrable (fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x) (p.map eP))
    (hbulkM : Integrable (fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x) (m.map eM))
    (hfluxP : ∀ J, Integrable (fun x ↦ f x * fderiv ℝ (χ J) x (A x (uP x)).1) (p.map eP))
    (hfluxM : ∀ J, Integrable (fun x ↦ f x * fderiv ℝ (χ J) x (A x (uM x)).1) (m.map eM))
    (hflux_zero : Tendsto (fun J ↦
      (∫ x, f x * fderiv ℝ (χ J) x (A x (uP x)).1 ∂p.map eP) +
      (∫ x, f x * fderiv ℝ (χ J) x (A x (uM x)).1 ∂m.map eM)) atTop (𝓝 0)) :
    (∫ x, fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x ∂(p.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x ∂(m.restrict D).map eM) = 0 := by
  let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
  let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
  have hFP_int : Integrable (FP ∘ eP) p :=
    (integrable_map_measure hbulkP.aestronglyMeasurable heP.aemeasurable).mp hbulkP
  have hFM_int : Integrable (FM ∘ eM) m :=
    (integrable_map_measure hbulkM.aestronglyMeasurable heM.aemeasurable).mp hbulkM
  have hFP_sub_m (J : ℕ) : AEStronglyMeasurable (fun x ↦ χ J x * FP x) (p.map eP) :=
    (hχ J).continuous.aestronglyMeasurable.mul hbulkP.aestronglyMeasurable
  have hFM_sub_m (J : ℕ) : AEStronglyMeasurable (fun x ↦ χ J x * FM x) (m.map eM) :=
    (hχ J).continuous.aestronglyMeasurable.mul hbulkM.aestronglyMeasurable
  have hFP_sub_int (J : ℕ) : Integrable (fun x ↦ χ J x * FP x) (p.map eP) :=
    hbulkP.norm.mono' (hFP_sub_m J) (.of_forall fun x ↦ by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ₁ J x) (norm_nonneg (FP x)))
  have hFM_sub_int (J : ℕ) : Integrable (fun x ↦ χ J x * FM x) (m.map eM) :=
    hbulkM.norm.mono' (hFM_sub_m J) (.of_forall fun x ↦ by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ₁ J x) (norm_nonneg (FM x)))
  have hlimP : Tendsto (fun J ↦ ∫ x, χ J (eP x) * FP (eP x) ∂p) atTop
      (𝓝 (∫ x, D.indicator (FP ∘ eP) x ∂p)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖FP (eP x)‖)
      (fun J ↦ ((hχ J).continuous.measurable.comp heP).aestronglyMeasurable.mul
        hFP_int.aestronglyMeasurable)
      hFP_int.norm
      (fun J ↦ .of_forall fun x ↦ by
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ₁ J (eP x)) (norm_nonneg _))
      ?_
    filter_upwards [hχP] with x hx
    have heq : D.indicator (FP ∘ eP) x = D.indicator (fun _ ↦ (1 : ℝ)) x * FP (eP x) := by
      by_cases hxD : x ∈ D <;> simp [hxD]
    rw [heq]
    exact hx.mul_const (FP (eP x))
  have hlimM : Tendsto (fun J ↦ ∫ x, χ J (eM x) * FM (eM x) ∂m) atTop
      (𝓝 (∫ x, D.indicator (FM ∘ eM) x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖FM (eM x)‖)
      (fun J ↦ ((hχ J).continuous.measurable.comp heM).aestronglyMeasurable.mul
        hFM_int.aestronglyMeasurable)
      hFM_int.norm
      (fun J ↦ .of_forall fun x ↦ by
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ₁ J (eM x)) (norm_nonneg _))
      ?_
    filter_upwards [hχM] with x hx
    have heq : D.indicator (FM ∘ eM) x = D.indicator (fun _ ↦ (1 : ℝ)) x * FM (eM x) := by
      by_cases hxD : x ∈ D <;> simp [hxD]
    rw [heq]
    exact hx.mul_const (FM (eM x))
  have hlim_sum : Tendsto (fun J ↦
      (∫ x, χ J x * FP x ∂p.map eP) + (∫ x, χ J x * FM x ∂m.map eM)) atTop
      (𝓝 ((∫ x, FP x ∂(p.restrict D).map eP) + (∫ x, FM x ∂(m.restrict D).map eM))) := by
    have hP_eq : ∫ x, D.indicator (FP ∘ eP) x ∂p = ∫ x, FP x ∂(p.restrict D).map eP := by
      rw [integral_indicator hD,
        integral_map heP.aemeasurable
          (hbulkP.aestronglyMeasurable.mono_measure (Measure.map_mono Measure.restrict_le_self heP))]
      rfl
    have hM_eq : ∫ x, D.indicator (FM ∘ eM) x ∂m = ∫ x, FM x ∂(m.restrict D).map eM := by
      rw [integral_indicator hD,
        integral_map heM.aemeasurable
          (hbulkM.aestronglyMeasurable.mono_measure (Measure.map_mono Measure.restrict_le_self heM))]
      rfl
    rw [← hP_eq, ← hM_eq]
    refine (hlimP.add hlimM).congr fun J ↦ ?_
    rw [integral_map heP.aemeasurable (hFP_sub_m J),
      integral_map heM.aemeasurable (hFM_sub_m J)]
  have hneg_sum : Tendsto (fun J ↦
      (∫ x, χ J x * FP x ∂p.map eP) + (∫ x, χ J x * FM x ∂m.map eM)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun J ↦ -((∫ x, f x * fderiv ℝ (χ J) x (A x (uP x)).1 ∂p.map eP) +
        (∫ x, f x * fderiv ℝ (χ J) x (A x (uM x)).1 ∂m.map eM))) atTop (𝓝 0) := by
      simpa only [neg_zero] using hflux_zero.neg
    refine h0.congr fun J ↦ ?_
    exact (integral_graph_join_pair_smooth_localization hf (hχ J) hstat
      (hFP_sub_int J) (hFM_sub_int J) (hfluxP J) (hfluxM J)).symm
  exact tendsto_nhds_unique hlim_sum hneg_sum

end SmoothLocalization

section ScaleFaceStationarity

/-- Localized weak stationarity on the finite-scale face ((8.13) at `k = ∞`, for step 3 of the proof
of Proposition 8.1), derived from `graph_join_summed_weak_stationarity_of_logBand_comparison` and
the five-row finite-scale balance `V + drift + root + rapid + (edge + top + defect) = 0`.

The conclusion matches the `hstat` hypothesis of
`graphJoinScaleFaceTube_of_path_geometry`. -/
theorem graphJoinScaleFace_weak_stationarity_of_logBand_comparison
    {outer : ℝ} {p m : Measure ↥(Carrier outer)}
    {D : Set ↥(Carrier outer)} (hD : MeasurableSet D)
    {k mom : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {δ c : ℝ}
    {ψ : ResolvedRayPhase Space → ℝ}
    {eP eM : ↥(Carrier outer) → Fin 12 → ℝ}
    (heP : Measurable eP) (heM : Measurable eM)
    {uP uM : (Fin 12 → ℝ) → ℝ}
    (hA : Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
      graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2))
    (huP : AEMeasurable uP ((p.restrict D).map eP))
    (huM : AEMeasurable uM ((m.restrict D).map eM))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂p)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂m)))
    (hrows : ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      let A := graphJoinScaleFaceField k mom Ω δ c ψ
      let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
      let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
      ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
        (Vrow driftRow rootRow rapidRow edgeRow topRow defectRow : ℕ → ℕ → ℝ)
        (ε η : ℕ → ℝ) (r s : ℕ → ℕ → ℝ),
        (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
        Integrable MP p ∧ Integrable MM m ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂p, ‖qP J x‖ ≤ MP x) ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂m, ‖qM J x‖ ≤ MM x) ∧
        (∀ᵐ x : Carrier outer ∂p,
          Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
        (∀ᵐ x : Carrier outer ∂m,
          Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
        (∀ J, ∀ᶠ n in atTop,
          Vrow J n + driftRow J n + rootRow J n + rapidRow J n +
            (edgeRow J n + topRow J n + defectRow J n) = 0) ∧
        (∀ J, Tendsto (edgeRow J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (topRow J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (defectRow J) atTop (𝓝 0)) ∧
        Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧ (∀ J, Tendsto (s J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop, |rapidRow J n| ≤ ε J + s J n) ∧
        (∀ J, ∀ᶠ n in atTop,
          |graphJoinEvaluatedRadianPairing B χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing B χ ρ (qM J) (phase n) (H n) (N n) (zM n) -
            (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) :
    ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(p.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(m.restrict D).map eM) = 0 := by
  have h := graph_join_summed_weak_stationarity_of_logBand_comparison
    (p := p) (m := m) (fun _ : ℕ ↦ D) (fun _ ↦ hD) (fun _ ↦ 12)
    (fun _ ↦ eP) (fun _ ↦ eM) (fun _ ↦ heP) (fun _ ↦ heM)
    (fun _ ↦ graphJoinScaleFaceField k mom Ω δ c ψ)
    (fun _ ↦ uP) (fun _ ↦ uM) (fun _ ↦ hA) hpairP hpairM
    (fun _ ↦ huP) (fun _ ↦ huM)
    (fun _ f hf ↦ by
      obtain ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, rapidRow, edgeRow, topRow, defectRow,
        ε, η, r, s, hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hedge, htop, hdef,
        hε, hη, hr, hs, hrapid, hcompare⟩ := hrows f hf
      refine ⟨qP, qM, MP, MM,
        fun J n ↦ Vrow J n + driftRow J n + rootRow J n,
        edgeRow, topRow, defectRow,
        fun J n ↦ -rapidRow J n,
        ε, η, r, s, hq, hMP, hMM, hbP, hbM, hdP, hdM, ?_, hedge, htop, hdef,
        hε, hη, hr, hs, ?_, hcompare⟩
      · intro J
        filter_upwards [hbal J] with n hn
        linarith only [hn]
      · intro J
        filter_upwards [hrapid J] with n hn
        simpa only [abs_neg] using hn)
  exact fun f hf ↦ h 0 f hf

/-- Specialization of `graphJoinScaleFace_weak_stationarity_of_logBand_comparison` to the physical
rows (`graphJoinPhysicalPrincipalRow`, `graphJoinPhysicalDriftRow`, `graphJoinPhysicalRootRow`,
`graphJoinPhysicalRapidRow`, `graphJoinPhysicalLowerRow`) of an actual `GraphJoinFailureSequence`
(Proposition 8.6). -/
theorem GraphJoinFailureSequence.scaleFace_weak_stationarity_of_row_limits
    {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
    {D : Set ↥(Carrier outer)} (hD : MeasurableSet D)
    {k mom : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {c : ℝ}
    {ψ : ResolvedRayPhase Space → ℝ}
    {eP eM : ↥(Carrier outer) → Fin 12 → ℝ}
    (heP : Measurable eP) (heM : Measurable eM)
    {uP uM : (Fin 12 → ℝ) → ℝ}
    (hA : Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
      graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2))
    (huP : AEMeasurable uP ((S.μPlus.restrict D).map eP))
    (huM : AEMeasurable uM ((S.μMinus.restrict D).map eM))
    {χ ρ : Space → ℝ} {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μPlus)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μMinus)))
    (hrows : ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      let A := graphJoinScaleFaceField k mom Ω δ c ψ
      let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
      let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
      ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
        (sym symt : ℕ → ℕ → ℝ → Space → Space → ℂ)
        (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → SchwartzMap Space ℂ)
        (edgeRow topRow defectRow : ℕ → ℕ → ℝ)
        (ε η : ℕ → ℝ) (r s : ℕ → ℕ → ℝ),
        let Vrow J n := graphJoinPhysicalPrincipalRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (symt J n)
        let driftRow J n := graphJoinPhysicalDriftRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let rootRow J n := graphJoinPhysicalRootRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let rapidRow J n := graphJoinPhysicalRapidRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.rapidPotential (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let lowerRow J n := graphJoinPhysicalLowerRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.rapidPotential (S.σ n)) (S.slowPotential (S.σ n))
          (S.k (S.σ n)) δ S.cStar (b₁ n) (sym J n)
        (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
        Integrable MP S.μPlus ∧ Integrable MM S.μMinus ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂S.μPlus, ‖qP J x‖ ≤ MP x) ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂S.μMinus, ‖qM J x‖ ≤ MM x) ∧
        (∀ᵐ x : Carrier outer ∂S.μPlus,
          Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
        (∀ᵐ x : Carrier outer ∂S.μMinus,
          Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
        (∀ J, ∀ᶠ n in atTop,
          Vrow J n + driftRow J n + rootRow J n + rapidRow J n + lowerRow J n = 0) ∧
        (∀ J, ∀ᶠ n in atTop,
          edgeRow J n + topRow J n + defectRow J n = lowerRow J n) ∧
        (∀ J, Tendsto (edgeRow J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (topRow J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (defectRow J) atTop (𝓝 0)) ∧
        Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧ (∀ J, Tendsto (s J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop, |rapidRow J n| ≤ ε J + s J n) ∧
        (∀ J, ∀ᶠ n in atTop,
          |graphJoinEvaluatedRadianPairing Bcomp χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing Bcomp χ ρ (qM J) (phase n) (H n) (N n) (zM n) -
            (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) :
    ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(S.μPlus.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(S.μMinus.restrict D).map eM) = 0 := by
  refine graphJoinScaleFace_weak_stationarity_of_logBand_comparison hD heP heM hA huP huM
    hpairP hpairM fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, sym, symt, b₁, edgeRow, topRow, defectRow, ε, η, r, s,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, hedge, htop, hdef,
    hε, hη, hr, hs, hrapid, hcompare⟩ := hrows f hf
  refine ⟨qP, qM, MP, MM,
    fun J n ↦ graphJoinPhysicalPrincipalRow (S.metric (S.σ n)) (S.drift (S.σ n))
      (S.v (S.σ n)) (S.k (S.σ n)) δ (symt J n),
    fun J n ↦ graphJoinPhysicalDriftRow (S.metric (S.σ n)) (S.drift (S.σ n))
      (S.v (S.σ n)) (S.k (S.σ n)) δ (sym J n),
    fun J n ↦ graphJoinPhysicalRootRow (S.metric (S.σ n)) (S.drift (S.σ n))
      (S.v (S.σ n)) (S.k (S.σ n)) δ (sym J n),
    fun J n ↦ graphJoinPhysicalRapidRow (S.metric (S.σ n)) (S.drift (S.σ n))
      (S.v (S.σ n)) (S.rapidPotential (S.σ n)) (S.k (S.σ n)) δ (sym J n),
    edgeRow, topRow, defectRow, ε, η, r, s,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, ?_, hedge, htop, hdef,
    hε, hη, hr, hs, hrapid, hcompare⟩
  intro J
  filter_upwards [hbal J, hsplit J] with n hbn hsn
  linarith only [hbn, hsn]

/-- Assemble a `GraphJoinRayTube` on the finite-scale face neighbourhood `D` by invoking
`graphJoinScaleFaceTube_of_path_geometry` and discharging its `hstat` hypothesis via
`graphJoinScaleFace_weak_stationarity_of_logBand_comparison` (Section 8.9). -/
theorem graphJoinScaleFaceTube_of_row_limits
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {outer : ℝ} {p m : Measure ↥(Carrier outer)}
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space} (p₀ : P)
    {Ω : ℝ × ℝ} {δ c c₀ C₀ : ℝ}
    {x₀ : ↥(Carrier outer)} (hx₀ : 0 < x₀.val.2.2.2.2)
    (hphase : ∀ x : ↥(Carrier outer), graphJoinChartPhase x.val.1 ∈ torusPhaseSet)
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B)
    (hΩ : Ω.1 ≠ 0) (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hpos_b : ∀ q ∈ torusPhaseSet ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (Icc ((x₀.val.2.2.2.2 / 2) / (1 + x₀.val.2.2.2.2 / 2)) 1 ×ˢ
            Metric.sphere (0 : Space) 1)),
      0 < ⟪b (p₀, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ)
    {S : Set (TorusRayPhase Space)}
    (hS : ∀ q ∈ torusPhaseSet ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (Icc ((x₀.val.2.2.2.2 / 2) / (1 + x₀.val.2.2.2.2 / 2)) 1 ×ˢ
            Metric.sphere (0 : Space) 1)),
      ∀ l > 0, resolvedRayBlowDown
        (highRayWithMagnitude (graphJoinLimitMagnitude b p₀) q l) ∈ S)
    (geo : torusBandPathGeometry S (graphJoinLimitMagnitude b p₀)
      (torusRayVelocity (graphJoinLimitMagnitude b p₀) (graphJoinLimitMomentum B p₀) Ω δ)
      (10 / (x₀.val.2.2.2.2 / 2)))
    (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀)
    (hlight : ∀ (y : ℝ → TorusRayPhase Space) (s t σ : ℝ), s ≠ t →
      (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity (graphJoinLimitMagnitude b p₀)
          (graphJoinLimitMomentum B p₀) Ω δ (y u) σ) u) →
      Nonempty (HighPhysicalNullArc (fun u ↦ graphJoinLimitMagnitude b p₀ (y u))
        s t σ δ c₀ C₀))
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂p)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂m))) :
    let l₀ := x₀.val.2.2.2.2 / 2
    let D : Set ↥(Carrier outer) := {x | l₀ / (1 + l₀) < x.val.2.2.2.2}
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let d : ResolvedRayPhase Space → ℝ := fun q ↦ highCompactRadius q - 10 / 11
    let K₀ : Set (ResolvedRayPhase Space) :=
      torusPhaseSet ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
        (Icc (l₀ / (1 + l₀)) 1 ×ˢ Metric.sphere (0 : Space) 1))
    let K : Set (Fin 12 → ℝ) := graphJoinScaleFaceEquiv '' signLiftStateSet d K₀
    let eP : ↥(Carrier outer) → Fin 12 → ℝ :=
      fun x ↦ graphJoinScaleFaceEquiv (signLiftGraph d true (graphJoinCarrierChart x.val))
    let eM : ↥(Carrier outer) → Fin 12 → ℝ :=
      fun x ↦ graphJoinScaleFaceEquiv (signLiftGraph d false (graphJoinCarrierChart x.val))
    (∀ᵐ x ∂(p.restrict D + m.restrict D), ‖x.val.2.2.1‖ = 1) →
    ∃ ψ : ResolvedRayPhase Space → ℝ, Continuous ψ ∧ (∀ q ∈ K₀, ψ q = 1) ∧
      ∀ (Craw : Set ((Fin 12 → ℝ) × ℝ)) (uP uM : (Fin 12 → ℝ) → ℝ),
        Craw ⊆ K ×ˢ Icc (-1 : ℝ) 1 →
        (∀ x v, (x, v) ∈ Craw → (10 : ℝ) / 11 < x 7 →
          (0 < x 11 → v = 1) ∧ (x 11 < 0 → v = -1)) →
        AEMeasurable uP ((p.restrict D).map eP) →
        AEMeasurable uM ((m.restrict D).map eM) →
        (∀ᵐ x ∂(p.restrict D).map eP,
          x ∈ K ∧ uP x ∈ controlInterval (closure Craw) x) →
        (∀ᵐ x ∂(m.restrict D).map eM,
          x ∈ K ∧ uM x ∈ controlInterval (closure Craw) x) →
        Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
          graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2) →
        (∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
          let A := graphJoinScaleFaceField k mom Ω δ c ψ
          let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
          let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
          ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
            (Vrow driftRow rootRow rapidRow edgeRow topRow defectRow : ℕ → ℕ → ℝ)
            (ε η : ℕ → ℝ) (r s : ℕ → ℕ → ℝ),
            (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
            Integrable MP p ∧ Integrable MM m ∧
            (∀ J, ∀ᵐ x : Carrier outer ∂p, ‖qP J x‖ ≤ MP x) ∧
            (∀ J, ∀ᵐ x : Carrier outer ∂m, ‖qM J x‖ ≤ MM x) ∧
            (∀ᵐ x : Carrier outer ∂p,
              Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
            (∀ᵐ x : Carrier outer ∂m,
              Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
            (∀ J, ∀ᶠ n in atTop,
              Vrow J n + driftRow J n + rootRow J n + rapidRow J n +
                (edgeRow J n + topRow J n + defectRow J n) = 0) ∧
            (∀ J, Tendsto (edgeRow J) atTop (𝓝 0)) ∧
            (∀ J, Tendsto (topRow J) atTop (𝓝 0)) ∧
            (∀ J, Tendsto (defectRow J) atTop (𝓝 0)) ∧
            Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
            (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧ (∀ J, Tendsto (s J) atTop (𝓝 0)) ∧
            (∀ J, ∀ᶠ n in atTop, |rapidRow J n| ≤ ε J + s J n) ∧
            (∀ J, ∀ᶠ n in atTop,
              |graphJoinEvaluatedRadianPairing Bcomp χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
                graphJoinEvaluatedRadianPairing Bcomp χ ρ (qM J) (phase n) (H n) (N n) (zM n) -
                (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) →
        D ∈ 𝓝[graphJoinFaceSet outer] x₀ ∧ Nonempty (GraphJoinRayTube outer p m D) := by
  intro l₀ D k mom d K₀ K eP eM hunit
  have hD : MeasurableSet D :=
    (isOpen_lt continuous_const
      (continuous_snd.snd.snd.snd.comp continuous_subtypeVal)).measurableSet
  have hd_smooth : ContDiff ℝ ∞ d :=
    (highCompactRadius (E := Space)).contDiff.sub contDiff_const
  have heP : Measurable eP :=
    (graphJoinScaleFaceEquiv.continuous.comp
      ((contDiff_signLiftGraph le_rfl hd_smooth true).continuous.comp
        (graphJoinCarrierChart.continuous.comp continuous_subtypeVal))).measurable
  have heM : Measurable eM :=
    (graphJoinScaleFaceEquiv.continuous.comp
      ((contDiff_signLiftGraph le_rfl hd_smooth false).continuous.comp
        (graphJoinCarrierChart.continuous.comp continuous_subtypeVal))).measurable
  obtain ⟨ψ, hψ_cont, hψ_K₀, hbuild⟩ :=
    graphJoinScaleFaceTube_of_path_geometry p₀ hx₀ hphase hb hB hΩ hδ hc hcoeff
      hpos_b hS geo hc₀ hcC hlight hunit
  refine ⟨ψ, hψ_cont, hψ_K₀, fun Craw uP uM hsub hsign huP huM hP hM hA hrows ↦ ?_⟩
  exact hbuild Craw uP uM hsub hsign huP huM hP hM
    (graphJoinScaleFace_weak_stationarity_of_logBand_comparison hD heP heM hA huP huM
      hpairP hpairM hrows)

end ScaleFaceStationarity

end NLW
