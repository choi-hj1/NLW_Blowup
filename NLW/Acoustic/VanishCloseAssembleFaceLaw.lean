module

public import NLW.Acoustic.VanishCloseAssembleFaceInputs

import NLW.Acoustic.VanishCloseAssembleFaceInfinite
import NLW.Acoustic.VanishCloseBasicNullEndpoint
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.GraphJoinSignedMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The face-law inputs of the endpoint from the inputs of the assembly

Corollary 7.2 and the proof of Proposition 8.1, for the realized trial. The covariance at positive
slots, the uniform energy and metric bounds, the saturated velocity bound, the finite-scale
statements on the face `k = ∞` for the failure sequences and the absence of mass there for the basic
sequences are proved in the library, so only the inputs of `VanishCloseAssembleInputs` are assumed.

* `exists_assembleFace_faceLawInputs`: the face-law inputs, for numerical `M` and `C₀` above two bounds.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace NNReal ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Corollary 7.2: with numerical bounds `M₁` and `C₁`, for large odd exponents and shifts at least
`3 / 4`, and for a damping `δ < 1`, the inputs of the assembly for the realized trial imply the
face-law inputs of the endpoint, for every `M ≥ M₁` and `C₀ ≥ C₁`. -/
theorem exists_assembleFace_faceLawInputs :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {M C₀ Cβ : ℝ}, M₁ ≤ M → C₁ ≤ C₀ → ∀ {p : ℕ}, Odd p → p₀ ≤ p →
      ∀ {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {L₁ L₂ δ : ℝ} {r : ℝ} {hr : 1 < r}
        {R : ℝ} {hrR : r ≤ R} {ε : ℝ} {base : Slow → ℝ} {η : ℝ}
        {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}, 0 < κ → ContDiff ℝ ∞ Bcomp →
        (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) → 0 < η →
        δ < 1 → 3 / 4 ≤ graphTrialDensityRate p δ + 100 * δ →
        VanishCloseAssembleInputs M C₀ Cβ p rate eG eW L₁ L₂ δ hr hrR ε base η Bcomp →
        GraphJoinPlateauFaceLawVanishingInputs (GraphJoinPlateauHighFace M C₀ Cβ p Bcomp) p rate eG eW
          L₁ L₂ δ hr R ε base η Bcomp := by
  obtain ⟨Ma, hMa, Ca, hCa, pa, hpa, hfail⟩ := exists_assembleFace_failure
  obtain ⟨Mb, hMb, Cb, hCb, pb, hpb, hbasic⟩ := exists_assembleFace_basic
  obtain ⟨pc, -, hinfinite⟩ := exists_assembleFace_infiniteBalances (G := G) (Y := Y)
  obtain ⟨pd, -, hbasicNull⟩ := exists_basicNull_face_eq_zero_trial (G := G) (Y := Y)
  refine ⟨max (max Ma Mb) (10 ^ 8), (hMa.trans (le_max_left _ _)).trans (le_max_left _ _), max Ca Cb,
    hCa.trans (le_max_left _ _), max (max pa pb) (max pc pd),
    hpa.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro M C₀ Cβ hM' hC₀ p hp hppc rate eG eW L₁ L₂ δ r hr R hrR ε base η Bcomp κ hκ hB hEll hη hδ₁ hc I
  refine ⟨fun M' P g corr wave t₀ h₀ b μ hData ↦ ?_⟩
  have hM : max Ma Mb ≤ M := (le_max_left _ _).trans hM'
  have hM₈ : (10 : ℝ) ^ 8 ≤ M := (le_max_right _ _).trans hM'
  intro ψ Φ q hq hqr B d W V F gm a outer ho c U residual
  have hpp : max pa pb ≤ p := (le_max_left _ _).trans hppc
  have hA := I.base_inputs
  have hδ : 0 < δ := hA.2.2.1
  have hε : 0 < ε := hA.2.2.2.2.1
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hData' := hData
  obtain ⟨hPs, hgs, hP₀, hg₀, hP, hg, heven, hanti, hleast, -⟩ := hData'
  have hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1) := continuous_const.mul (hPs.continuous.pow _)
  obtain ⟨hgeom, hIb, hIf⟩ := I.trial M' P g corr wave t₀ h₀ b μ hPs.continuous hgs.continuous hData
  have houter : outer < q := by dsimp only [outer, q]; linarith only [hr]
  have hgeo := hgeom outer le_rfl houter
  -- the geometry over the larger ball, for the absence of mass on `k = ∞`
  let outer' := 1 + 147 * (r - 1) / 160
  have ho₁ : outer < outer' := by dsimp only [outer, outer']; linarith only [hr]
  have ho₂ : outer' < q := by dsimp only [outer', q]; linarith only [hr]
  have hgeo' := hgeom outer' ho₁.le ho₂
  obtain ⟨J, hJ, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  have hp₁ : 1 < p := lt_of_lt_of_le (by norm_num) (hpa.trans ((le_max_left _ _).trans hpp))
  constructor
  · intro h u hu hh₀ hres hl₂ σ μ' p' m' hσ hμ hp' hm' hsplit _ hpair
    -- the scales are at most one from an index on
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hh₀.eventually (eventually_le_nhds one_pos))
    have hshift : Tendsto (fun n ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
    have hσN (n : ℕ) : σ (n + N) - N + N = σ (n + N) :=
      Nat.sub_add_cancel ((Nat.le_add_left N n).trans (hσ.le_apply))
    have hτ : StrictMono fun n ↦ σ (n + N) - N := fun i j hij ↦ by
      have h₁ : σ (i + N) < σ (j + N) := hσ (Nat.add_lt_add_right hij N)
      have h₂ := hσN i
      have h₃ := hσN j
      dsimp only
      omega
    have hle (n : ℕ) : h (n + N) ≤ 1 := hN _ (Nat.le_add_left N n)
    obtain ⟨hlow, htrans⟩ := hIb (fun n ↦ h (n + N)) (fun n ↦ u (n + N)) (fun n ↦ hu (n + N)) hle
      (hh₀.comp hshift) (hres.comp hshift) (hl₂.comp hshift)
    -- the saturated carrier norm
    obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
      (c := c) (radius := r - (r - 1) / 8 + (r - 1) / 160) hp₁ hp rate eG eW base hData hδ hη hq hqr hw hε
    obtain ⟨K, hK⟩ := hres.bddAbove_range
    have hsat' : BddAbove (range fun n ↦ lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
        (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport
          (fun i ↦ B (h n) i ∘ levelPhysicalCoordinates) (levelCoordinateTest (u n))) z)
        2 ((volume : Measure ℝ).prod volume)) := by
      refine IsBoundedUnder.bddAbove_range ⟨C * (1 + K), eventually_map.mpr ?_⟩
      filter_upwards [hh₀.eventually_lt_const hcap] with n hn
      exact (hsat (h n) (hu n).1 hn (u n)).1.trans (mul_le_mul_of_nonneg_left
        (add_le_add (hu n).2.1.le (hK (mem_range_self n))) hC.le)
    obtain ⟨K', hK'⟩ := hsat'
    have hpair' : ∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
          (graphSourceCutoff ho (lt_add_one outer))
          (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f
          (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ (n + N) - N + N)) δ)
          (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ (n + N) - N + N)) δ a)))
          (weylLpPolarization (rowsBracketField (levelCoordinateTest (u (σ (n + N) - N + N))))
            (fun z : ST ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1))
              (carrierScale (h (σ (n + N) - N + N)) δ z.1) z.2 • scalarSpatialFourier (scalarTransport
                (fun i ↦ B (h (σ (n + N) - N + N)) i ∘ levelPhysicalCoordinates)
                  (levelCoordinateTest (u (σ (n + N) - N + N)))) z) j)) atTop
          (𝓝 (∫ x : weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1), f x ∂μ' j)) := by
      intro j f hf
      simp only [hσN]
      exact (hpair j hf).comp hshift
    have hzero := hbasicNull hp (((le_max_right _ _).trans (le_max_right _ _)).trans hppc) (outer := outer)
      (outer' := outer') (ho := ho) hq hqr hrR hA hData hw hε hδ hδ₁ hκ hB hEll hη ho₁ ho₂ hc hM₈
      (hCa.trans ((le_max_left _ _).trans hC₀)) hgeo'.rate_ne_zero
      (hgeo'.paths 1 1 one_pos le_rfl (by linarith only [hM₈])) hgeo'.high_paths
      (fun n ↦ h (n + N)) (fun n ↦ u (n + N)) (fun n ↦ hu (n + N)) (hh₀.comp hshift) (hres.comp hshift)
      (hl₂.comp hshift) hτ hμ hpair'
    refine hbasic hp ((le_max_right _ _).trans hpp) hP hg hP₀ hg₀ heven hanti hleast hVc Cβ
      ((le_max_right _ _).trans hM) ((le_max_right _ _).trans hC₀)
      (graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)) hκ hB hEll
      (h := fun n ↦ h (n + N)) (v := fun n ↦ levelCoordinateTest (u (n + N)))
      (D := fun n i ↦ B (h (n + N)) i ∘ levelPhysicalCoordinates) hδ hc
      (fun n ↦ ⟨(hu (n + N)).1.1, hle n⟩) (hh₀.comp hshift) (fun n ↦ (hu (n + N)).2.2)
      (fun n ↦ (hu (n + N)).2.1) (hl₂.comp hshift)
      (fun n i ↦ ((hcoeff _ (hu (n + N)).1).2.1 i).comp levelPhysicalCoordinates.contDiff)
      ⟨K', fun n ↦ hK' (mem_range_self (n + N))⟩ (fun s hs ↦ ?_) hgeo hlow htrans hτ hμ hpair'
      hzero hsplit
    obtain ⟨η₀, hη₀, hη₁, hcov⟩ := exists_vanishClosePositiveSlotCovariance_basic_realized (G := G)
      (Y := Y) ho hκ hB hEll hs
    exact ⟨η₀, hη₀, fun ηP hηP ↦ hcov ηP hηP hp₁ hp rate eG eW base
      (radius := r - (r - 1) / 8 + (r - 1) / 160) (c := c) hData hA hrR hη hq hqr hw hVc
      (fun n ↦ h (n + N)) (fun n ↦ u (n + N)) (fun n ↦ hu (n + N)) (hh₀.comp hshift) (hres.comp hshift)⟩
  · intro i S
    obtain ⟨hlow, htrans⟩ := hIf i S
    have hinf := hinfinite hp (((le_max_left _ _).trans (le_max_right _ _)).trans hppc) hq hqr hrR hA hData hw hε hδ
      ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans hc) hκ hB hEll hη S
    obtain ⟨κ₀, B₀, hκ₀, hB₀, hK, ⟨y₀, hy₀⟩, hmet⟩ := exists_graph_join_realized_rebased_metric_data
      rate eG eW base hData hη hq hqr hw hε
    exact hfail hp ((le_max_left _ _).trans hpp) hP hg hP₀ hg₀ heven hanti hleast hVc Cβ
      ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hC₀)
      (graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)) hκ hB hEll S hδ hc
      (fun h hh ↦ (hcoeff h hh).1) hK hy₀ hB₀ hκ₀ hmet
      (fun s hs ↦ vanishClosePositiveSlotCovariance_failure_realized ho hκ hB hEll hs rate eG eW base hData
        hA hrR hη hq hqr hw ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans hc) hVc S) hgeo hinf hlow htrans

end NLW
