module

public import NLW.Acoustic.TimeLineOutwardExtTime
public import NLW.Acoustic.TimeLineOutwardExtTorusJet

import all NLW.Acoustic.TorusPerturbationInsertion
import all NLW.Acoustic.TimeLineOutwardExtTorusJet

/-! # From the directional estimate on the torus to the tube charts

Theorem 3(ii). The directional estimate (5.13) is stated on the torus times a spatial ball, with
coefficient changes which are small with their derivatives in space and along the orbit direction,
and whose transverse Lipschitz constant is finite but arbitrary. It is applied to a real-time
coefficient change inserted on an injective tube chart and to a source `χ(η) F(t, ·)`.

This is carried out here. The source on the segment `|a| < T₁` is first
extended in time within the chart with a constant independent of `T₁`, so the
resulting chart solution is bounded by the source on the segment alone.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
local notation "Ω[" b "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) b)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

local instance timeLineOutwardExtTransport_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Theorem 3(ii): the weak directional jets on the torus times a spatial set, with the homogeneous
Dirichlet condition. The derivative relations are tested in the interior; for the first spatial
derivatives of the field the tests may cross the spatial boundary. -/
@[expose] def IsTimeLineOutwardExtDirichletJet {k : ℕ} (v : ℝ × ℝ) {B : Set Space}
    (W : TimeLineOutwardExtTorusJet k B) : Prop :=
  (∀ (a c : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor c i →
    HasTimeLineOutwardExtPartialOn v B i (W a) (W c)) ∧
  ∀ (c : AcousticMultiIndex k) (i : Fin 4), i ≠ 0 → (AcousticMultiIndex.zero k).IsSuccessor c i →
    HasTimeLineOutwardExtPartialOn v univ i (W (AcousticMultiIndex.zero k)) (W c)

/-- (5.13) (with `j = 40`): the operator with coefficients `c` on the torus times the ball of radius
`b` has, for every directional `H⁴⁰` source, a directional `H⁴¹` solution with the Dirichlet
condition, bounded by `C` times the source. No transverse derivative occurs. -/
@[expose] def TimeLineOutwardExtTorusSolve (v : ℝ × ℝ) (b : ℝ)
    (c : Q → Circle₂ × Space → ℝ) (C : ℝ) : Prop :=
  ∀ S : TimeLineOutwardExtTorusJet 40 (Metric.ball (0 : Space) b),
    (∀ (α β : AcousticMultiIndex 40) (i : Fin 4), α.IsSuccessor β i →
      HasTimeLineOutwardExtPartialOn v (Metric.ball (0 : Space) b) i (S α) (S β)) →
    ∃ W : TimeLineOutwardExtTorusJet 41 (Metric.ball (0 : Space) b),
      IsTimeLineOutwardExtDirichletJet v W ∧
      (∀ᵐ p ∂(volume : Measure Circle₂).prod
          ((volume : Measure Space).restrict (Metric.ball (0 : Space) b)),
        ∑ q, c q p * W (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) q) p =
          S (AcousticMultiIndex.zero 40) p) ∧
      ‖W‖ ≤ C * ‖S‖

/-- (5.13): the solve for the operator `A` on the torus times the ball of radius `b` is uniform
under coefficient changes `D` supported in the ball of radius `r₂` and small, through order 44, in
the spatial variables and the orbit direction. The transverse Lipschitz constant of `D` is finite,
and the constants do not depend on it. -/
@[expose] def TimeLineOutwardExtDirectionalEstimate (v e : ℝ × ℝ) (b r₂ : ℝ)
    (A : Q → Circle₂ × Space → ℝ) : Prop :=
  ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ D : Q → Circle₂ × Space → ℝ,
    (∀ q, Continuous (D q)) →
    (∀ q θ, ContDiff ℝ (44 : ℕ) fun w : ST ↦ D q (θ + torusTube v e (w.1, 0), w.2)) →
    (∀ q, ∀ p : Circle₂ × Space, r₂ ≤ ‖p.2‖ → D q p = 0) →
    (∀ q, ∀ j ≤ (44 : ℕ), ∀ θ y,
      ‖iteratedFDeriv ℝ j (fun w : ST ↦ D q (θ + torusTube v e (w.1, 0), w.2)) (0, y)‖ ≤ η) →
    (∃ L : ℝ, ∀ q θ y s t,
      ‖D q (θ + torusTube v e (0, s), y) - D q (θ + torusTube v e (0, t), y)‖ ≤ L * ‖s - t‖) →
    TimeLineOutwardExtTorusSolve v b (fun q p ↦ A q p + D q p) C

private theorem surjective_torusTube {v e : ℝ × ℝ} (he : planarDet v e ≠ 0) :
    Function.Surjective (torusTube v e) := by
  have hcoe : Function.Surjective ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    QuotientAddGroup.mk_surjective
  rintro ⟨θ, ψ⟩
  obtain ⟨a, rfl⟩ := hcoe θ
  obtain ⟨b, rfl⟩ := hcoe ψ
  exact ⟨tubeInverse v e (a, b), by unfold torusTube; rw [tube_inverse_right he]⟩

/-- Theorem 3(ii): the directional Dirichlet solves on all injective tube charts, with one constant,
for all small real-time coefficient changes supported in the ball of radius `r₂`. The bound uses the
source on the segment of the chart only. This is the statement `TimeLineOutwardInteriorEstimate` of
`NLW.Acoustic.TimeLineOutwardInteriorSolve`, written out. -/
@[expose] def TimeLineOutwardExtChartEstimate (v e : ℝ × ℝ) (b r₂ : ℝ)
    (A : Q → Circle₂ × Space → ℝ) : Prop :=
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ d : Q → ST → ℝ,
      (∀ q, ContDiff ℝ (44 : ℕ) (d q)) →
      (∀ q, ∀ z : ST, r₂ ≤ ‖z.2‖ → d q z = 0) →
      (∀ q, ∀ j ≤ (44 : ℕ), ∀ z, ‖iteratedFDeriv ℝ j (d q) z‖ ≤ η) →
      ∀ F : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) b),
        (∀ (α β : AcousticMultiIndex 40) (i : Fin 4), α.IsSuccessor β i →
          AcousticSegmentIBP (Ω[b]) i (F α) (F β)) →
        ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
          InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
          ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
          eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
          let ν := (ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]
          let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
          ∃ U : AcousticWeakTubeJet 41 I[n] (Metric.ball (0 : Space) b) ν,
            IsAcousticDirichletTubeJet chart[r] U ∧
            (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) b)).prod ν,
              |z.2| < r / 2 →
              ∑ q, acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r
                  (fun q z ↦ A q (torusTube v e (z.1.1, z.2), z.1.2)) d q z *
                  U (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) q) z =
                χ z.2 * Fs (AcousticMultiIndex.zero 40) z.1) ∧
            ‖U‖ ≤ C * ‖Fs‖

/-- Theorem 3(ii): the directional estimate on the torus gives the solves on all injective tube
charts, for real-time coefficient changes. -/
theorem TimeLineOutwardExtDirectionalEstimate.chartEstimate {v e : ℝ × ℝ}
    (he : planarDet v e ≠ 0) {b r₂ : ℝ} (hb : 0 < b) {A : Q → Circle₂ × Space → ℝ}
    (hdir : TimeLineOutwardExtDirectionalEstimate v e b r₂ A) :
    TimeLineOutwardExtChartEstimate v e b r₂ A := by
  obtain ⟨η₀, hη₀, C₀, hC₀, hsolve⟩ := hdir
  obtain ⟨Cj, hCj, hjet⟩ := exists_torus_coefficient_insertion_jet_bound (X := Space) 44
  obtain ⟨Cl, hCl, hlip⟩ := exists_torus_coefficient_insertion_transverse_lipschitz (X := Space)
  obtain ⟨Ce, hCe, hext⟩ := exists_timeLineOutwardExt_segment_extension 40 hb
  have hη : 0 < η₀ / (Cj + 1) := by positivity
  refine ⟨η₀ / (Cj + 1), hη, C₀ * Ce, mul_nonneg hC₀ hCe, ?_⟩
  intro d hd hdsupp hdb F hF n r χ hr hi hχ _ hsupp hnorm ν Fs
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  have hN₀ : (0 : ℝ) < (n : ℝ) + 1 := zero_lt_one.trans_le hN
  -- the inserted coefficient change on the torus
  let D : Q → Circle₂ × Space → ℝ := fun q p ↦
    torusCoefficientInsertion v e ((n : ℝ) + 1) r (d q) p.1 p.2
  have hDc (q : Q) : Continuous (D q) :=
    continuous_torus_coefficient_insertion he hN₀ hr hi (contDiff_zero.mpr (hd q).continuous)
  have hDs (q : Q) (θ : Circle₂) :
      ContDiff ℝ (44 : ℕ) fun w : ST ↦ D q (θ + torusTube v e (w.1, 0), w.2) := by
    obtain ⟨x, rfl⟩ := surjective_torusTube he θ
    have h := contDiff_torus_coefficient_insertion_cover hN₀ hr hi (n := (44 : ℕ)) (hd q)
    have hmap : ContDiff ℝ ((44 : ℕ) : ℕ∞) (fun w : ST ↦ ((x + (w.1, (0 : ℝ)), w.2) : (ℝ × ℝ) × Space)) :=
      (contDiff_const.add (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd
    have h' := h.comp hmap
    have hfac : (fun w : ST ↦ D q (torusTube v e x + torusTube v e (w.1, 0), w.2)) =
        (fun p : (ℝ × ℝ) × Space ↦
          torusCoefficientInsertion v e ((n : ℝ) + 1) r (d q) (torusTube v e p.1) p.2) ∘
          fun w : ST ↦ ((x + (w.1, (0 : ℝ)), w.2) : (ℝ × ℝ) × Space) := by
      funext w
      change torusCoefficientInsertion v e ((n : ℝ) + 1) r (d q)
        (torusTube v e x + torusTube v e (w.1, 0)) w.2 = _
      rw [← torus_tube_add]
      rfl
    rw [hfac]
    exact h'
  have hDz (q : Q) (p : Circle₂ × Space) (hp : r₂ ≤ ‖p.2‖) : D q p = 0 :=
    torus_coefficient_insertion_eq_zero_of_spatial_zero (fun a ↦ hdsupp q (a, p.2) hp) p.1
  have hDb (q : Q) (j : ℕ) (hj : j ≤ 44) (θ : Circle₂) (y : Space) :
      ‖iteratedFDeriv ℝ j (fun w : ST ↦ D q (θ + torusTube v e (w.1, 0), w.2)) (0, y)‖ ≤ η₀ := by
    refine (hjet hN hr hη.le hi (S := univ) (hd q) (fun i hi z _ ↦ hdb q i hi z) j hj θ y
      (mem_univ y)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hη₀.le]
  have hDl : ∃ L : ℝ, ∀ q θ y s t,
      ‖D q (θ + torusTube v e (0, s), y) - D q (θ + torusTube v e (0, t), y)‖ ≤ L * ‖s - t‖ :=
    ⟨Cl * (η₀ / (Cj + 1)) / r, fun q θ y s t ↦ hlip hN₀ hr hη.le hi (d q) θ y
      (fun a ↦ by simpa using hdb q 0 (Nat.zero_le _) (a, y)) s t⟩
  have hsol := hsolve D hDc hDs hDz hDb hDl
  -- the source: extension in time, then the lift to the torus
  obtain ⟨G, hG, hGF, hG0, hGn⟩ := hext n F hF
  obtain ⟨S, hS, hSG, hSn⟩ := exists_timeLineOutwardExt_lifted_source he hr hi hχ hsupp hnorm G hG hG0
  obtain ⟨W, hW, hWeq, hWn⟩ := hsol S hS
  -- restriction of the solution to the chart
  have hJo : IsOpen I[n] := Metric.isOpen_ball
  have hKo : IsOpen chart[r] := isOpen_lt continuous_abs continuous_const
  have hsub : I[n] ⊆ {a : ℝ | |a| < 2 * ((n : ℝ) + 1)} := by
    intro a ha
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha
    change |a| < 2 * ((n : ℝ) + 1)
    linarith
  have hiI : InjOn (torusTube v e) (I[n] ×ˢ chart[r]) :=
    fun z hz w hw h ↦ hi ⟨hsub hz.1, hz.2⟩ ⟨hsub hw.1, hw.2⟩ h
  obtain ⟨U, hU, hUn⟩ := exists_timeLineOutwardExt_pullback he hJo hKo hiI W
  refine ⟨U, ⟨fun α β i h ↦ ?_, fun β i hi0 h ↦ ?_⟩, ?_, ?_⟩
  · exact hasWeakAcousticTubePartialOn_of_torus he hJo hKo hiI (hU α) (hU β) (hW.1 α β i h)
  · exact hasWeakAcousticTubePartialOn_of_torus he hJo hKo hiI (hU _) (hU β) (hW.2 β i hi0 h)
  · have hSF : SFinite ν := sFinite_chart v e chart[r]
    have hle : (volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) b)).prod ν ≤
        (volume.restrict ({a : ℝ | |a| < 2 * ((n : ℝ) + 1)} ×ˢ
          Metric.ball (0 : Space) b)).prod ν :=
      Measure.prod_mono (Measure.restrict_mono_set _ (prod_mono hsub Subset.rfl)) le_rfl
    have hFs := acousticRestrictJet_apply_ae (I := I[n]) Metric.isOpen_ball.measurableSet F
      (AcousticMultiIndex.zero 40)
    have hGFs : ∀ᵐ z ∂(volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) b)).prod ν,
        G (AcousticMultiIndex.zero 40) z.1 = Fs (AcousticMultiIndex.zero 40) z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (hGF.trans hFs.symm)
    have heq := ae_of_ae_chart (B := Metric.ball (0 : Space) b) he hJo.measurableSet
      hKo.measurableSet hiI hWeq
    filter_upwards [heq, ae_mono hle (hSG (AcousticMultiIndex.zero 40)), hGFs,
      ae_all_iff.mpr fun q : Q ↦ hU (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) q)]
      with z h₁ h₂ h₃ h₄ _
    rw [← h₃, ← h₂, ← h₁]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [h₄ q]
    rfl
  · calc ‖U‖ ≤ ‖W‖ := hUn
      _ ≤ C₀ * ‖S‖ := hWn
      _ ≤ C₀ * (Ce * ‖Fs‖) := mul_le_mul_of_nonneg_left (hSn.trans hGn) hC₀
      _ = C₀ * Ce * ‖Fs‖ := (mul_assoc _ _ _).symm

end NLW
