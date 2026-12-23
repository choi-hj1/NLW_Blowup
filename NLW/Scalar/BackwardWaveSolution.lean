module

public import NLW.Scalar.BackwardPhysicalEstimate
public import NLW.Scalar.BackwardPhysicalInverse
public import NLW.Scalar.BackwardWaveDistribution

/-! # The decoded weak solution of the backward wave equation -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

section Physical

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
variable (hK : IsCompact K) (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
variable {a M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
variable (hβc : ∀ s ∈ Ioi a, ∀ i, ‖Bbase s i‖ ≤ M)
variable (hgc : ∀ s ∈ Ioi a, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
variable (hβjet : ∀ s ∈ Ioi a, ∀ i n, n ≤ 7 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
variable (hgjet : ∀ s ∈ Ioi a, ∀ i j n, n ≤ 6 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
variable (hgdjet : ∀ s ∈ Ioi a, ∀ i j n, n ≤ 2 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
variable (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
variable (helliptic : ∀ s ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
  ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (z i * z j))
variable {h δ : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

local notation "Cphy" => backwardPhysicalTestConstant K b M ell
local notation "baseline" => backwardPhysicalTestBaseline δ K b M ell
local notation "W" => backwardWaveWeight h δ baseline A t
local notation "μ" => backwardSourceMeasure a
local notation "L²" => Lp ℂ 2 μ
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := baseline) ht hA (Prod.snd p))
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure
  (γ := baseline) (A := A) (t := t) hh hδ ha
local notation "Ltest" => backwardWaveEncodedRealLinear (γ := baseline) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := baseline) hh hδ ht hA ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := baseline) hh hδ ht hA ha
local notation "adjointWave" => backwardTestWave B (backwardHalfDivergenceShift B (-b)) d

private theorem physical_elliptic_at_closed_tail {d : Fin 3 → Fin 3 → ST → ℝ}
    (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) {ell a : ℝ}
    (helliptic : ∀ s ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (z i * z j)) :
    ∀ s ∈ Ici a, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (z i * z j) := by
  intro s hs x z
  let S := {r : ℝ | ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (r, x) * (z i * z j)}
  have hS : IsClosed S := isClosed_le continuous_const
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((hd i j).continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  have hsub : closure (Ioi a) ⊆ S := closure_minimal (fun r hr ↦ helliptic r hr x z) hS
  rw [closure_Ioi] at hsub
  exact hsub hs

include Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic in
/-- Under the physical coefficient bounds, the backward wave test graph has a unique
bounded real-linear extension to every source in the four weighted spaces. The
decoded field and time derivative satisfy the four estimates and the weak
equations on the open tail. The wave on the solution has shift minus b, and
the wave on the test has shift plus b. Uniqueness concerns bounded extensions
agreeing with the compact test graph. -/
theorem existsUnique_backwardWaveSolution_of_physical_bounds :
    ∃! G : L² →L[ℝ] (L² × L²),
      (∀ z : backwardWaveTestSpace, G (Ltest z) = (Ztest z, DtTest z)) ∧
      closure (range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))) =
        (fun y ↦ G y).graph ∧
      ‖G‖ ≤ (∑ _ : ↥backwardWavePairs, 2 * Cphy) ∧
      ∀ y : L²,
        let F := backwardDecode W 1 y
        let z := backwardDecode W 0 (G y).1
        let v := backwardDecode W 1 (G y).2
        (∀ p : ↥backwardWavePairs,
          MemLp (fun q ↦ backwardCoordinateWeight W 0 p q • z q) 2 μ ∧
          MemLp (fun q ↦ backwardCoordinateWeight W 1 p q • v q) 2 μ ∧
          lpNorm (fun q ↦ backwardCoordinateWeight W 0 p q • z q) 2 μ +
            lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • v q) 2 μ ≤
            (2 * Cphy) * lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • F q) 2 μ) ∧
        (joint_hermitian_ae μ F → joint_hermitian_ae μ z ∧ joint_hermitian_ae μ v) ∧
        ∀ ψ : ST → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space) →
          (∫ q, ⟪backwardWaveSpatialFourier ψ q, v q⟫_ℂ ∂μ) =
            -(∫ q, ⟪backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative ψ) q, z q⟫_ℂ ∂μ) ∧
          (∫ q, ⟪backwardWaveSpatialFourier ψ q, F q⟫_ℂ ∂μ) =
            ∫ q, ⟪backwardWaveSpatialFourier (adjointWave ψ) q, z q⟫_ℂ ∂μ := by
  have hclosed := physical_elliptic_at_closed_tail hd helliptic
  have hellI : ∀ r ≥ a, ∃ e > 0, ∀ s ∈ Icc a r, ∀ x (u : Fin 3 → ℝ),
      e * (∑ i, u i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (u i * u j) :=
    fun _ _ ↦ ⟨ell, hell, fun s hs ↦ hclosed s hs.1⟩
  have hback := backward_physical_unweighted_test_pair_bounds b hB hd Bbase dbase hBbase hdbase
    hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic
  obtain ⟨G, ⟨hagree, hbound, _, hgraph, hnorm, hreal⟩, _⟩ :=
    existsUnique_backwardWavePhysicalInverse_of_unweighted_bound (C := fun _ ↦ Cphy)
      hh hδ ht hA ha b hB hd Bbase dbase hBbase hdbase hK hB_out hd_out hsymm hellI
      (fun _ _ ↦ (backwardPhysicalTestConstant_pos K b ell hM).le) hback
  refine ⟨G, ⟨hagree, hgraph, hnorm, ?_⟩, ?_⟩
  · intro y
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro p
      refine ⟨(backwardDecode_lp_rep hW hpos (loss := 0) (G y).1).1 p p.property,
        (backwardDecode_lp_rep hW hpos (loss := 1) (G y).2).1 p p.property, ?_⟩
      simpa only [backwardPhysicalTestBaseline, norm_backwardCoordinate_eq_lpNorm] using hbound p y
    · intro hf
      have hcongr {f g : ST → ℂ} (hf' : joint_hermitian_ae μ f) (hfg : f =ᵐ[μ] g) :
          joint_hermitian_ae μ g := by
        rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure] at hf' hfg ⊢
        exact hf'.congr hfg
      have he : joint_hermitian_ae μ (backwardEncode W 1 (backwardDecode W 1 y)) :=
        hf.backwardEncode W 1
      have hae := backwardEncode_decode_ae hpos (loss := 1) (u := (y : ST → ℂ))
      simpa only [backwardPhysicalTestBaseline] using hreal y (hcongr he hae)
    · intro ψ hψ hψc hsupp
      have hdψ : ContDiff ℝ ∞ (backwardWavePhysicalTimeDerivative ψ) :=
        (hψ.fderiv_right (by simp)).clm_apply contDiff_const
      have hdψc : HasCompactSupport (backwardWavePhysicalTimeDerivative ψ) :=
        hψc.fderiv_apply ℝ (1, 0)
      have hwψ : ContDiff ℝ ∞ (adjointWave ψ) :=
        contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB (-b)) hd hψ
      have hwψc : HasCompactSupport (adjointWave ψ) := hasCompactSupport_backwardTestWave _ _ _ hψc
      have hmoment (u : L²) (l : ℤ) (hl : l ≤ 1) (χ : ST → ℂ)
          (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :=
        (backwardWaveMoment_eq_integral_decode (γ := baseline) hh hδ ht hA ha hχ hχc hl u).2
      have ht' := backwardWaveMoment_time_of_graph hh hδ ht hA ha b hB hd hgraph y hψ hψc hsupp
      have hw' := backwardWaveMoment_wave_of_graph hh hδ ht hA ha b hB hd hsymm hgraph y hψ hψc hsupp
      have htphys := (hmoment (G y).2 1 le_rfl ψ hψ hψc).symm.trans
        (ht'.trans (congrArg Neg.neg (hmoment (G y).1 0 zero_le_one _ hdψ hdψc)))
      have hwphys := (hmoment y 1 le_rfl ψ hψ hψc).symm.trans
        (hw'.trans (hmoment (G y).1 0 zero_le_one _ hwψ hwψc))
      exact ⟨htphys, hwphys⟩
  · intro G' hG'
    have hdense := denseRange_backwardWaveEncodedRealLinear (γ := baseline) b hB hd hh hδ ht hA ha
      Bbase dbase hBbase hdbase hK hB_out hd_out hsymm hellI
    apply ContinuousLinearMap.ext
    exact congr_fun (hdense.equalizer G'.continuous G.continuous
      (funext fun z ↦ (hG'.1 z).trans (hagree z).symm))

end Physical

end NLW
