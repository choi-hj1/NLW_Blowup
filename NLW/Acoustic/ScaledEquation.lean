module

public import NLW.Acoustic.PhaseGraphMetric
public import NLW.Acoustic.PhaseOperator
public import NLW.Acoustic.GraphMetricLog
public import NLW.Acoustic.PhaseGraphJets
import NLW.Acoustic.PhaseGraphWave
import NLW.Acoustic.ScaledAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The exact scaled acoustic equation

The regular null chart gives the scaled graph identity (3.5) on both sides of the light cone and at
the light cone itself.
-/

public section

open Filter InnerProductSpace
open scoped ContDiff Topology

namespace NLW

/-- The right-hand side of equation (scaled), evaluated at fixed graph coordinates.
The metric numerator is extended in the angular argument by normalization.
Angular gradients and the Laplacian use the reference sphere of radius `J`. -/
@[expose] noncomputable def scaledAcousticGraphRhs (α L δ : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (a κ : ℝ) (ang : UnitSphere) : ℝ :=
  let p := (a, κ, (ang : Space))
  let H := phaseGraphMetricLift α L G
  let w := phaseGraphSlope α G
  let R := phaseGraphRadial G
  let J := nullSphereRadius (α * L)
  let b := nullAngularCoefficient (α * L) κ
  κ * fderiv ℝ R p (0, 1, 0) +
    (b / 2) * sphericalLaplaceAtRadius J (fun y => G (a, κ, y)) ang +
    2 * L / (1 - α * L * κ) +
    (α - 2 * α * L * κ / (1 - α * L * κ)) * R p -
    (1 - α * κ * R p) * (fderiv ℝ H p (0, 1, 0) / H p) +
    (α * b / (2 * H p)) * inner ℝ (phaseGraphAngularGradient J G a κ ang)
      (phaseGraphAngularGradient J H a κ ang) +
    ((1 + 2 * α) / 2) *
      (fderiv ℝ (fun u => H u / w u) p (1, 0, 0) + δ * (H p / w p))

private theorem fderiv_graph_eval {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) (u v : ℝ × ℝ × Space) :
    fderiv ℝ (fun y => fderiv ℝ G y v) p u = fderiv ℝ (fderiv ℝ G) p u v :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).fderiv u

/-- The radius-normalized angular logarithmic derivative, paired with the angular
gradient of the graph. The scalar phase coordinate is fixed in this contraction. -/
theorem inner_phaseGraphAngularGradient_metricLog {α L J a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} (hd : 1 - α * L * κ ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hH : 0 < phaseGraphMetricNumerator α L G a κ ang)
    (hw : 0 < phaseGraphSlope α G (a, κ, (ang : Space))) :
    let H := phaseGraphMetricLift α L G
    let w := phaseGraphSlope α G (a, κ, (ang : Space))
    let g := phaseGraphAngularGradient J G a κ ang
    inner ℝ g (phaseGraphAngularGradient J (phaseGraphMetricLog α L G) a κ ang) =
      inner ℝ g (phaseGraphAngularGradient J H a κ ang) /
        phaseGraphMetricNumerator α L G a κ ang + 2 * (α * ‖g‖ ^ 2) -
      2 * (α * inner ℝ g (phaseGraphAngularGradient J (phaseGraphPartialA G) a κ ang) / w) := by
  dsimp only
  let g := phaseGraphAngularGradient J G a κ ang
  let v : ℝ × ℝ × Space := (0, 0, g - inner ℝ (ang : Space) g • (ang : Space))
  have hy : (ang : Space) ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp ang.property).trans_ne one_ne_zero)
  have hHd := (contDiffAt_phaseGraphMetricLift hy hd
    (by simpa only [sphereNormalize_coe] using hG)).differentiableAt_one
  have hFd := (contDiffAt_phaseGraphMetricLog hd hG hH hw).differentiableAt_one
  have hGG : J⁻¹ * fderiv ℝ G (a, κ, (ang : Space)) v = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (inner_phaseGraphAngularGradient J (hG.differentiableAt (by simp)) g).symm
  rw [real_inner_comm (phaseGraphAngularGradient J (phaseGraphMetricLog α L G) a κ ang) g,
    inner_phaseGraphAngularGradient J hFd,
    real_inner_comm (phaseGraphAngularGradient J (phaseGraphMetricLift α L G) a κ ang) g,
    inner_phaseGraphAngularGradient J hHd,
    real_inner_comm (phaseGraphAngularGradient J (phaseGraphPartialA G) a κ ang) g,
    inner_phaseGraphAngularGradient J (differentiableAt_phaseGraphPartialA hG)]
  change J⁻¹ * fderiv ℝ (phaseGraphMetricLog α L G) (a, κ, (ang : Space)) v = _
  rw [fderiv_phaseGraphMetricLog_apply hd hG hH hw v, phaseGraphMetricLift_coe,
    fderiv_phaseGraphSlope_apply hG v, ← hGG]
  change _ * (_ + 2 * (0 + _) - _) = _
  ring

private theorem waveOperator_inverse_graph {α L T : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ}
    (hLam : 0 < α * L) (hLam₁ : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let y := (z.1, z.2, (ang : Space))
    let p := (a y, y.2)
    let κ := z.2
    let w := phaseGraphSlope α G p
    let H := phaseGraphMetricNumerator α L G p.1 κ ang
    let J := nullSphereRadius (α * L)
    let b := nullAngularCoefficient (α * L) κ
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let c := (α * L) * (T + ‖x‖) ^ 2
    let B := fderiv ℝ (fderiv ℝ G) p
    let lapG := sphericalLaplaceAtRadius J (fun v => G (p.1, κ, v)) ang
    let gradGGa := inner ℝ (phaseGraphAngularGradient J G p.1 κ ang)
      (phaseGraphAngularGradient J (phaseGraphPartialA G) p.1 κ ang)
    ContDiffAt ℝ 2 G p → ContDiffAt ℝ 2 a y →
    (∀ᶠ u in 𝓝 y, a u + α * G (a u, u.2) = u.1) →
    w ≠ 0 →
    waveOperator A (-T) x =
      phaseGraphScalarWave α L κ b w (phaseGraphRadial G p) H
        (B (0, 1, 0) (0, 1, 0)) (B (1, 0, 0) (0, 1, 0)) (B (1, 0, 0) (1, 0, 0))
        lapG gradGGa / (w * c) := by
  intro z ang y p κ w H J b A c B lapG gradGGa hG ha hgraph hw
  let R := phaseGraphRadial G p
  let Gκκ := B (0, 1, 0) (0, 1, 0)
  let Gaκ := B (1, 0, 0) (0, 1, 0)
  let Gaa := B (1, 0, 0) (1, 0, 0)
  let Ga := phaseGraphPartialA G
  have hc : c ≠ 0 := mul_ne_zero hLam.ne' (pow_ne_zero 2 hq.ne')
  let e := LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ Space
  have hG' : ContDiffAt ℝ 2 (G ∘ e) ((p.1, κ), (ang : Space)) :=
    hG.comp (f := e.toContinuousLinearMap) ((p.1, κ), (ang : Space))
      e.toContinuousLinearMap.contDiff.contDiffAt
  have h := scaled_phase_graph_waveOperator (α := α) hLam hLam₁ hq hx (G := G ∘ e) (a := a)
  -- Reassociate the wave formula's profile and its derivatives.
  have hderiv (u v : (ℝ × ℝ) × Space) (hu : DifferentiableAt ℝ G (e u)) :
      fderiv ℝ (G ∘ e) u v = fderiv ℝ G (e u) (e v) :=
    DFunLike.congr_fun (hu.hasFDerivAt.comp (f := e.toContinuousLinearMap) u
      e.toContinuousLinearMap.hasFDerivAt).fderiv v
  have hd₁ (v : (ℝ × ℝ) × Space) :
      fderiv ℝ (G ∘ e) ((p.1, κ), (ang : Space)) v = fderiv ℝ G p (e v) :=
    hderiv _ v (hG.differentiableAt (by simp))
  have hd₂ : ∀ u v : (ℝ × ℝ) × Space,
      fderiv ℝ (fderiv ℝ (G ∘ e)) ((p.1, κ), (ang : Space)) u v = B (e u) (e v) := by
    intro u v
    let P := ((p.1, κ), (ang : Space))
    have heq : (fun z => fderiv ℝ (G ∘ e) z v) =ᶠ[𝓝 P]
        (fun z => fderiv ℝ G (e z) (e v)) := by
      filter_upwards [e.continuous.continuousAt.eventually (hG.eventually (by simp))] with z hz
      exact hderiv z v (hz.differentiableAt (by simp))
    have hleft := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp P
      (hG'.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).fderiv
    have hright := (((ContinuousLinearMap.apply ℝ ℝ (e v)).hasFDerivAt.comp p
      (hG.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).comp P
      e.toContinuousLinearMap.hasFDerivAt).fderiv
    exact DFunLike.congr_fun (hleft.symm.trans (heq.fderiv_eq.trans hright)) u
  have hPa : (fun v : Space => fderiv ℝ (G ∘ e) ((p.1, κ), v) ((1, 0), 0)) =ᶠ[𝓝 (ang : Space)]
      (fun v => Ga (p.1, κ, v)) := by
    have hs : ContinuousAt (fun v : Space => (p.1, κ, v)) (ang : Space) :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [hs.eventually (hG.eventually (by simp))] with v hv
    exact hderiv ((p.1, κ), v) ((1, 0), 0) (hv.differentiableAt (by simp))
  have hGrad : sphericalGradientAtRadius J
      (fun v => fderiv ℝ (G ∘ e) ((p.1, κ), v) ((1, 0), 0)) ang =
      phaseGraphAngularGradient J Ga p.1 κ ang := by
    simp only [phaseGraphAngularGradient, sphericalGradientAtRadius, sphericalGradientAt,
      gradient, hPa.fderiv_eq]
  have hw' : 1 + α * fderiv ℝ (G ∘ e) ((p.1, κ), (ang : Space)) ((1, 0), 0) ≠ 0 := by
    rw [hd₁]
    exact hw
  specialize h ha hG' hw' hgraph
  dsimp only at h
  rw [hd₁, hd₁, hd₂, hd₂, hd₂, hGrad] at h
  have h' : w * (c * waveOperator A (-T) x) =
      phaseGraphScalarWave α L κ b w R H Gκκ Gaκ Gaa lapG gradGGa := h
  apply (eq_div_iff (mul_ne_zero hw hc)).2
  rw [mul_comm (waveOperator A (-T) x), mul_assoc]
  exact h'

/-- Equation (scaled) at a local inverse graph solution. All graph derivatives
are computed from the locally `C²` profile and no sign condition on `κ` is needed. -/
theorem scaled_acoustic_graph_eq {α L δ T : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1)
    (hq : 0 < T + ‖x‖) (hx : x ≠ 0) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let y := (z.1, z.2, (ang : Space))
    let p := (a y, y.2)
    let w := phaseGraphSlope α G p
    let H := phaseGraphMetricNumerator α L G p.1 z.2 ang
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    ContDiffAt ℝ 2 G p → ContDiffAt ℝ 2 a y →
    (∀ᶠ u in 𝓝 y, a u + α * G (a u, u.2) = u.1) →
    0 < w → 0 < H →
    H * phaseOperator α δ A (-T) x / (2 * w) =
      scaledAcousticGraphRhs α L δ G p.1 z.2 ang := by
  intro z ang y p w H A hG ha hgraph hw hH
  let κ := z.2
  let J := nullSphereRadius (α * L)
  let b := nullAngularCoefficient (α * L) κ
  let q := T + ‖x‖
  let c := (α * L) * q ^ 2
  let R := phaseGraphRadial G p
  let N := phaseGraphMetricLift α L G
  let F := phaseGraphMetricLog α L G
  let g := phaseGraphAngularGradient J G p.1 κ ang
  let Ga := phaseGraphPartialA G
  let B := fderiv ℝ (fderiv ℝ G) p
  let Gκ := fderiv ℝ G p (0, 1, 0)
  let Gκκ := B (0, 1, 0) (0, 1, 0)
  let Gaκ := B (1, 0, 0) (0, 1, 0)
  let Gaa := B (1, 0, 0) (1, 0, 0)
  let lapG := sphericalLaplaceAtRadius J (fun v => G (p.1, κ, v)) ang
  let gradGGa := inner ℝ g (phaseGraphAngularGradient J Ga p.1 κ ang)
  let Hκ := fderiv ℝ N p (0, 1, 0)
  let gradGH := inner ℝ g (phaseGraphAngularGradient J N p.1 κ ang)
  let Ha := phaseGraphScalarMetricDerivA α κ b R Gaκ gradGGa
  have hLam := mul_pos hα hL
  have hc : c ≠ 0 := mul_ne_zero hLam.ne' (pow_ne_zero 2 hq.ne')
  have hd : 1 - α * L * κ ≠ 0 := by
    change 1 - (α * L) * (nullPlaneCoords (α * L) T ‖x‖).2 ≠ 0
    rw [one_sub_mul_nullPlaneCoords_snd hLam.ne' hq.ne']
    exact (div_pos (mul_pos two_pos (norm_pos_iff.mpr hx)) hq).ne'
  have hN : N p = H := phaseGraphMetricLift_coe α L G p.1 κ ang
  have hang : (ang : Space) ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp ang.property).trans_ne one_ne_zero)
  have ha₁ : ContDiffAt ℝ 1 a y := ha.of_le (by simp)
  have hM : phaseLorentzSquare A (-T) x = H / (L * q ^ 2 * w ^ 2) :=
    (phaseGraph_lorentzSquare hα hL hLam₁ hq hx ha₁
      (hG.differentiableAt (by simp)) hw.ne' hgraph).1
  have hGaκ : fderiv ℝ Ga p (0, 1, 0) = Gaκ :=
    (fderiv_graph_eval hG (0, 1, 0) (1, 0, 0)).trans
      (hG.isSymmSndFDerivAt (by simp) _ _)
  have hHa : fderiv ℝ N p (1, 0, 0) = Ha := by
    have h := fderiv_phaseGraphNormalizedNumerator_phase hang hd
      (by simpa only [sphereNormalize_coe] using hG)
    simp only [sphereNormalize_coe] at h
    change fderiv ℝ N p (1, 0, 0) =
      4 * (1 - α * κ * R) * fderiv ℝ Ga p (0, 1, 0) - 2 * α * b * gradGGa at h
    rw [hGaκ] at h
    exact h
  have hRK : fderiv ℝ (phaseGraphRadial G) p (0, 1, 0) = 2 * Gκκ := by
    have he : DifferentiableAt ℝ (fun u => fderiv ℝ G u (0, 1, 0)) p :=
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1, 0)).differentiableAt.comp p
        (hG.fderiv_right (m := 1) le_rfl).differentiableAt_one)
    unfold phaseGraphRadial
    rw [fderiv_const_mul he, smul_apply, smul_eq_mul, fderiv_graph_eval hG]
  have hLog (v : ℝ × ℝ × Space) : fderiv ℝ F p v =
      fderiv ℝ N p v / H + 2 * (v.1 + α * fderiv ℝ G p v) -
        2 * (fderiv ℝ (phaseGraphSlope α G) p v / w) := by
    have he := fderiv_phaseGraphMetricLog_apply hd hG hH hw v
    change fderiv ℝ F p v = fderiv ℝ N p v / N p + 2 * (v.1 + α * fderiv ℝ G p v) -
      2 * (fderiv ℝ (phaseGraphSlope α G) p v / w) at he
    rwa [hN] at he
  have hLogA : fderiv ℝ F p (1, 0, 0) =
      phaseGraphScalarLogMetricDeriv H w Ha w (α * Gaa) := by
    rw [hLog, hHa,
      fderiv_phaseGraphSlope_phase hG]
    change Ha / H + 2 * w - 2 * ((α * Gaa) / w) = _
    unfold phaseGraphScalarLogMetricDeriv
    ring
  have hLogK : fderiv ℝ F p (0, 1, 0) =
      phaseGraphScalarLogMetricDeriv H w Hκ (α * Gκ) (α * Gaκ) := by
    rw [hLog, fderiv_phaseGraphSlope_radial hG, hGaκ]
    change Hκ / H + 2 * (0 + α * Gκ) - 2 * ((α * Gaκ) / w) = _
    unfold phaseGraphScalarLogMetricDeriv
    ring
  have hLogAng : inner ℝ g (phaseGraphAngularGradient J F p.1 κ ang) =
      phaseGraphScalarLogMetricDeriv H w gradGH (α * ‖g‖ ^ 2) (α * gradGGa) :=
    calc
      _ = gradGH / H + 2 * (α * ‖g‖ ^ 2) - 2 * ((α * gradGGa) / w) :=
        inner_phaseGraphAngularGradient_metricLog (J := J) hd hG hH hw
      _ = _ := by unfold phaseGraphScalarLogMetricDeriv; ring
  have hQuot : fderiv ℝ (fun u => N u / phaseGraphSlope α G u) p (1, 0, 0) =
      Ha / w - H * (α * Gaa) / w ^ 2 := by
    have he := fderiv_phaseGraph_numerator_div_slope_phase hd hG hw.ne'
    change fderiv ℝ (fun u => N u / phaseGraphSlope α G u) p (1, 0, 0) =
      (fderiv ℝ N p (1, 0, 0) * w - N p * fderiv ℝ (phaseGraphSlope α G) p (1, 0, 0)) /
        w ^ 2 at he
    rw [he, hN, hHa, fderiv_phaseGraphSlope_phase hG]
    change (Ha * w - H * (α * Gaa)) / w ^ 2 = _
    field_simp [hw.ne']
  have hWave := waveOperator_inverse_graph hLam hLam₁ hq hx hG ha hgraph hw.ne'
  have hPair : lorentzPair (fun t v => Real.log (phaseLorentzSquare A t v)) A (-T) x =
      phaseGraphScalarPair α κ b w R H
        (phaseGraphScalarLogMetricDeriv H w Ha w (α * Gaa))
        (phaseGraphScalarLogMetricDeriv H w Hκ (α * Gκ) (α * Gaκ))
        (phaseGraphScalarLogMetricDeriv H w gradGH (α * ‖g‖ ^ 2) (α * gradGGa)) / c := by
    have h := scaled_phaseGraph_lorentzPair_log hα hL hLam₁ hq hx ha₁ hG hw hH hgraph
    dsimp only at h
    change c * lorentzPair A (fun t v => Real.log (phaseLorentzSquare A t v)) (-T) x =
      (α * H / w ^ 2) * fderiv ℝ F p (1, 0, 0) -
      (2 * (1 - α * κ * R) / w) * fderiv ℝ F p (0, 1, 0) +
      (α * b / w) * inner ℝ g (phaseGraphAngularGradient J F p.1 κ ang) at h
    rw [hLogA, hLogK, hLogAng] at h
    apply (eq_div_iff hc).2
    rw [mul_comm _ c]
    have hsym : lorentzPair (fun t v => Real.log (phaseLorentzSquare A t v)) A (-T) x =
        lorentzPair A (fun t v => Real.log (phaseLorentzSquare A t v)) (-T) x := by
      unfold lorentzPair
      exact congrArg₂ (· - ·) (mul_comm _ _) (real_inner_comm _ _)
    rw [hsym]
    exact h
  change H * ((waveOperator A (-T) x +
    α * lorentzPair (fun t v => Real.log (phaseLorentzSquare A t v)) A (-T) x) /
    phaseLorentzSquare A (-T) x + (1 + 2 * α) * δ) / (2 * w) =
    κ * fderiv ℝ (phaseGraphRadial G) p (0, 1, 0) + (b / 2) * lapG +
      2 * L / (1 - α * L * κ) + (α - 2 * α * L * κ / (1 - α * L * κ)) * R -
      (1 - α * κ * R) * (Hκ / N p) + (α * b / (2 * N p)) * gradGH +
      ((1 + 2 * α) / 2) *
        (fderiv ℝ (fun u => N u / phaseGraphSlope α G u) p (1, 0, 0) + δ * (N p / w))
  rw [hM, hWave, hPair, hRK, hQuot, hN]
  exact scaled_acoustic_phase_algebra (bJ := b) (δ := δ) (Ga := Ga p) (Gκ := Gκ)
    (Gκκ := Gκκ) (Gaκ := Gaκ) (Gaa := Gaa) (lapG := lapG) (gradGG := ‖g‖ ^ 2)
    (gradGGa := gradGGa) (Hκ := Hκ) (gradGH := gradGH) hα.ne' hL.ne' hq.ne' hd hw.ne' hH.ne'

/-- The scaled graph equation vanishes exactly when the Cartesian acoustic
current of the reparametrized inverse phase has zero divergence. -/
theorem acoustic_phase_divergence_eq_zero_iff_scaled_graph_rhs {α L δ T : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ} {Φ : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1)
    (hq : 0 < T + ‖x‖) (hx : x ≠ 0) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let y := (z.1, z.2, (ang : Space))
    let p := (a y, y.2)
    let w := phaseGraphSlope α G p
    let H := phaseGraphMetricNumerator α L G p.1 z.2 ang
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    ContDiffAt ℝ 2 G p → ContDiffAt ℝ 2 a y →
    (∀ᶠ u in 𝓝 y, a u + α * G (a u, u.2) = u.1) →
    0 < w → 0 < H →
    (∀ᶠ u in 𝓝 (A (-T) x), HasDerivAt Φ (Real.exp (δ * u)) u) →
    (acousticPhaseDivergence α (fun t v => Φ (A t v)) (-T) x = 0 ↔
      scaledAcousticGraphRhs α L δ G p.1 z.2 ang = 0) := by
  intro z ang y p w H A hG ha hgraph hw hH hΦ
  have hLam := mul_pos hα hL
  have ha₁ : ContDiffAt ℝ 1 a y := ha.of_le (by simp)
  have hM := (phaseGraph_lorentzSquare hα hL hLam₁ hq hx ha₁
    (hG.differentiableAt (by simp)) hw.ne' hgraph).2.mpr hH
  let e := (LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ Space).toContinuousLinearMap
  have hChart : ContDiffAt ℝ 2 (phaseGraphChartProfile a Prod.fst) (z, (ang : Space)) :=
    ha.comp (f := e) (z, (ang : Space)) e.contDiff.contDiffAt
  have hA : ContDiffAt ℝ 2 (Function.uncurry A) (-T, x) :=
    contDiffAt_nullPullback hLam.ne' hq hx hChart
  rw [acoustic_phase_divergence_eq_zero_iff hA hM hΦ]
  have heq := scaled_acoustic_graph_eq (δ := δ) hα hL hLam₁ hq hx hG ha hgraph hw hH
  change H * phaseOperator α δ A (-T) x / (2 * w) =
    scaledAcousticGraphRhs α L δ G p.1 z.2 ang at heq
  rw [← heq]
  constructor
  · intro h
    rw [h, mul_zero, zero_div]
  · intro h
    by_contra hn
    exact (div_ne_zero (mul_ne_zero hH.ne' hn) (mul_ne_zero two_ne_zero hw.ne')) h

/-- A locally `C²` graph with positive slope and metric numerator has a local
inverse phase through the specified graph point that satisfies equation (scaled). -/
theorem exists_phase_graph_inverse_at_with_scaled_equation {α L δ T a₀ : ℝ} {x : Space}
    {G : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1)
    (hq : 0 < T + ‖x‖) (hx : x ≠ 0) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let y := (z.1, z.2, (ang : Space))
    let p := (a₀, y.2)
    let w := phaseGraphSlope α G p
    let H := phaseGraphMetricNumerator α L G a₀ z.2 ang
    ContDiffAt ℝ 2 G p → a₀ + α * G p = z.1 → 0 < w → 0 < H →
    ∃ a : ℝ × ℝ × Space → ℝ,
      let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
      a y = a₀ ∧ ContDiffAt ℝ 2 a y ∧
      (∀ᶠ u in 𝓝 y, a u + α * G (a u, u.2) = u.1) ∧
      H * phaseOperator α δ A (-T) x / (2 * w) =
        scaledAcousticGraphRhs α L δ G a₀ z.2 ang := by
  intro z ang y p w H hG hbase hw hH
  obtain ⟨a, ha₀, ha, hgraph, _⟩ :=
    exists_phase_graph_inverse_at (by simp) hG hbase hw.ne'
  have hp : (a y, y.2) = p := by rw [ha₀]
  have hG' : ContDiffAt ℝ 2 G (a y, y.2) := hp.symm ▸ hG
  have hw' : 0 < phaseGraphSlope α G (a y, y.2) := hp.symm ▸ hw
  have hH' : 0 < phaseGraphMetricNumerator α L G (a y) z.2 ang := by rwa [ha₀]
  refine ⟨a, ha₀, ha, hgraph, ?_⟩
  have heq := scaled_acoustic_graph_eq (δ := δ) hα hL hLam₁ hq hx hG' ha hgraph hw' hH'
  change phaseGraphMetricNumerator α L G (a y) z.2 ang *
    phaseOperator α δ (nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)) (-T) x /
      (2 * phaseGraphSlope α G (a y, y.2)) = scaledAcousticGraphRhs α L δ G (a y) z.2 ang at heq
  rwa [ha₀] at heq

end NLW
