module

public import NLW.Acoustic.FullWave
public import NLW.Acoustic.GraphTrialInverseNormalization
public import NLW.Acoustic.GraphTrialAdjoint
public import NLW.Acoustic.TrialSmoothDifference
import NLW.Scalar.CurrentDomination
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Moving phase surfaces for the graph trial -/

public section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

/-- Varying the graph by `τ H φ` at fixed physical coordinates differentiates
only the implicit phase on the left and leaves the similarity time fixed. -/
theorem hasDerivAt_moving_phase_graph {ψ φ : ST → ℝ} {a : ℝ → ℝ}
    {h δ s : ℝ} {y : Space} (ha : DifferentiableAt ℝ a 0)
    (hψ : DifferentiableAt ℝ ψ (a 0, y))
    (hw : phaseGraphSlope 1 ψ (a 0, y) ≠ 0)
    (hφ : DifferentiableAt ℝ (fun r ↦ φ (r, y)) (a 0))
    (hgraph : ∀ᶠ τ in 𝓝 0, a τ + ψ (a τ, y) +
      τ * (acousticScale h δ (a τ) * φ (a τ, y)) = s) :
    HasDerivAt a (-(acousticScale h δ (a 0) * φ (a 0, y)) /
      phaseGraphSlope 1 ψ (a 0, y)) 0 := by
  have hpair : HasDerivAt (fun τ : ℝ ↦ (a τ, y)) (deriv a 0, (0 : Space)) 0 :=
    ha.hasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) y)
  have hp := hψ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair
  have hscale : Differentiable ℝ (acousticScale h δ) := by
    unfold acousticScale
    fun_prop
  have hcont : DifferentiableAt ℝ (fun τ ↦ acousticScale h δ (a τ) * φ (a τ, y)) 0 :=
    (hscale.differentiableAt.comp 0 ha).mul (hφ.comp 0 ha)
  have hv := (hasDerivAt_id' (0 : ℝ)).mul hcont.hasDerivAt
  have hzero := ((ha.hasDerivAt.add hp).add hv).congr_of_eventuallyEq
    (hgraph.mono fun _ he ↦ he.symm)
  have eq0 := hzero.unique (hasDerivAt_const 0 s)
  simp only [one_mul, zero_mul, add_zero] at eq0
  change deriv a 0 + fderiv ℝ ψ (a 0, y) (deriv a 0, 0) +
    acousticScale h δ (a 0) * φ (a 0, y) = 0 at eq0
  have hvect : (deriv a 0, (0 : Space)) = deriv a 0 • ((1, 0) : ST) := by simp
  rw [hvect, map_smul, smul_eq_mul] at eq0
  refine ha.hasDerivAt.congr_deriv ((eq_div_iff hw).mpr ?_)
  unfold phaseGraphSlope
  linarith only [eq0]

/-- The implicit graph branch is jointly smooth in the physical similarity
coordinates and the graph parameter. In particular the fixed-point velocity
comes from an actual smooth family of inverse phases. -/
theorem exists_moving_phase_graph_branch {n : ℕ∞ω} {ψ φ : ST → ℝ}
    {h δ b : ℝ} {y : Space} (hn : n ≠ 0)
    (hψ : ContDiffAt ℝ n ψ (b, y)) (hφ : ContDiffAt ℝ n φ (b, y))
    (hw : phaseGraphSlope 1 ψ (b, y) ≠ 0) :
    let s := b + ψ (b, y)
    ∃ a : ℝ × (Space × ℝ) → ℝ, a (s, (y, 0)) = b ∧ ContDiffAt ℝ n a (s, (y, 0)) ∧
      (∀ᶠ q : ℝ × (Space × ℝ) in 𝓝 (s, (y, 0)),
        a q + ψ (a q, q.2.1) + q.2.2 *
          (acousticScale h δ (a q) * φ (a q, q.2.1)) = q.1) ∧
      HasDerivAt (fun τ ↦ a (s, (y, τ)))
        (-(acousticScale h δ b * φ (b, y)) / phaseGraphSlope 1 ψ (b, y)) 0 := by
  intro s
  let G (q : ℝ × (Space × ℝ)) := ψ (q.1, q.2.1) +
    q.2.2 * (acousticScale h δ q.1 * φ (q.1, q.2.1))
  have hsmooth : ContDiff ℝ n (acousticScale h δ) := by unfold acousticScale; fun_prop
  have hπ : ContDiffAt ℝ n (fun q : ℝ × (Space × ℝ) ↦ (q.1, q.2.1)) (b, (y, 0)) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  have hG : ContDiffAt ℝ n G (b, (y, 0)) :=
    (hψ.comp (b, (y, 0)) hπ).add (contDiffAt_snd.snd.mul
      ((hsmooth.contDiffAt.comp _ contDiffAt_fst).mul (hφ.comp (b, (y, 0)) hπ)))
  have hdG := (hG.differentiableAt hn).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_id' b).prodMk (hasDerivAt_const b (y, (0 : ℝ))))
  have hdψ := (hψ.differentiableAt hn).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_id' b).prodMk (hasDerivAt_const b y))
  have hdG' : HasDerivAt (fun r ↦ ψ (r, y))
      (fderiv ℝ G (b, (y, 0)) (1, 0)) b := by
    simpa only [Function.comp_def, G, zero_mul, add_zero] using hdG
  have hd := hdG'.unique hdψ
  have hwG : phaseGraphSlope 1 G (b, (y, 0)) ≠ 0 := by
    unfold phaseGraphSlope at hw ⊢
    rw [hd]
    exact hw
  obtain ⟨a, ha, haC, hgraph, _⟩ := exists_phase_graph_inverse_at hn hG
    (s₀ := s) (by simp only [G, s, zero_mul, add_zero, one_mul]) hwG
  have hlocal : ∀ᶠ q : ℝ × (Space × ℝ) in 𝓝 (s, (y, 0)),
      a q + ψ (a q, q.2.1) + q.2.2 * (acousticScale h δ (a q) * φ (a q, q.2.1)) = q.1 := by
    simpa only [G, add_assoc, one_mul] using hgraph
  refine ⟨a, ha, haC, hlocal, ?_⟩
  let A := fun τ : ℝ ↦ a (s, (y, τ))
  have hslice : ContDiffAt ℝ n (fun τ : ℝ ↦ (s, (y, τ))) 0 :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hA : DifferentiableAt ℝ A 0 := (haC.comp 0 hslice).differentiableAt hn
  have hA₀ : A 0 = b := ha
  have hmove := hslice.continuousAt.eventually hlocal
  have hp := hasDerivAt_moving_phase_graph (h := h) (δ := δ) hA
    (by rw [hA₀]; exact hψ.differentiableAt hn)
    (by rw [hA₀]; exact hw)
    (by
      rw [hA₀]
      exact (hφ.differentiableAt hn).comp b (differentiableAt_id.prodMk (differentiableAt_const y)))
    hmove
  simpa only [hA₀] using hp

/-- The fast clock cancels the scale in the velocity of the inverse phase. -/
theorem hasDerivAt_moving_phase_clock {a : ℝ → ℝ} {h δ w v : ℝ}
    (hh : 0 < h) (ha : HasDerivAt a (-(acousticScale h δ (a 0) * v) / w) 0) :
    HasDerivAt (fun τ ↦ acousticFastPhase h δ (a τ)) (-v / w) 0 := by
  refine ((hasDerivAt_acoustic_fast_phase hh (a 0)).scomp 0 ha).congr_deriv ?_
  have hH : acousticScale h δ (a 0) ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  simp only [smul_eq_mul]
  rw [div_mul_eq_mul_div, neg_mul, mul_comm (acousticScale h δ (a 0)) v,
    mul_assoc, mul_inv_cancel₀ hH, mul_one]

/-- The leading waveform is held fixed on the product of the slow and fast
coordinates. The variation at a fixed physical point is its directional
derivative along the moving inverse phase and clock. -/
theorem hasDerivAt_moving_phase_waveform {V : ST × ℝ → ℝ} {a : ℝ → ℝ}
    {h δ w φ : ℝ} {y : Space} (hh : 0 < h)
    (ha : HasDerivAt a (-(acousticScale h δ (a 0) * φ) / w) 0)
    (hV : DifferentiableAt ℝ V ((a 0, y), acousticFastPhase h δ (a 0))) :
    HasDerivAt (fun τ ↦ V ((a τ, y), acousticFastPhase h δ (a τ)))
      (fderiv ℝ V ((a 0, y), acousticFastPhase h δ (a 0))
        ((-(acousticScale h δ (a 0) * φ) / w, 0), -φ / w)) 0 :=
  hV.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((ha.prodMk (hasDerivAt_const (0 : ℝ) y)).prodMk (hasDerivAt_moving_phase_clock hh ha))

/-- The corrected graph contributes its full acoustic derivative, with the
variation shifted by `δ` because it is multiplied by the physical scale. -/
theorem hasDerivAt_graphTrialAcoustic_moving_surface {α δ h : ℝ}
    {ψ φ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ 2 ψ z) (hφ : ContDiffAt ℝ 2 φ z)
    (hs : 1 + (trialDegreeJet δ (fun i : Fin 4 ↦ (spacetimeBasisDirection i).1)
      trialChartDirection 0 ψ z).2.1 0 ≠ 0)
    (hm : let j := trialDegreeJet δ (fun i : Fin 4 ↦ (spacetimeBasisDirection i).1) trialChartDirection 0 ψ z
      trialAcousticMassSq (z, j.1, j.2.1) ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ graphTrialAcoustic α δ
      (fun q : Point ↦ ψ q.1 + τ * (acousticScale h δ q.1.1 * φ q.1)) (z, 0))
      (acousticScale h δ z.1 * graphTrialShiftedPhaseLinearization α δ δ ψ φ z) 0 := by
  have hd := hasDerivAt_graphTrialAcoustic_centered (α := α) (δ := δ) (γ := δ)
    (c := acousticScale h δ z.1) hψ hφ hs hm
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro τ
  apply congrArg (fun g : Point → ℝ ↦ graphTrialAcoustic α δ g (z, 0))
  funext q
  symm
  simp only [acousticScale]
  rw [show -δ * (q.1.1 - z.1) = δ * z.1 + -δ * q.1.1 by ring, Real.exp_add,
    show -δ * z.1 = -(δ * z.1) by ring, Real.exp_neg]
  field_simp

/-- The normalized scalar-wave residual with its oscillator angle kept as a
separate argument. Slow derivatives in the drift and wave fix that angle. -/
@[expose] noncomputable def movingSurfaceProfileResidual (p : ℕ) (h δ : ℝ)
    (a : ℝ → Space → ℝ) (V : ST × ℝ → ℝ) (t : ℝ) (x : Space) (θ : ℝ) : ℝ :=
  let H := acousticScale h δ (a t x)
  let M := phaseLorentzSquare a t x
  let A := acousticAmplitude p h δ a
  let Vθ := fun s y ↦ profileFastDeriv V ((s, y), θ)
  profileFastDeriv (profileFastDeriv V) ((t, x), θ) + V ((t, x), θ) ^ p +
    H * (2 * (lorentzPair Vθ a t x / M) +
      phaseOperator (2 / ((p : ℝ) - 1)) δ a t x * Vθ t x) +
    H ^ 2 * (waveOperator (fun s y ↦ A s y * V ((s, y), θ)) t x / (M * A t x))

/-- Evaluation of the independent-angle expression gives the physical wave
residual. This identity holds separately for every member of a graph path. -/
theorem scalar_wave_eq_movingSurfaceProfileResidual {p : ℕ} {h δ : ℝ}
    {a : ℝ → Space → ℝ} {V : ST × ℝ → ℝ} {t : ℝ} {x : Space}
    (hp : 1 < p) (hh : 0 < h) (ha : ContDiffAt ℝ 3 (Function.uncurry a) (t, x))
    (hm : 0 < phaseLorentzSquare a t x)
    (hV : ContDiffAt ℝ 2 V ((t, x), acousticFastPhase h δ (a t x))) :
    let H := acousticScale h δ (a t x)
    let M := phaseLorentzSquare a t x
    let A := acousticAmplitude p h δ a
    let u := fun s y ↦ A s y * V ((s, y), acousticFastPhase h δ (a s y))
    waveOperator u t x + u t x ^ p =
      (M * A t x / H ^ 2) *
        movingSurfaceProfileResidual p h δ a V t x (acousticFastPhase h δ (a t x)) := by
  dsimp only
  have hH : acousticScale h δ (a t x) ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hA : acousticAmplitude p h δ a t x ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos hm (pow_pos (mul_pos hh (Real.exp_pos _)) 2)) _).ne'
  have hnorm := normalized_scalar_wave_profile hp hh ha hm hV
  change _ = movingSurfaceProfileResidual p h δ a V t x _ at hnorm
  rw [← hnorm]
  field_simp [hH, hm.ne', hA]

/-- The logarithmic derivative of the physical prefactor
`(m / H) ^ β`. The physical residual takes `β = 2 + α` and the
amplitude takes `β = α`. -/
theorem hasDerivAt_moving_surface_prefactor {m a : ℝ → ℝ} {dm da h δ : ℝ}
    (hh : 0 < h) (hm₀ : 0 < m 0)
    (hm : HasDerivAt m dm 0) (ha : HasDerivAt a da 0) (β : ℝ) :
    HasDerivAt (fun τ ↦ (m τ / acousticScale h δ (a τ)) ^ β)
      ((m 0 / acousticScale h δ (a 0)) ^ β * ((dm / m 0 + da * δ) * β)) 0 := by
  have he : (fun τ ↦ Real.exp ((Real.log (m τ) + a τ * δ - Real.log h) * β))
      =ᶠ[𝓝 0] fun τ ↦ (m τ / acousticScale h δ (a τ)) ^ β := by
    filter_upwards [continuousAt_const.eventually_lt hm.continuousAt hm₀] with τ hτ
    have hhτ : 0 < acousticScale h δ (a τ) := mul_pos hh (Real.exp_pos _)
    rw [Real.rpow_def_of_pos (div_pos hτ hhτ), Real.log_div hτ.ne' hhτ.ne',
      acousticScale, Real.log_mul hh.ne' (Real.exp_ne_zero _), Real.log_exp]
    congr 2
    ring
  have hd := ((((hm.log hm₀.ne').add (ha.mul_const δ)).sub_const (Real.log h)).mul_const β).exp
  apply (hd.congr_of_eventuallyEq he.symm).congr_deriv
  rw [Pi.add_apply]
  exact congrArg (fun q : ℝ ↦ q * ((dm / m 0 + da * δ) * β)) he.eq_of_nhds

/-- Differentiation of a parameter-dependent residual with independent
evaluation variables separates the fixed-coordinate derivative, the evaluation
derivative, and the derivative of the physical prefactor. -/
theorem hasDerivAt_movingSurfaceResidual_product
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ × E → ℝ} {q : ℝ → E} {A : ℝ → ℝ} {dq : E} {dA : ℝ}
    (hR : DifferentiableAt ℝ R (0, q 0)) (hq : HasDerivAt q dq 0)
    (hA : HasDerivAt A dA 0) :
    HasDerivAt (fun τ ↦ A τ * R (τ, q τ))
      (dA * R (0, q 0) + A 0 *
        (fderiv ℝ R (0, q 0) (1, 0) + fderiv ℝ R (0, q 0) (0, dq))) 0 := by
  have hpath := (hasDerivAt_id' (0 : ℝ)).prodMk hq
  have hd := hR.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
  have hv : ((1 : ℝ), dq) = ((1 : ℝ), (0 : E)) + (0, dq) := by simp
  rw [hv, map_add] at hd
  exact hA.mul hd

/-- Differentiate the physical residual at a fixed Cartesian point using the
independent-angle normalized equation. The partial derivative in the graph
parameter is taken before evaluation at the fast clock. -/
theorem hasDerivAt_scalar_wave_of_movingSurfaceProfileResidual {p : ℕ} {h δ t : ℝ}
    {x : Space} {a : ℝ → ℝ → Space → ℝ} {V : ℝ → ST × ℝ → ℝ} {da dQ : ℝ}
    (hp : 1 < p) (hh : 0 < h)
    (ha : HasDerivAt (fun τ ↦ a τ t x) da 0)
    (hreg : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 (Function.uncurry (a τ)) (t, x) ∧
      0 < phaseLorentzSquare (a τ) t x ∧
      ContDiffAt ℝ 2 (V τ) ((t, x), acousticFastPhase h δ (a τ t x))) :
    let A τ := acousticAmplitude p h δ (a τ)
    let Q τ := phaseLorentzSquare (a τ) t x * A τ t x / acousticScale h δ (a τ t x) ^ 2
    let θ τ := acousticFastPhase h δ (a τ t x)
    let R (r : ℝ × ℝ) := movingSurfaceProfileResidual p h δ (a r.1) (V r.1) t x r.2
    let u τ s y := A τ s y * V τ ((s, y), acousticFastPhase h δ (a τ s y))
    HasDerivAt Q dQ 0 → DifferentiableAt ℝ R (0, θ 0) →
      HasDerivAt (fun τ ↦ waveOperator (u τ) t x + u τ t x ^ p)
        (dQ * R (0, θ 0) + Q 0 * (fderiv ℝ R (0, θ 0) (1, 0) +
          fderiv ℝ R (0, θ 0) (0, da * (acousticScale h δ (a 0 t x))⁻¹))) 0 := by
  intro A Q θ R u hQ hR
  have hθ : HasDerivAt θ (da * (acousticScale h δ (a 0 t x))⁻¹) 0 :=
    by simpa only [smul_eq_mul, Function.comp_def, θ] using
      ((hasDerivAt_acoustic_fast_phase (δ := δ) hh (a 0 t x)).scomp (0 : ℝ) ha)
  apply (hasDerivAt_movingSurfaceResidual_product hR hθ hQ).congr_of_eventuallyEq
  filter_upwards [hreg] with τ hτ
  exact scalar_wave_eq_movingSurfaceProfileResidual hp hh hτ.1 hτ.2.1 hτ.2.2

private noncomputable def surfacePartial (d : ℝ × ST) (F : ℝ × ST → ℝ)
    (q : ℝ × ST) : ℝ :=
  fderiv ℝ F q d

private theorem contDiffAt_surfacePartial {F : ℝ × ST → ℝ} {q : ℝ × ST} {n : ℕ∞ω}
    (hF : ContDiffAt ℝ (n + 1) F q) (d : ℝ × ST) : ContDiffAt ℝ n (surfacePartial d F) q :=
  (hF.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem surfacePartial_swap {F : ℝ × ST → ℝ} {q : ℝ × ST}
    (hF : ContDiffAt ℝ 2 F q) (v w : ℝ × ST) :
    surfacePartial v (surfacePartial w F) q = surfacePartial w (surfacePartial v F) q := by
  have he (i j : ℝ × ST) :
      surfacePartial i (surfacePartial j F) q = fderiv ℝ (fderiv ℝ F) q i j := by
    unfold surfacePartial
    rw [fderiv_clm_apply ((hF.fderiv_right (m := 1) le_rfl).differentiableAt (by simp))
      (differentiableAt_const (c := j))]
    simp
  rw [he, he]
  exact hF.isSymmSndFDerivAt (by simp) _ _

private theorem surface_slice_second_eq {F : ℝ × ST → ℝ} {τ : ℝ} {z v : ST}
    (hF : ContDiffAt ℝ 2 F (τ, z)) :
    fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ F (τ, r)) q v) z v =
      surfacePartial (0, v) (surfacePartial (0, v) F) (τ, z) := by
  have hi (q : ST) := (hasFDerivAt_const (𝕜 := ℝ) τ q).prodMk (hasFDerivAt_id q)
  have hfirst : (fun q ↦ fderiv ℝ (fun r ↦ F (τ, r)) q v) =ᶠ[𝓝 z]
      fun q ↦ surfacePartial (0, v) F (τ, q) := by
    have hnear := (hi z).continuousAt.eventually (hF.eventually (by simp))
    filter_upwards [hnear] with q hq
    have hd := (hq.differentiableAt (by simp)).hasFDerivAt.comp q (hi q)
    exact DFunLike.congr_fun hd.fderiv v
  rw [hfirst.fderiv_eq]
  have hd := ((contDiffAt_surfacePartial (n := 1) hF (0, v)).differentiableAt (by simp)).hasFDerivAt.comp z (hi z)
  exact DFunLike.congr_fun hd.fderiv v

/-- At a fixed physical point, differentiation of the wave residual gives
the linearization applied to the actual field variation. The wave term uses
commutation of the parameter derivative with both Cartesian derivatives. -/
theorem hasDerivAt_scalar_wave_moving_surface_linearization {p : ℕ}
    {U : ℝ × ST → ℝ} {t : ℝ} {x : Space} (hU : ContDiffAt ℝ 3 U (0, (t, x))) :
    let u τ s y := U (τ, (s, y))
    let d s y := fderiv ℝ U (0, (s, y)) (1, 0)
    HasDerivAt (fun τ ↦ waveOperator (u τ) t x + u τ t x ^ p)
      (waveOperator d t x + (p : ℝ) * u 0 t x ^ (p - 1) * d t x) 0 := by
  intro u d
  let z : ST := (t, x)
  let e : ℝ × ST := (1, 0)
  have hi : HasDerivAt (fun τ : ℝ ↦ (τ, z)) e 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hd (v : ST) : HasDerivAt
      (fun τ ↦ surfacePartial (0, v) (surfacePartial (0, v) U) (τ, z))
      (surfacePartial (0, v) (surfacePartial (0, v) (surfacePartial e U)) (0, z)) 0 := by
    have hv := contDiffAt_surfacePartial (n := 2) hU (0, v)
    have hvv := contDiffAt_surfacePartial (n := 1) hv (0, v)
    have h₁ := (hvv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
    have hswap : surfacePartial e (surfacePartial (0, v) U) =ᶠ[𝓝 (0, z)]
        surfacePartial (0, v) (surfacePartial e U) :=
      (hU.eventually (by simp)).mono fun _ hq ↦ surfacePartial_swap (hq.of_le (by norm_num)) e (0, v)
    refine h₁.congr_deriv ((surfacePartial_swap hv e (0, v)).trans ?_)
    change fderiv ℝ (surfacePartial e (surfacePartial (0, v) U)) (0, z) (0, v) =
      fderiv ℝ (surfacePartial (0, v) (surfacePartial e U)) (0, z) (0, v)
    rw [hswap.fderiv_eq]
  have hwave (τ : ℝ) (hq : ContDiffAt ℝ 2 U (τ, z)) :
      waveOperator (u τ) t x =
        graphWaveTrace (fun v ↦ surfacePartial (0, v) (surfacePartial (0, v) U) (τ, z)) := by
    have hc : ContDiffAt ℝ 2 (Function.uncurry (u τ)) z :=
      hq.comp z (contDiffAt_const.prodMk contDiffAt_id)
    rw [waveOperator_eq_directional_trace hc, graphWaveTrace]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg₂ (· - ·) (surface_slice_second_eq hq) (Finset.sum_congr rfl fun _ _ ↦
      surface_slice_second_eq hq)
  have hdwave :
      waveOperator d t x = graphWaveTrace (fun v ↦
        surfacePartial (0, v) (surfacePartial (0, v) (surfacePartial e U)) (0, z)) := by
    have hde := contDiffAt_surfacePartial (n := 2) hU e
    have hc : ContDiffAt ℝ 2 (Function.uncurry d) z :=
      hde.comp z (contDiffAt_const.prodMk contDiffAt_id)
    rw [waveOperator_eq_directional_trace hc, graphWaveTrace]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg₂ (· - ·) (surface_slice_second_eq hde) (Finset.sum_congr rfl fun _ _ ↦
      surface_slice_second_eq hde)
  have htrace := (hd (1, 0)).sub (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hd (0, EuclideanSpace.basisFun (Fin 3) ℝ i))
  have hU₁ : HasDerivAt (fun τ ↦ u τ t x) (d t x) 0 :=
    (hU.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
  rw [hdwave]
  have h := htrace.add (hU₁.fun_pow p)
  apply h.congr_of_eventuallyEq
  filter_upwards [hi.continuousAt.eventually (hU.eventually (by simp))] with τ hτ
  simpa only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.add_apply]
    using congrArg (fun r : ℝ ↦ r + u τ t x ^ p) (hwave τ (hτ.of_le (by norm_num)))

/-- The normalized physical linearization is the independent-angle
differential plus the clock and prefactor terms. Here the field variation is
the parameter derivative of the physical waveform constructed from the phase. -/
theorem normalized_scalar_wave_moving_surface_identity {p : ℕ} {h δ t : ℝ}
    {x : Space} {a : ℝ → ℝ → Space → ℝ} {V : ℝ → ST × ℝ → ℝ} {da dQ : ℝ}
    (hp : 1 < p) (hh : 0 < h)
    (ha : HasDerivAt (fun τ ↦ a τ t x) da 0)
    (hreg : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 (Function.uncurry (a τ)) (t, x) ∧
      0 < phaseLorentzSquare (a τ) t x ∧
      ContDiffAt ℝ 2 (V τ) ((t, x), acousticFastPhase h δ (a τ t x))) :
    let A τ := acousticAmplitude p h δ (a τ)
    let Q τ := phaseLorentzSquare (a τ) t x * A τ t x / acousticScale h δ (a τ t x) ^ 2
    let θ τ := acousticFastPhase h δ (a τ t x)
    let R (r : ℝ × ℝ) := movingSurfaceProfileResidual p h δ (a r.1) (V r.1) t x r.2
    let U (r : ℝ × ST) := A r.1 r.2.1 r.2.2 *
      V r.1 (r.2, acousticFastPhase h δ (a r.1 r.2.1 r.2.2))
    let d s y := fderiv ℝ U (0, (s, y)) (1, 0)
    HasDerivAt Q dQ 0 → DifferentiableAt ℝ R (0, θ 0) →
      ContDiffAt ℝ 3 U (0, (t, x)) →
    (waveOperator d t x + (p : ℝ) * U (0, (t, x)) ^ (p - 1) * d t x) / Q 0 =
      fderiv ℝ R (0, θ 0) (1, 0) +
        fderiv ℝ R (0, θ 0) (0, da * (acousticScale h δ (a 0 t x))⁻¹) +
        (dQ / Q 0) * R (0, θ 0) := by
  intro A Q θ R U d hQ hR hU
  have hd := hasDerivAt_scalar_wave_moving_surface_linearization (p := p) hU
  have he := hasDerivAt_scalar_wave_of_movingSurfaceProfileResidual hp hh ha hreg hQ hR
  have hdiff := hd.unique he
  have hM := hreg.self_of_nhds.2.1
  have hH := mul_pos hh (Real.exp_pos (-δ * a 0 t x))
  have hA : 0 < A 0 t x := Real.rpow_pos_of_pos (div_pos hM (pow_pos hH 2)) _
  have hQ₀ : 0 < Q 0 := div_pos (mul_pos hM hA) (pow_pos hH 2)
  change (waveOperator d t x + (p : ℝ) * U (0, (t, x)) ^ (p - 1) * d t x) = _ at hdiff
  rw [hdiff]
  change (dQ * R (0, θ 0) + Q 0 * _) / Q 0 = _
  field_simp [hQ₀.ne']; ring

/-- Conjugating the scale-shifted acoustic derivative by another exponential
adds the two shifts, at any smooth corrected graph. -/
theorem graphTrialShiftedPhaseLinearization_exp_mul (α δ γ β : ℝ)
    (ψ : ST → ℝ) {φ : ST → ℝ} {z : ST} (hφ : ContDiffAt ℝ 2 φ z) :
    Real.exp (β * z.1) * graphTrialShiftedPhaseLinearization α δ γ ψ
        (fun r ↦ Real.exp (-β * r.1) * φ r) z =
      graphTrialShiftedPhaseLinearization α δ (γ + β) ψ φ z := by
  have hweighted : ContDiffAt ℝ 2 (fun r : ST ↦ Real.exp (-β * r.1) * φ r) z :=
    (contDiffAt_fst.const_smul (-β)).exp.mul hφ
  rw [graphTrialShiftedPhaseLinearization_eq_conjugation α δ γ ψ hweighted,
    graphTrialShiftedPhaseLinearization_eq_conjugation α δ (γ + β) ψ hφ]
  have he : (fun r : ST ↦ Real.exp (-γ * r.1) * (Real.exp (-β * r.1) * φ r)) =
      (fun r ↦ Real.exp (-(γ + β) * r.1) * φ r) := by
    funext r
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he, ← mul_assoc, ← Real.exp_add, show β * z.1 + γ * z.1 = (γ + β) * z.1 by ring]

private theorem graph_wave_eq_of_eventuallyEq {ψ f g : ST → ℝ} {z : ST}
    (he : f =ᶠ[𝓝 z] g) :
    graphWaveOperator ψ f z = graphWaveOperator ψ g z := by
  have hfirst (v : ST) :
      graphPhysicalDerivative ψ v f =ᶠ[𝓝 z] graphPhysicalDerivative ψ v g := by
    filter_upwards [he.eventuallyEq_nhds] with r hr
    unfold graphPhysicalDerivative
    rw [hr.fderiv_eq]
  have hsecond (v : ST) :
      graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v f) z =
        graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v g) z := by
    change fderiv ℝ (graphPhysicalDerivative ψ v f) z (graphPhysicalVector ψ v z) =
      fderiv ℝ (graphPhysicalDerivative ψ v g) z (graphPhysicalVector ψ v z)
    rw [(hfirst v).fderiv_eq]
  simp only [graphWaveOperator, hsecond]

private theorem shifted_transport_eventuallyEq {ψ u v : ST → ℝ} {z : ST} (c : ℝ)
    (he : u =ᶠ[𝓝 z] v) :
    graphTrialShiftedTransport ψ c u =ᶠ[𝓝 z] graphTrialShiftedTransport ψ c v := by
  filter_upwards [he.eventuallyEq_nhds] with r hr
  have h := hr.comp_tendsto
    ((graphTrialProductChart.symm.continuous.continuousAt :
      ContinuousAt graphTrialProductChart.symm (graphTrialProductChart r)).tendsto)
  have h' : u ∘ graphTrialProductChart.symm =ᶠ[𝓝 (graphTrialProductChart r)]
      v ∘ graphTrialProductChart.symm := by simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  have hmul (i : Fin 3) : (graphTrialDrift ψ i ∘ graphTrialProductChart.symm) •
      (u ∘ graphTrialProductChart.symm) =ᶠ[𝓝 (graphTrialProductChart r)]
      (graphTrialDrift ψ i ∘ graphTrialProductChart.symm) • (v ∘ graphTrialProductChart.symm) :=
    h'.mono fun _ hq ↦ by simp only [Pi.smul_apply', hq]
  have hfd (i : Fin 3) := (hmul i).fderiv_eq (𝕜 := ℝ)
  simp only [graphTrialShiftedTransport, graphTrialTransport, scalarTransport, scalarSkewDirection,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Finset.sum_apply, hr.eq_of_nhds, h'.fderiv_eq, hfd]

private theorem graph_adjoint_eq_zero_of_notMem_tsupport {p : ℕ} {ψ V u : ST → ℝ}
    {H P : ℝ → ℝ} {c : ℝ} {z : ST} (hz : z ∉ tsupport u) :
    graphTrialAdjoint p ψ V H P c u z = 0 := by
  have he : u =ᶠ[𝓝 z] 0 := by
    have hop : IsOpen (tsupport u)ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hop.mem_nhds hz] with r hr
    exact image_eq_zero_of_notMem_tsupport hr
  have hz₀ : u z = 0 := he.eq_of_nhds
  have hzero : graphTrialShiftedTransport ψ c (0 : ST → ℝ) = 0 := by
    funext r
    simp [graphTrialShiftedTransport, graphTrialTransport, scalarTransport, scalarSkewDirection]
  have htrans := shifted_transport_eventuallyEq (ψ := ψ) c (shifted_transport_eventuallyEq (ψ := ψ) c he)
  simp only [hzero] at htrans
  have hnear : u ∘ graphTrialProductChart.symm =ᶠ[𝓝 (graphTrialProductChart z)]
      (0 : ScalarCoordinates 3 → ℝ) := by
    have h := he.comp_tendsto
      ((graphTrialProductChart.symm.continuous.continuousAt :
        ContinuousAt graphTrialProductChart.symm (graphTrialProductChart z)).tendsto)
    exact h.mono fun q hq ↦ by simpa only [Function.comp_apply, Pi.zero_apply] using hq
  have hdiv : graphTrialDivergence ψ u z = 0 := by
    unfold graphTrialDivergence scalarDivergenceOperator
    have hflux (i : Fin 3) : (∑ j : Fin 3, (graphTrialSpatialMatrix ψ i j ∘
        graphTrialProductChart.symm) • (fun x ↦ fderiv ℝ (u ∘ graphTrialProductChart.symm) x
          (scalarSpatialDirection j))) =ᶠ[𝓝 (graphTrialProductChart z)] 0 := by
      filter_upwards [hnear.eventuallyEq_nhds] with x hx
      simp [Finset.sum_apply, hx.fderiv_eq]
    have hfd (i : Fin 3) := (hflux i).fderiv_eq (𝕜 := ℝ)
    simp only [Pi.neg_apply, Finset.sum_apply, hfd, fderiv_zero,
      Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero, neg_zero]
  simp only [graphTrialAdjoint, htrans.eq_of_nhds, Pi.zero_apply, hdiv, hz₀, mul_zero, add_zero]

/-- The shifted graph adjoint can be paired against any smooth forward test.
Only the adjoint test has compact support, and no derivative or norm of an
auxiliary cutoff enters the identity. -/
theorem integral_graph_trial_shifted_slow_conjugated_eq_adjoint_local {Ω : Set ST}
    (hΩ : IsOpen Ω) {p : ℕ} {ψ V u v : ST → ℝ} (P : ℝ → ℝ) {h δ : ℝ}
    (hh : 0 < h) (γ : ℝ) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ Ω) :
    (∫ x : ScalarCoordinates 3, let r := graphTrialProductChart.symm x
      (Real.exp (γ * r.1) * graphTrialSlowConjugated p ψ V h δ
        (fun q ↦ Real.exp (-(γ * q.1)) * u q) r) * v r) =
      ∫ x : ScalarCoordinates 3, let r := graphTrialProductChart.symm x
        u r * graphTrialAdjoint p ψ V (acousticScale h δ) P (graphTrialDensityRate p δ + γ) v r := by
  obtain ⟨U, hU, hvU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure hvc hΩ hvs
  obtain ⟨χ, hχ, hχc, hχs, _, hχ₁⟩ :=
    exists_contDiff_cutoff_of_isCompact_subset hUc hΩ hUΩ
  let u₀ := χ * u
  have hu₀c : HasCompactSupport u₀ := hχc.mul_right
  have hu₀s : tsupport u₀ ⊆ Ω := tsupport_mul_subset_left.trans hχs
  have hloc {r : ST} (hr : r ∈ tsupport v) : u₀ =ᶠ[𝓝 r] u := by
    filter_upwards [hU.mem_nhds (hvU hr)] with q hq
    simp only [u₀, Pi.mul_apply, hχ₁ (subset_closure hq), Pi.one_apply, one_mul]
  have hp := integral_graph_trial_shifted_slow_conjugated_eq_adjoint
    (p := p) (δ := δ) hΩ P hh γ hψ hV hw hr (hχ.mul hu) hv hu₀c hvc hu₀s hvs
  calc
    _ = (∫ x : ScalarCoordinates 3, let r := graphTrialProductChart.symm x
        (Real.exp (γ * r.1) * graphTrialSlowConjugated p ψ V h δ
          (fun q ↦ Real.exp (-(γ * q.1)) * u₀ q) r) * v r) := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only
      by_cases hx : graphTrialProductChart.symm x ∈ tsupport v
      · have hwe := hloc hx
        simp only [graphTrialSlowConjugated]
        have hwave := graph_wave_eq_of_eventuallyEq (ψ := ψ)
          (f := fun q ↦ graphCorrectionWeight p ψ h δ q * (Real.exp (-(γ * q.1)) * u q))
          (g := fun q ↦ graphCorrectionWeight p ψ h δ q * (Real.exp (-(γ * q.1)) * u₀ q))
          (hwe.mono fun q hq ↦ by dsimp only; rw [hq])
        rw [hwave, hwe.eq_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
    _ = _ := hp.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      by_cases hx : graphTrialProductChart.symm x ∈ tsupport v
      · rw [hχ₁ (subset_closure (hvU hx)), Pi.one_apply, one_mul]
      · rw [graph_adjoint_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]))


section FixedAngle

private theorem graph_trial_lifted_drift_sub_const (δ : ℝ) (ψ U : Point → ℝ)
    (c : ℝ) (z : Point) :
    graphTrialLiftedDrift δ ψ (fun q ↦ U q - c) z = graphTrialLiftedDrift δ ψ U z := by
  unfold graphTrialLiftedDrift graphTrialPhasePair acousticFieldDeriv
  simp only [fderiv_sub_const]

private theorem graph_trial_lifted_drift_zero (δ : ℝ) (ψ : Point → ℝ) (z : Point) :
    graphTrialLiftedDrift δ ψ (fun _ ↦ 0) z = 0 := by
  simpa only [deriv_const] using graphTrialLiftedDrift_angle_deriv δ ψ (fun _ ↦ 0) 0 z

/-- For frozen-angle waves, three normalized graph jets give a uniform
Lipschitz bound on the change in the whole amplitude-conjugated slow wave.
The reference and perturbed graphs may have nonzero acoustic residual. -/
theorem exists_graph_trial_slow_wave_difference_bound {I : Type*}
    {x : I → Point} {w : I → ℝ} {ψ χ U : I → Point → ℝ} (p : ℕ) (δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hψ : TrialJetComparison x w 3 ψ χ)
    (hU : TrialJetComparison x w 2 U U) (hscale : ∀ i, (x i).2 = 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (ψ i) (x i) ∧ ε ≤ graphTrialSlope δ (χ i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (ψ i) (x i) ∧ μ ≤ graphTrialMassSq δ (χ i) (x i)) :
    ∃ C ≥ (0 : ℝ), ∀ i, ‖graphTrialSlowWave (2 / ((p : ℝ) - 1)) δ (ψ i) (U i) (x i) -
      graphTrialSlowWave (2 / ((p : ℝ) - 1)) δ (χ i) (U i) (x i)‖ ≤ C * w i := by
  let V (i : I) (_ : ℝ) : Point → ℝ := U i
  have hz (n : ℕ) : TrialJetComparison x w n (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) :=
    TrialJetComparison.const hw (fun _ ↦ 0) le_rfl (fun _ ↦ by rw [norm_zero])
  have h₁ : TrialJetComparison x w 1 (fun i q ↦ deriv (fun θ ↦ V i θ q) 0)
      (fun i q ↦ deriv (fun θ ↦ V i θ q) 0) := by simpa only [V, deriv_const] using hz 1
  have h₂ : TrialJetComparison x w 0
      (fun i q ↦ deriv (fun θ ↦ deriv (fun η ↦ V i η q) θ) 0)
      (fun i q ↦ deriv (fun θ ↦ deriv (fun η ↦ V i η q) θ) 0) := by
    simpa only [V, deriv_const] using hz 0
  have h := trialJetComparison_graphTrialRescaledResidual (n := 0) p δ
    (fun _ ↦ 1) (fun _ ↦ norm_one.le) hψ hw hR hx hε hμ hs hm (U := V) (W := V)
    (fun _ ↦ 0) hU h₁ h₂
  obtain ⟨C, hC, hB⟩ := h.bounds
  refine ⟨C, hC, fun i ↦ ?_⟩
  have hd := (hB i 0 le_rfl).2.2
  simp only [norm_iteratedFDeriv_zero, Pi.sub_apply, graphTrialRescaledResidual, V,
    deriv_const, hscale i, mul_one, zero_add, graph_trial_lifted_drift_zero, mul_zero, one_mul,
    add_zero, add_sub_add_left_eq_sub] at hd
  exact hd

/-- The drift change is controlled by the normalized graph jet difference
and the jets of the angle derivative after subtracting its value at the
evaluation point. Consequently a constant leading angle mode costs nothing. -/
theorem exists_graph_trial_lifted_drift_difference_bound {I : Type*}
    {x : I → Point} {w : I → ℝ} {ψ χ U : I → Point → ℝ} (δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hψ : TrialJetComparison x w 3 ψ χ)
    (hU : TrialJetComparison x w 1 U U) (hscale : ∀ i, (x i).2 = 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (ψ i) (x i) ∧ ε ≤ graphTrialSlope δ (χ i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (ψ i) (x i) ∧ μ ≤ graphTrialMassSq δ (χ i) (x i)) :
    ∃ C ≥ (0 : ℝ), ∀ i, ‖graphTrialLiftedDrift δ (ψ i) (U i) (x i) -
      graphTrialLiftedDrift δ (χ i) (U i) (x i)‖ ≤ C * w i := by
  let f (i : I) (q : Point) := U i q - U i (x i)
  let V (i : I) (θ : ℝ) (q : Point) := θ * f i q
  have hderiv (i : I) (q : Point) (θ : ℝ) : deriv (fun η ↦ V i η q) θ = f i q :=
    (hasDerivAt_mul_const (f i q)).deriv
  have hz (n : ℕ) : TrialJetComparison x w n (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) :=
    TrialJetComparison.const hw (fun _ ↦ 0) le_rfl (fun _ ↦ by rw [norm_zero])
  obtain ⟨B, hB, hUb⟩ := hU.bounds
  have hc : TrialJetComparison x w 1 (fun i _ ↦ U i (x i)) (fun i _ ↦ U i (x i)) :=
    TrialJetComparison.const hw (fun i ↦ U i (x i)) hB
      (fun i ↦ by simpa only [norm_iteratedFDeriv_zero] using (hUb i 0 (by decide)).1)
  have h₁ : TrialJetComparison x w 1 (fun i q ↦ deriv (fun θ ↦ V i θ q) 0)
      (fun i q ↦ deriv (fun θ ↦ V i θ q) 0) := by
    apply (hU.sub hc).congr <;> intro i <;> filter_upwards with q <;>
      simp only [Pi.sub_apply, hderiv, f]
  have h₂ : TrialJetComparison x w 0
      (fun i q ↦ deriv (fun θ ↦ deriv (fun η ↦ V i η q) θ) 0)
      (fun i q ↦ deriv (fun θ ↦ deriv (fun η ↦ V i η q) θ) 0) := by
    simpa only [hderiv, deriv_const] using hz 0
  have hV : TrialJetComparison x w 2 (fun i ↦ V i 0) (fun i ↦ V i 0) := by
    simpa only [V, zero_mul] using hz 2
  have h := trialJetComparison_graphTrialRescaledResidual (n := 0) 1 δ
    (fun _ ↦ 1) (fun _ ↦ norm_one.le) hψ hw hR hx hε hμ hs hm (U := V) (W := V)
    (fun _ ↦ 0) hV h₁ h₂
  obtain ⟨C, hC, hbound⟩ := h.bounds
  refine ⟨C / 2, div_nonneg hC (by norm_num), fun i ↦ ?_⟩
  have hL (α : ℝ) (u : Point → ℝ) :
      graphTrialSlowWave α δ u (fun _ ↦ 0) (x i) = 0 := by
    have hzero (d : Point → Point) :
        acousticFieldDeriv d (fun _ ↦ 0) = fun _ ↦ 0 := by
      funext r
      simp only [acousticFieldDeriv, fderiv_fun_const, _root_.zero_apply]
    simp only [graphTrialSlowWave, mul_zero, graphTrialWave, hzero, graphWaveTrace,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const_zero, sub_zero, zero_div]
  have hd := (hbound i 0 le_rfl).2.2
  simp only [norm_iteratedFDeriv_zero, Pi.sub_apply, graphTrialRescaledResidual, hderiv, deriv_const,
    hscale i, mul_one, f, sub_self, mul_zero, add_zero, zero_add, graph_trial_lifted_drift_sub_const,
    pow_one, V, zero_mul, hL, one_mul] at hd
  rw [← mul_sub, norm_mul, Real.norm_ofNat] at hd
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact hd

private theorem graph_trial_lifted_drift_const_mul (δ c : ℝ) (ψ U : Point → ℝ)
    (z : Point) :
    graphTrialLiftedDrift δ ψ (fun q ↦ c * U q) z = c * graphTrialLiftedDrift δ ψ U z := by
  have hderiv (v : ST) :
      acousticFieldDeriv (graphTrialVector δ ψ v) (fun q ↦ c * U q) z =
        c * acousticFieldDeriv (graphTrialVector δ ψ v) U z := by
    rw [show (fun q ↦ c * U q) = c • U from rfl, acousticFieldDeriv, fderiv_const_smul_field]
    rfl
  have htrace : (fun v ↦ (graphTrialVector δ ψ v z).1.1 *
      acousticFieldDeriv (graphTrialVector δ ψ v) (fun q ↦ c * U q) z) =
      c • (fun v ↦ (graphTrialVector δ ψ v z).1.1 *
        acousticFieldDeriv (graphTrialVector δ ψ v) U z) := by
    funext v
    rw [hderiv, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  simp only [graphTrialLiftedDrift, graphTrialPhasePair, htrace, map_smul, smul_eq_mul, mul_div_assoc]

/-- The fixed-angle graph variation of the actual normalized residual has
the full acoustic increment as its leading term. After dividing by the
square of the scale, the remainder is bounded by the normalized graph jet
difference. In a moving-surface family the latter has weight
`|τ| H` times the variation jets through order three. -/
theorem exists_graph_trial_fixed_angle_remainder_bound {I : Type*}
    {x : I → Point} {w H θ g : I → ℝ} {ψ χ U : I → Point → ℝ}
    {V : I → ℝ → Point → ℝ} (p : ℕ) (δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hH : ∀ i, H i ∈ Set.Ioc 0 1)
    (hψ : TrialJetComparison x w 3 ψ χ) (hU : TrialJetComparison x w 1 U U)
    (hV : TrialJetComparison x w 2 (fun i ↦ V i (θ i)) (fun i ↦ V i (θ i)))
    (hθ : ∀ i q, deriv (fun η ↦ V i η q) (θ i) = g i + H i ^ 2 * U i q)
    (hscale : ∀ i, (x i).2 = 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (ψ i) (x i) ∧ ε ≤ graphTrialSlope δ (χ i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (ψ i) (x i) ∧ μ ≤ graphTrialMassSq δ (χ i) (x i)) :
    let α := 2 / ((p : ℝ) - 1)
    ∃ C ≥ (0 : ℝ), ∀ i,
      ‖(graphTrialRescaledResidual p δ (H i) (ψ i) (V i) (θ i) (x i) -
          graphTrialRescaledResidual p δ (H i) (χ i) (V i) (θ i) (x i) -
        H i * deriv (fun η ↦ V i η (x i)) (θ i) *
          (graphTrialAcoustic α δ (ψ i) (x i) - graphTrialAcoustic α δ (χ i) (x i))) /
        H i ^ 2‖ ≤ C * w i := by
  intro α
  obtain ⟨D, hD, hDrift⟩ :=
    exists_graph_trial_lifted_drift_difference_bound δ hw hψ hU hscale hR hx hε hμ hs hm
  obtain ⟨L, hL, hSlow⟩ :=
    exists_graph_trial_slow_wave_difference_bound p δ hw hψ hV hscale hR hx hε hμ hs hm
  refine ⟨2 * D + L, add_nonneg (mul_nonneg (by norm_num) hD) hL, fun i ↦ ?_⟩
  have hsplit (u : Point → ℝ) :
      graphTrialLiftedDrift δ u (fun q ↦ deriv (fun η ↦ V i η q) (θ i)) (x i) =
        H i ^ 2 * graphTrialLiftedDrift δ u (U i) (x i) := by
    rw [funext (hθ i)]
    have he : (fun q ↦ g i + H i ^ 2 * U i q) =
        (fun q ↦ (fun r ↦ H i ^ 2 * U i r) q - (-g i)) := by funext q; ring
    rw [he, graph_trial_lifted_drift_sub_const, graph_trial_lifted_drift_const_mul]
  have he :
      (graphTrialRescaledResidual p δ (H i) (ψ i) (V i) (θ i) (x i) -
          graphTrialRescaledResidual p δ (H i) (χ i) (V i) (θ i) (x i) -
        H i * deriv (fun η ↦ V i η (x i)) (θ i) *
          (graphTrialAcoustic α δ (ψ i) (x i) - graphTrialAcoustic α δ (χ i) (x i))) /
        H i ^ 2 =
        (2 * H i) * (graphTrialLiftedDrift δ (ψ i) (U i) (x i) -
          graphTrialLiftedDrift δ (χ i) (U i) (x i)) +
        (graphTrialSlowWave α δ (ψ i) (V i (θ i)) (x i) -
          graphTrialSlowWave α δ (χ i) (V i (θ i)) (x i)) := by
    simp only [graphTrialRescaledResidual, hscale i, mul_one, hsplit, α]
    field_simp [(hH i).1.ne']; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (hH i).1.le), add_mul]
  have h2 : 2 * H i ≤ 2 := by linarith only [(hH i).2]
  have hweight : (2 * H i) * (D * w i) ≤ (2 * D) * w i :=
    (mul_le_mul_of_nonneg_right h2 (mul_nonneg hD (hw i))).trans_eq (mul_assoc 2 D (w i)).symm
  exact add_le_add ((mul_le_mul_of_nonneg_left (hDrift i)
    (mul_nonneg (by norm_num) (hH i).1.le)).trans hweight) (hSlow i)

/-- A finite variation remainder linear in the parameter controls the
corresponding differentiated remainder with the same constant. -/
theorem norm_moving_surface_derivative_remainder_le {R B : ℝ → ℝ} {r b c K : ℝ}
    (hR : HasDerivAt R r 0) (hB : HasDerivAt B b 0) (hK : 0 ≤ K)
    (h : ∀ᶠ τ : ℝ in 𝓝 0, ‖(R τ - R 0) - c * (B τ - B 0)‖ ≤ K * ‖τ‖) :
    ‖r - c * b‖ ≤ K := by
  let f := fun τ ↦ R τ - c * B τ
  have hd : HasDerivAt f (r - c * b) 0 := hR.sub (hB.const_mul c)
  have hnorm := norm_fderiv_le_of_lip' ℝ (f := f) (x₀ := (0 : ℝ)) hK (by
    filter_upwards [h] with τ hτ
    simpa only [f, sub_zero,
      show ∀ a b d e : ℝ, a - c * b - (d - c * e) = (a - d) - c * (b - e)
        from fun a b d e ↦ by ring] using hτ)
  rwa [← norm_deriv_eq_norm_fderiv, hd.deriv] at hnorm

end FixedAngle

section SmoothedResidual

open Set

variable {I Gψ GV : Type*}
  [NormedAddCommGroup Gψ] [InnerProductSpace ℝ Gψ] [FiniteDimensional ℝ Gψ]
  [MeasureSpace Gψ] [BorelSpace Gψ] [Measure.IsAddHaarMeasure (volume : Measure Gψ)]
  [NormedAddCommGroup GV] [InnerProductSpace ℝ GV] [FiniteDimensional ℝ GV]
  [MeasureSpace GV] [BorelSpace GV] [Measure.IsAddHaarMeasure (volume : Measure GV)]

/-- For the actual smoothing comparison the slow evaluation derivative in
normalized scale coordinates has the same order as the residual value. -/
theorem exists_graphTrialSmoothed_motion_comparison
    (p : ℕ) (δ : ℝ) (H : I → ℝˣ) (a : I → ℝ) (y : I → Space) (θ : I → ℝ)
    (hH : ∀ i, (H i : ℝ) ∈ Ioc 0 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (Lg : ST →L[ℝ] Gψ) (Lv : ℝ × ST →L[ℝ] GV) (cg : I → Gψ) (cv : I → GV)
    (base : Gψ → ℝ) (f : ℕ → Gψ → ℝ) (P : GV → ℝ) (v : ℕ → GV → ℝ)
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k base r‖ ≤ B)
    (hf : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (f l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k (f l) r‖ ≤ B)
    (hP : ContDiff ℝ (3 : ℕ) P)
    (hv : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (v l))
    (hvB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k (v l) r‖ ≤ B) :
    let Ψ := trialSmoothedGraph base f
    let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base f)
    let V := trialSmoothedWave P v
    let W := fun H r => P r + trialUnsmoothedSum (Finset.Icc 2 200) id v H r
    let ψ i := trialGraphCoefficientOrbit Lg (cg i) Ψ
    let χ i := trialGraphCoefficientOrbit Lg (cg i) Χ
    let U i := trialProfileCoefficientOrbit Lv (cv i) V
    let Z i := trialProfileCoefficientOrbit Lv (cv i) W
    ∀ (Ag Av : ℝ), 0 ≤ Ag → 0 ≤ Av →
      (∀ i j m, j + m ≤ 4 →
        ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun H => Χ H r) (H i : ℝ))
          (Lg (0, y i) + cg i)‖ ≤ Ag) →
      (∀ i j m, j + m ≤ 3 →
        ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun H => W H r) (H i : ℝ))
          (Lv (θ i, (0, y i)) + cv i)‖ ≤ Av) →
      (∀ i, ε ≤ graphTrialSlope δ (ψ i) ((0, y i), H i) ∧
        ε ≤ graphTrialSlope δ (χ i) ((0, y i), H i)) →
      (∀ i, ∀ᶠ q : Point in 𝓝 ((0, y i), (H i : ℝ)),
        μ ≤ graphTrialMassSq δ (ψ i) q ∧ μ ≤ graphTrialMassSq δ (χ i) q) →
      let E (i : I) (q : Point) :=
        graphTrialResidual p δ (ψ i ∘ trialGraphTimeShift (-a i))
          (fun η => U i η ∘ trialGraphTimeShift (-a i)) (θ i)
          (trialGraphTimeShift (a i) (q.1, (H i : ℝ) * q.2)) -
        graphTrialResidual p δ (χ i ∘ trialGraphTimeShift (-a i))
          (fun η => Z i η ∘ trialGraphTimeShift (-a i)) (θ i)
          (trialGraphTimeShift (a i) (q.1, (H i : ℝ) * q.2))
      ∃ C ≥ (0 : ℝ), ∀ (i : I) (v : Point),
        ‖E i ((0, y i), 1)‖ ≤ C * (H i : ℝ) ^ (400 : ℕ) ∧
        ‖fderiv ℝ (E i) ((0, y i), 1) v‖ ≤ C * (H i : ℝ) ^ (400 : ℕ) * ‖v‖ := by
  dsimp only
  intro Ag Av hAg hAv hg hv₀ hs hm
  obtain ⟨C, hC, hbound⟩ := exists_graphTrialResidual_trialSmoothed_error_bound
    p δ H a y θ 1 (by decide) hH hR hy hε hμ Lg Lv cg cv base f P v
    hb hbB hf hfB hP hv hvB Ag Av hAg hAv hg hv₀ hs hm
  refine ⟨C, hC, fun i v ↦ ⟨?_, ?_⟩⟩
  · simpa only [norm_iteratedFDeriv_zero] using hbound i 0 (by decide)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa only [norm_iteratedFDeriv_one] using (hbound i 1 le_rfl)) (norm_nonneg _))

end SmoothedResidual

/-- An independent-angle residual with a sixth-order uniform value bound
and a bounded second angle derivative has a cubic first angle derivative.
This applies to higher-order residual bounds without differentiating a
pointwise inequality. -/
theorem norm_deriv_le_of_small_angle_residual {f : ℝ → ℝ} {θ H B D : ℝ}
    (hH : 0 < H) (hf : ContDiff ℝ 2 f)
    (hB : ∀ r ∈ Set.Icc θ (θ + H ^ 3), ‖f r‖ ≤ B * H ^ 6)
    (hD : ∀ r ∈ Set.Icc θ (θ + H ^ 3), ‖iteratedDeriv 2 f r‖ ≤ D) :
    ‖deriv f θ‖ ≤ (2 * B + D) * H ^ 3 := by
  let S := Set.Icc θ (θ + H ^ 3)
  have hb : θ < θ + H ^ 3 := lt_add_of_pos_right _ (pow_pos hH _)
  have hθ : θ ∈ S := ⟨le_rfl, hb.le⟩
  have hright : θ + H ^ 3 ∈ S := ⟨hb.le, le_rfl⟩
  have hbD (r : ℝ) (hr : r ∈ S) : ‖iteratedDerivWithin 2 f S r‖ ≤ D := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb) hf.contDiffAt hr]
    exact hD r hr
  have ht := taylor_mean_remainder_bound (n := 1) hf.contDiffOn hright hbD
  have hderiv : iteratedDerivWithin 1 f S θ = deriv f θ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
      (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt hθ, iteratedDeriv_one]
  have hjet : taylorWithinEval f 1 S θ (θ + H ^ 3) =
      f θ + H ^ 3 * deriv f θ := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, zero_add,
      inv_one, pow_one, one_mul, add_sub_cancel_left, smul_eq_mul, hderiv]
  rw [hjet] at ht
  have ht' : ‖f (θ + H ^ 3) - (f θ + H ^ 3 * deriv f θ)‖ ≤ D * H ^ 6 := by
    simpa only [add_sub_cancel_left, Nat.factorial_one, Nat.cast_one, div_one, ← pow_mul] using ht
  have he : H ^ 3 * deriv f θ = (f (θ + H ^ 3) - f θ) -
      (f (θ + H ^ 3) - (f θ + H ^ 3 * deriv f θ)) := by ring
  have hn : ‖H ^ 3 * deriv f θ‖ ≤ (2 * B + D) * H ^ 3 * H ^ 3 := by
    rw [he]
    calc
      _ ≤ (‖f (θ + H ^ 3)‖ + ‖f θ‖) +
          ‖f (θ + H ^ 3) - (f θ + H ^ 3 * deriv f θ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (B * H ^ 6 + B * H ^ 6) + D * H ^ 6 :=
        add_le_add (add_le_add (hB _ hright) (hB _ hθ)) ht'
      _ = _ := by ring
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hH.le _), mul_comm (H ^ 3)] at hn
  exact le_of_mul_le_mul_right hn (pow_pos hH _)

/-- After dividing by the square of the physical scale, cubic independent
residual jets give a first-order estimate for the evaluation and prefactor
terms. The coefficient controls the normalized prefactor derivative and
coordinate velocity. -/
theorem norm_moving_surface_evaluation_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → ℝ} {x v : E} {H C B J b : ℝ}
    (hH : 0 < H) (hC : 0 ≤ C)
    (hR : ‖R x‖ ≤ C * H ^ 3) (hD : ‖fderiv ℝ R x‖ ≤ C * H ^ 3)
    (hb : ‖b‖ ≤ B * J) (hv : ‖v‖ ≤ B * J) :
    ‖(b * R x + fderiv ℝ R x v) / H ^ 2‖ ≤ (2 * B * C) * H * J := by
  have hC₀ : 0 ≤ C * H ^ 3 := mul_nonneg hC (pow_nonneg hH.le _)
  have hBJ : 0 ≤ B * J := (norm_nonneg b).trans hb
  rw [norm_div, Real.norm_of_nonneg (pow_nonneg hH.le _), div_le_iff₀ (pow_pos hH _)]
  calc
    ‖b * R x + fderiv ℝ R x v‖ ≤ ‖b‖ * ‖R x‖ + ‖fderiv ℝ R x‖ * ‖v‖ := by
      rw [← norm_mul]
      exact (norm_add_le _ _).trans (add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _)
    _ ≤ (B * J) * (C * H ^ 3) + (C * H ^ 3) * (B * J) :=
      add_le_add (mul_le_mul hb hR (norm_nonneg _) hBJ) (mul_le_mul hD hv (norm_nonneg _) hC₀)
    _ = (2 * B * C) * H * J * H ^ 2 := by ring

private theorem norm_integral_real_mul_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖∫ x, u x * v x ∂μ‖ ≤ lpNorm u 2 μ * lpNorm v 2 μ := by
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (htwo.symm ▸ hu) (htwo.symm ▸ hv)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, ENNReal.toReal_ofNat, one_div] using h

/-- The localized (L^2) pairing is controlled by the adjoint forcing and the
error of the forward test. This gives constants independent of the time support
of the compact adjoint test, including when the forward test has full-line
support. -/
theorem norm_integral_graph_trial_moving_surface_test_le {Ω : Set ST} (hΩ : IsOpen Ω)
    {p : ℕ} {ψ V u w g F : ST → ℝ} (P : ℝ → ℝ) {h δ : ℝ}
    (hh : 0 < h) (γ : ℝ) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r)
    (hu : ContDiff ℝ ∞ u) (hwc : ContDiff ℝ ∞ w)
    (hwk : HasCompactSupport w) (hws : tsupport w ⊆ Ω) :
    let chart := graphTrialProductChart.symm
    let Z := u ∘ chart
    let W := w ∘ chart
    let f := graphTrialAdjoint p ψ V (acousticScale h δ) P (graphTrialDensityRate p δ + γ)
      w ∘ chart
    let R := (fun r ↦ Real.exp (γ * r.1) * graphTrialSlowConjugated p ψ V h δ
      (fun q ↦ Real.exp (-(γ * q.1)) * u q) r - g r * F r) ∘ chart
    MemLp Z 2 volume → MemLp W 2 volume → MemLp f 2 volume → MemLp R 2 volume →
    MemLp (fun x : ScalarCoordinates 3 ↦ g (chart x) * F (chart x)) 2 volume →
      ‖∫ x : ScalarCoordinates 3, W x * (g (chart x) * F (chart x))‖ ≤
        lpNorm Z 2 volume * lpNorm f 2 volume + lpNorm W 2 volume * lpNorm R 2 volume := by
  intro chart Z W f R hZ hW hf hR hF
  have hpair := integral_graph_trial_shifted_slow_conjugated_eq_adjoint_local
    (p := p) (δ := δ) hΩ P hh γ hψ hV hw hr hu hwc hwk hws
  let K : ScalarCoordinates 3 → ℝ := fun x ↦
    Real.exp (γ * (chart x).1) * graphTrialSlowConjugated p ψ V h δ
      (fun q ↦ Real.exp (-(γ * q.1)) * u q) (chart x)
  have hK : MemLp K 2 volume := by
    have he : R + (fun x ↦ g (chart x) * F (chart x)) =ᵐ[volume] K :=
      Eventually.of_forall fun x ↦ by dsimp [R, K]; ring
    exact (memLp_congr_ae he).mp (hR.add hF)
  have hid : (fun x ↦ W x * (g (chart x) * F (chart x))) =
      (fun x ↦ K x * W x) - (fun x ↦ W x * R x) := by
    funext x
    dsimp [R, K]
    ring
  have hKW : Integrable (fun x ↦ K x * W x) := hK.integrable_mul hW
  have hWR : Integrable (fun x ↦ W x * R x) := hW.integrable_mul hR
  rw [hid, integral_sub' hKW hWR]
  rw [show (∫ x, K x * W x) = ∫ x, Z x * f x from hpair]
  exact (norm_sub_le _ _).trans (add_le_add (norm_integral_real_mul_le hZ hf)
    (norm_integral_real_mul_le hW hR))

end NLW
