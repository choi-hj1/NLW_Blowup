module

public import NLW.Acoustic.GraphWavePullback
public import NLW.Scalar.SobolevSpacetime
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! # Coordinate jets of the graph wave operator

The Cartesian sign convention is positive in the time direction and negative in
the three spatial directions. In the output, a spatial word lists the outer
derivative first and the mixed term differentiates the time partial in space.
-/

public section

namespace NLW

open Filter Set
open scoped BigOperators ContDiff Topology

local notation "ST" => ℝ × Space

/-- The signed Cartesian trace of a family indexed by physical directions. -/
@[expose] noncomputable def graphWaveTrace : (ST → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f (1, 0) - ∑ k : Fin 3, f (0, EuclideanSpace.basisFun (Fin 3) ℝ k)
  map_add' f g := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_sub]

/-- A graph-coordinate component of the graph velocity of a physical direction. -/
@[expose] noncomputable def graphPhysicalComponent (ψ : ST → ℝ) (v : ST)
    (i : Fin 4) (z : ST) : ℝ :=
  boxCoordinates (graphPhysicalVector ψ v z) i

/-- The ordered second-derivative coefficient of the graph wave on `D * q`. -/
@[expose] noncomputable def graphWaveJetPrincipal (ψ D : ST → ℝ) (i j : Fin 4)
    (z : ST) : ℝ :=
  D z * graphWaveTrace (fun v ↦ graphPhysicalComponent ψ v i z *
    graphPhysicalComponent ψ v j z)

/-- The first-derivative coefficient, including differentiation of the weight. -/
@[expose] noncomputable def graphWaveJetFirst (ψ D : ST → ℝ) (i : Fin 4)
    (z : ST) : ℝ :=
  graphWaveTrace (fun v ↦
    D z * graphPhysicalDerivative ψ v (graphPhysicalComponent ψ v i) z +
      2 * graphPhysicalDerivative ψ v D z * graphPhysicalComponent ψ v i z)

/-- The coefficient of the undifferentiated profile. -/
@[expose] noncomputable def graphWaveJetZero (ψ D : ST → ℝ) (z : ST) : ℝ :=
  graphWaveTrace (fun v ↦ graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v D) z)

/-- The two orders of the mixed derivative contribute the same coefficient. -/
@[expose] noncomputable def graphWaveJetMixed (ψ D : ST → ℝ) (i : Fin 3)
    (z : ST) : ℝ :=
  2 * graphWaveJetPrincipal ψ D i.succ 0 z

/-- The pure phase-time coefficient is the weight times the signed sum of the
squares of the phase-time components of the Cartesian velocities. -/
theorem graphWaveJetPrincipal_zero_zero (ψ D : ST → ℝ) (z : ST) :
    graphWaveJetPrincipal ψ D 0 0 z =
      D z * ((graphPhysicalVector ψ (1, 0) z).1 ^ 2 -
        ∑ k : Fin 3, (graphPhysicalVector ψ (0, EuclideanSpace.basisFun (Fin 3) ℝ k) z).1 ^ 2) := by
  simp only [graphWaveJetPrincipal, graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk,
    graphPhysicalComponent, boxCoordinates_zero, pow_two]

/-- The zeroth-order coefficient is the graph wave applied to the weight. -/
theorem graphWaveJetZero_eq_graphWaveOperator (ψ D : ST → ℝ) :
    graphWaveJetZero ψ D = graphWaveOperator ψ D := rfl

/-- The ordered second-derivative coefficients are symmetric. -/
theorem graphWaveJetPrincipal_comm (ψ D : ST → ℝ) (i j : Fin 4) (z : ST) :
    graphWaveJetPrincipal ψ D i j z = graphWaveJetPrincipal ψ D j i z := by
  unfold graphWaveJetPrincipal
  congr 2
  funext v
  exact mul_comm _ _

private theorem apply_spacetime_basis {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : ST →L[ℝ] F) (w : ST) :
    L w = ∑ i, boxCoordinates w i • L (spacetimeBasisDirection i) := by
  have h : ∑ i, boxCoordinates w i • spacetimeBasisDirection i = w := by
    apply boxCoordinates.injective
    rw [map_sum]
    simp only [map_smul, boxCoordinates_spacetimeBasisDirection]
    ext j
    simp [Pi.single_apply]
  simpa only [map_sum, map_smul] using congrArg L h.symm

private theorem graphPhysicalDerivative_eq_sum (ψ q : ST → ℝ) (v z : ST) :
    graphPhysicalDerivative ψ v q z =
      ∑ i, graphPhysicalComponent ψ v i z * spacetimeBasisPartial i q z :=
  apply_spacetime_basis (fderiv ℝ q z) (graphPhysicalVector ψ v z)

private theorem contDiffAt_basisPartial {q : ST → ℝ} {z : ST}
    (hq : ContDiffAt ℝ ∞ q z) (i : Fin 4) :
    ContDiffAt ℝ ∞ (spacetimeBasisPartial i q) z :=
  (hq.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem contDiffAt_physicalComponent {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hs : phaseGraphSlope 1 ψ z ≠ 0) (v : ST) (i : Fin 4) :
    ContDiffAt ℝ ∞ (graphPhysicalComponent ψ v i) z := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
    boxCoordinates.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp z (contDiffAt_graphPhysicalVector hψ hs v)

private theorem contDiffAt_graphWaveTrace {f : ST → ST → ℝ} {z : ST}
    (hf : ∀ v, ContDiffAt ℝ ∞ (f v) z) :
    ContDiffAt ℝ ∞ (fun r ↦ graphWaveTrace (fun v ↦ f v r)) z :=
  (hf (1, 0)).sub (ContDiffAt.sum fun k _ ↦ hf (0, EuclideanSpace.basisFun (Fin 3) ℝ k))

/-- The ordered second-order coefficients are smooth at every smooth graph point
with nonzero phase-time slope. -/
theorem contDiffAt_graphWaveJetPrincipal {ψ D : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hD : ContDiffAt ℝ ∞ D z)
    (hs : phaseGraphSlope 1 ψ z ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (graphWaveJetPrincipal ψ D i j) z :=
  hD.mul (contDiffAt_graphWaveTrace fun v ↦
    (contDiffAt_physicalComponent hψ hs v i).mul (contDiffAt_physicalComponent hψ hs v j))

/-- The mixed coefficients are smooth at every smooth graph point with nonzero
phase-time slope. -/
theorem contDiffAt_graphWaveJetMixed {ψ D : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hD : ContDiffAt ℝ ∞ D z)
    (hs : phaseGraphSlope 1 ψ z ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (graphWaveJetMixed ψ D i) z :=
  contDiffAt_const.mul (contDiffAt_graphWaveJetPrincipal hψ hD hs i.succ 0)

/-- The first-order coefficients are smooth at every smooth graph point with
nonzero phase-time slope. -/
theorem contDiffAt_graphWaveJetFirst {ψ D : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hD : ContDiffAt ℝ ∞ D z)
    (hs : phaseGraphSlope 1 ψ z ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ ∞ (graphWaveJetFirst ψ D i) z :=
  contDiffAt_graphWaveTrace fun v ↦
    let hi := contDiffAt_physicalComponent hψ hs v i
    (hD.mul (contDiffAt_graphPhysicalDerivative hψ hi hs v)).add
      ((contDiffAt_const.mul (contDiffAt_graphPhysicalDerivative hψ hD hs v)).mul hi)

/-- The zeroth-order coefficient is smooth at every smooth graph point with
nonzero phase-time slope. -/
theorem contDiffAt_graphWaveJetZero {ψ D : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hD : ContDiffAt ℝ ∞ D z)
    (hs : phaseGraphSlope 1 ψ z ≠ 0) :
    ContDiffAt ℝ ∞ (graphWaveJetZero ψ D) z := by
  rw [graphWaveJetZero_eq_graphWaveOperator]
  exact contDiffAt_graphWaveOperator hψ hD hs

private theorem graphPhysicalDerivative_mul {ψ D q : ST → ℝ} {z : ST}
    (hD : DifferentiableAt ℝ D z) (hq : DifferentiableAt ℝ q z) (v : ST) :
    graphPhysicalDerivative ψ v (fun r ↦ D r * q r) z =
      D z * graphPhysicalDerivative ψ v q z + graphPhysicalDerivative ψ v D z * q z := by
  simp only [graphPhysicalDerivative, fderiv_fun_mul hD hq, add_apply,
    smul_apply, smul_eq_mul, mul_comm (q z)]

private theorem graphPhysicalDerivative_second_eq_sum {ψ q : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hq : ContDiffAt ℝ ∞ q z)
    (hs : phaseGraphSlope 1 ψ z ≠ 0) (v : ST) :
    graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v q) z =
      (∑ i : Fin 4, ∑ j : Fin 4, graphPhysicalComponent ψ v i z *
        graphPhysicalComponent ψ v j z *
          spacetimeBasisPartial i (spacetimeBasisPartial j q) z) +
      ∑ i : Fin 4, graphPhysicalDerivative ψ v (graphPhysicalComponent ψ v i) z *
        spacetimeBasisPartial i q z := by
  have he : graphPhysicalDerivative ψ v q =
      fun r ↦ ∑ j, graphPhysicalComponent ψ v j r * spacetimeBasisPartial j q r :=
    funext (graphPhysicalDerivative_eq_sum ψ q v)
  have hsmooth (j : Fin 4) := ((contDiffAt_physicalComponent hψ hs v j).mul
    (contDiffAt_basisPartial hq j)).differentiableAt (by simp)
  calc
    _ = ∑ j : Fin 4, graphPhysicalDerivative ψ v
        (fun r ↦ graphPhysicalComponent ψ v j r * spacetimeBasisPartial j q r) z := by
      rw [he]
      unfold graphPhysicalDerivative
      rw [fderiv_fun_sum (fun j _ ↦ hsmooth j), sum_apply]
    _ = _ := by
      simp_rw [graphPhysicalDerivative_mul
        ((contDiffAt_physicalComponent hψ hs v _).differentiableAt (by simp))
        ((contDiffAt_basisPartial hq _).differentiableAt (by simp)),
        Finset.sum_add_distrib]
      congr 1
      simp_rw [graphPhysicalDerivative_eq_sum ψ (spacetimeBasisPartial _ q) v z,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem graphPhysicalDerivative_second_mul {Ω : Set ST} (hΩ : IsOpen Ω)
    {ψ D q : ST → ℝ} {z : ST} (hz : z ∈ Ω)
    (hψ : ContDiffAt ℝ ∞ ψ z) (hD : ContDiffOn ℝ ∞ D Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) (hs : phaseGraphSlope 1 ψ z ≠ 0) (v : ST) :
    graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v (fun r ↦ D r * q r)) z =
      D z * graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v q) z +
        (2 * graphPhysicalDerivative ψ v D z * graphPhysicalDerivative ψ v q z +
          graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v D) z * q z) := by
  have hDat := hD.contDiffAt (hΩ.mem_nhds hz)
  have hqat := hq.contDiffAt (hΩ.mem_nhds hz)
  have hDd := hDat.differentiableAt (by simp)
  have hqd := hqat.differentiableAt (by simp)
  have hXD := (contDiffAt_graphPhysicalDerivative hψ hDat hs v).differentiableAt (by simp)
  have hXq := (contDiffAt_graphPhysicalDerivative hψ hqat hs v).differentiableAt (by simp)
  have he : graphPhysicalDerivative ψ v (fun r ↦ D r * q r) =ᶠ[𝓝 z]
      fun r ↦ D r * graphPhysicalDerivative ψ v q r + graphPhysicalDerivative ψ v D r * q r := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact graphPhysicalDerivative_mul
      ((hD.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp))
      ((hq.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)) v
  change (fderiv ℝ (graphPhysicalDerivative ψ v (fun r ↦ D r * q r)) z)
    (graphPhysicalVector ψ v z) = _
  rw [he.fderiv_eq]
  have hleft : DifferentiableAt ℝ (fun r ↦ D r * graphPhysicalDerivative ψ v q r) z :=
    hDd.mul hXq
  have hright : DifferentiableAt ℝ (fun r ↦ graphPhysicalDerivative ψ v D r * q r) z :=
    hXD.mul hqd
  rw [fderiv_fun_add hleft hright, fderiv_fun_mul hDd hXq, fderiv_fun_mul hXD hqd]
  simp only [graphPhysicalDerivative, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem graphWaveTrace_sum {ι : Type*} [Fintype ι] (f : ι → ST → ℝ) :
    graphWaveTrace (fun v ↦ ∑ i, f i v) = ∑ i, graphWaveTrace (f i) := by
  rw [show (fun v ↦ ∑ i, f i v) = ∑ i, f i by
    funext v
    rw [Finset.sum_apply], map_sum]

private theorem graphWaveTrace_add (f g : ST → ℝ) :
    graphWaveTrace (fun v ↦ f v + g v) = graphWaveTrace f + graphWaveTrace g :=
  map_add graphWaveTrace f g

private theorem graphWaveTrace_mul_right (f : ST → ℝ) (c : ℝ) :
    graphWaveTrace (fun v ↦ f v * c) = graphWaveTrace f * c := by
  simp_rw [mul_comm _ c]
  exact map_smul graphWaveTrace c f

/-- The Cartesian signed trace of the directional second derivatives expands as
a sum over all ordered spacetime basis pairs, plus first and zeroth derivatives. -/
theorem graphWaveOperator_mul_eq_basis_jets {Ω : Set ST} (hΩ : IsOpen Ω)
    {ψ D q : ST → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hD : ContDiffOn ℝ ∞ D Ω) (hq : ContDiffOn ℝ ∞ q Ω) {z : ST}
    (hz : z ∈ Ω) (hs : phaseGraphSlope 1 ψ z ≠ 0) :
    graphWaveOperator ψ (fun r ↦ D r * q r) z =
      (∑ i : Fin 4, ∑ j : Fin 4, graphWaveJetPrincipal ψ D i j z *
        spacetimeBasisPartial i (spacetimeBasisPartial j q) z) +
      ((∑ i : Fin 4, graphWaveJetFirst ψ D i z * spacetimeBasisPartial i q z) +
        graphWaveJetZero ψ D z * q z) := by
  have hψat := hψ.contDiffAt (hΩ.mem_nhds hz)
  have hqat := hq.contDiffAt (hΩ.mem_nhds hz)
  have hdir (v : ST) :
      graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v (fun r ↦ D r * q r)) z =
        D z * (∑ i : Fin 4, ∑ j : Fin 4, (graphPhysicalComponent ψ v i z *
          graphPhysicalComponent ψ v j z) *
            spacetimeBasisPartial i (spacetimeBasisPartial j q) z) +
        ((∑ i : Fin 4, (D z * graphPhysicalDerivative ψ v (graphPhysicalComponent ψ v i) z +
          2 * graphPhysicalDerivative ψ v D z * graphPhysicalComponent ψ v i z) *
            spacetimeBasisPartial i q z) +
          graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v D) z * q z) := by
    rw [graphPhysicalDerivative_second_mul hΩ hz hψat hD hq hs v,
      graphPhysicalDerivative_second_eq_sum hψat hqat hs v,
      graphPhysicalDerivative_eq_sum ψ q v z, mul_add]
    simp_rw [add_mul (_ * _) (_ * _) _, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    ring
  change graphWaveTrace
    (fun v ↦ graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v (fun r ↦ D r * q r)) z) = _
  simp_rw [hdir, Finset.mul_sum, ← mul_assoc (D z) _ (spacetimeBasisPartial _ _ _),
    graphWaveTrace_add, graphWaveTrace_sum, graphWaveTrace_mul_right, graphWaveJetPrincipal,
    graphWaveJetFirst, graphWaveJetZero]
  have hscale (i j : Fin 4) :
      graphWaveTrace (fun v ↦ D z * (graphPhysicalComponent ψ v i z *
        graphPhysicalComponent ψ v j z)) =
      D z * graphWaveTrace (fun v ↦ graphPhysicalComponent ψ v i z *
        graphPhysicalComponent ψ v j z) :=
    map_smul graphWaveTrace (D z) _
  simp_rw [hscale]

private theorem basisPartial_swap {q : ST → ℝ} {z : ST} (hq : ContDiffAt ℝ ∞ q z)
    (i j : Fin 4) :
    spacetimeBasisPartial i (spacetimeBasisPartial j q) z =
      spacetimeBasisPartial j (spacetimeBasisPartial i q) z := by
  have he (k l : Fin 4) :
      spacetimeBasisPartial k (spacetimeBasisPartial l q) z =
        fderiv ℝ (fderiv ℝ q) z (spacetimeBasisDirection k) (spacetimeBasisDirection l) := by
    unfold spacetimeBasisPartial
    rw [fderiv_clm_apply ((hq.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (differentiableAt_const (c := spacetimeBasisDirection l))]
    simp
  rw [he, he]
  exact (hq.isSymmSndFDerivAt (by simp)) _ _

/-- Expansion in the same jets used by the box wave polynomial. The pure time
term stands separately, and the mixed term is a spatial derivative of the time
partial. The spatial block uses all ordered pairs, including both off-diagonal
orders. -/
theorem graphWaveOperator_mul_eq_spatial_jets {Ω : Set ST} (hΩ : IsOpen Ω)
    {ψ D q : ST → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hD : ContDiffOn ℝ ∞ D Ω) (hq : ContDiffOn ℝ ∞ q Ω) {z : ST}
    (hz : z ∈ Ω) (hs : phaseGraphSlope 1 ψ z ≠ 0) :
    graphWaveOperator ψ (fun r ↦ D r * q r) z =
      graphWaveJetPrincipal ψ D 0 0 z *
        spacetimeBasisPartial 0 (spacetimeBasisPartial 0 q) z +
      ((∑ i : Fin 3, ∑ j : Fin 3,
          graphWaveJetPrincipal ψ D i.succ j.succ z * spatialSliceWord q [i, j] z) +
        ((∑ i : Fin 3, graphWaveJetMixed ψ D i z *
          spatialSliceWord (spacetimeBasisPartial 0 q) [i] z) +
          ((∑ i : Fin 3, graphWaveJetFirst ψ D i.succ z * spatialSliceWord q [i] z) +
            (graphWaveJetFirst ψ D 0 z * spacetimeBasisPartial 0 q z +
              graphWaveJetZero ψ D z * q z)))) := by
  have hqat := hq.contDiffAt (hΩ.mem_nhds hz)
  have hslice {f : ST → ℝ} (hf : DifferentiableAt ℝ f z) (i : Fin 3) :
      spatialSliceWord f [i] z = spacetimeBasisPartial i.succ f z :=
    spatialSlicePartial_eq_spacetimeBasisPartial hf i
  have hspace (i j : Fin 3) :
      spatialSliceWord q [i, j] z = spacetimeBasisPartial i.succ (spacetimeBasisPartial j.succ q) z := by
    have he' : EqOn (spatialSliceWord q [j]) (spacetimeBasisPartial j.succ q) Ω :=
      fun w hw ↦ spatialSlicePartial_eq_spacetimeBasisPartial
        ((hq.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)) j
    have hh := spatialSliceWord_congr hΩ he' [i] hz
    exact hh.trans (hslice ((contDiffAt_basisPartial hqat _).differentiableAt (by simp)) i)
  rw [graphWaveOperator_mul_eq_basis_jets hΩ hψ hD hq hz hs]
  simp_rw [hspace, hslice ((contDiffAt_basisPartial hqat 0).differentiableAt (by simp)),
    hslice (hqat.differentiableAt (by simp)), Fin.sum_univ_succ (n := 3),
    Finset.sum_add_distrib, graphWaveJetMixed,
    graphWaveJetPrincipal_comm ψ D 0 (_ : Fin 3).succ z,
    basisPartial_swap hqat 0 (_ : Fin 3).succ, mul_assoc]
  have hdouble (f : Fin 3 → ℝ) : ∑ i, 2 * f i = (∑ i, f i) + ∑ i, f i := by
    simp_rw [two_mul, Finset.sum_add_distrib]
  rw [hdouble]
  ring

end NLW
