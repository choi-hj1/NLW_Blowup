module

public import NLW.Acoustic.ShiftedPeriodicEnergySpace
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import NLW.Acoustic.AcousticTubeLimit
import NLW.Radial.WeakPairing

/-! # The periodic solver selected by one weak limit

Section 5.6 (removal of the smoothing). The regularized solves depend linearly on the source. Along
one ultrafilter of smoothing parameters they converge weakly for every source simultaneously, and
the limit is a bounded linear solver. This keeps the selected solver attached to the regularized
solves, which carry the uniform higher order estimates.
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace NLW

/-- A bounded family of operators between Hilbert spaces converges weakly on
every vector along one ultrafilter, and the limit is a bounded operator. -/
theorem exists_ultrafilter_weakLimit_clm {ι X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {l : Filter ι} [l.NeBot] (U : ι → X →L[ℝ] Y) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ᶠ i in l, ‖U i‖ ≤ M) :
    ∃ (F : Ultrafilter ι) (G : X →L[ℝ] Y), (F : Filter ι) ≤ l ∧ ‖G‖ ≤ M ∧
      ∀ f y, Tendsto (fun i ↦ ⟪y, U i f⟫_ℝ) F (𝓝 ⟪y, G f⟫_ℝ) := by
  let F := Ultrafilter.of l
  have hF : (F : Filter ι) ≤ l := Ultrafilter.of_le l
  have h (f : X) : ∃ x : Y, ‖x‖ ≤ M * ‖f‖ ∧
      ∀ y, Tendsto (fun i ↦ ⟪y, U i f⟫_ℝ) F (𝓝 ⟪y, x⟫_ℝ) := by
    have hb : ∀ᶠ i in (F : Filter ι), ‖U i f‖ ≤ M * ‖f‖ :=
      (hU.filter_mono hF).mono fun i hi ↦ (U i).le_of_opNorm_le hi f
    obtain ⟨g, x, hg, hgF, hx, hw⟩ := exists_weak_limit_of_eventually_norm_le hb
    have he : g = F := F.unique hgF
    exact ⟨x, hx, fun y ↦ he ▸ tendsto_weakSpace_iff_inner.mp hw y⟩
  choose G hGn hG using h
  let L : X →ₗ[ℝ] Y :=
    { toFun := G
      map_add' := fun a b ↦ ext_inner_left ℝ fun y ↦ by
        apply tendsto_nhds_unique (hG (a + b) y)
        simpa only [map_add, inner_add_right] using (hG a y).add (hG b y)
      map_smul' := fun c a ↦ ext_inner_left ℝ fun y ↦ by
        apply tendsto_nhds_unique (hG (c • a) y)
        simpa only [map_smul, real_inner_smul_right, RingHom.id_apply] using
          (hG a y).const_mul c }
  exact ⟨F, L.mkContinuous M hGn, hF, L.mkContinuous_norm_le hM hGn, hG⟩

/-- Functionals converging in norm may be evaluated along a bounded weakly
convergent family. -/
theorem apply_eq_of_weakLimit_of_consistent {ι Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {l : Filter ι} [l.NeBot]
    {q : Y →L[ℝ] ℝ} {P : ι → Y →L[ℝ] ℝ} (hP : Tendsto P l (𝓝 q)) {u : ι → Y} {x : Y} {K c : ℝ}
    (hu : ∀ᶠ i in l, ‖u i‖ ≤ K) (hw : ∀ y, Tendsto (fun i ↦ ⟪y, u i⟫_ℝ) l (𝓝 ⟪y, x⟫_ℝ))
    (hc : ∀ᶠ i in l, P i (u i) = c) : q x = c := by
  have hq : Tendsto (fun i ↦ q (u i)) l (𝓝 (q x)) := by
    simpa only [InnerProductSpace.toDual_symm_apply] using
      hw ((InnerProductSpace.toDual ℝ Y).symm q)
  have hn : Tendsto (fun i ↦ ‖q - P i‖ * K) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (((tendsto_const_nhds (x := q)).sub hP).norm.mul_const K)
  have hzero : Tendsto (fun i ↦ q (u i) - c) l (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hn
    filter_upwards [hu, hc] with i hi he
    rw [← he, ← sub_apply]
    exact ((q - P i).le_opNorm (u i)).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hq.sub_const c) hzero)

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R : ℝ)

local notation "V" => (periodicDirichletEnergy d R : Type _)
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R)

/-- **The selected solver** (Section 5.6 and Theorem 3(i)). Regularized solves which are linear in
the source, bounded uniformly, and consistent with the form on smooth tests have a weak limit along
one ultrafilter. The limit solves the weak periodic problem, and for every source its value slot is
the weak limit of the regularized value slots. -/
theorem exists_selectedPeriodicSolver_of_regularized {ι : Type*} {l : Filter ι} [l.NeBot]
    (A : PeriodicEnergyCoefficients I R) (P : ι → periodicDirichletCore R → V →L[ℝ] ℝ)
    (U : ι → S₂ →L[ℝ] V) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ᶠ i in l, ‖U i‖ ≤ M)
    (hEq : ∀ f v, ∀ᶠ i in l, P i v (U i f) =
      periodicEnergySourceTest d R f (periodicDirichletCoreInclusion d R v))
    (hP : ∀ v, Tendsto (fun i ↦ P i v) l
      (𝓝 ((periodicEnergyForm d R A).flip (periodicDirichletCoreInclusion d R v)))) :
    ∃ (F : Ultrafilter ι) (G : S₂ →L[ℝ] V), (F : Filter ι) ≤ l ∧ ‖G‖ ≤ M ∧
      (∀ f v, periodicEnergyForm d R A (G f) v = periodicEnergySourceTest d R f v) ∧
      ∀ f s, Tendsto (fun i ↦ ⟪s, (U i f).val none⟫_ℝ) F (𝓝 ⟪s, (G f).val none⟫_ℝ) := by
  obtain ⟨F, G, hF, hGn, hG⟩ := exists_ultrafilter_weakLimit_clm U hM hU
  have hfun (q : V →L[ℝ] ℝ) (f : S₂) : Tendsto (fun i ↦ q (U i f)) F (𝓝 (q (G f))) := by
    simpa only [InnerProductSpace.toDual_symm_apply] using
      hG f ((InnerProductSpace.toDual ℝ V).symm q)
  refine ⟨F, G, hF, hGn, ?_, fun f s ↦ ?_⟩
  · intro f
    have hcore (v : periodicDirichletCore R) :
        periodicEnergyForm d R A (G f) (periodicDirichletCoreInclusion d R v) =
          periodicEnergySourceTest d R f (periodicDirichletCoreInclusion d R v) :=
      apply_eq_of_weakLimit_of_consistent ((hP v).mono_left hF)
        ((hU.filter_mono hF).mono fun i hi ↦ (U i).le_of_opNorm_le hi f) (hG f)
        ((hEq f v).filter_mono hF)
    intro v
    have hd : DenseRange (periodicDirichletCoreInclusion d R) :=
      denseRange_periodicDirichletCoreInclusion d R
    exact congrFun (hd.equalizer (periodicEnergyForm d R A (G f)).continuous
      (periodicEnergySourceTest d R f).continuous (funext hcore)) v
  · exact hfun ((innerSL ℝ s).comp (periodicEnergyProj d R none)) f

end NLW
