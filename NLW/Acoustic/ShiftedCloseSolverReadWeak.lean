module

public import NLW.Acoustic.ShiftedActualSolver
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import NLW.Acoustic.AcousticTubeLimit

/-! # Periodic solves tested only on a sub-cylinder

Theorem 3(i) and Section 5.6 (existence in Proposition 5.3 and the limit of vanishing width of the
averages). The auxiliary joined solution satisfies the actual equation only where the auxiliary
coefficients agree with the actual ones. Reading it back through a cutoff therefore gives a periodic
Dirichlet field which satisfies the weak equation for tests in a set `Loc` of smooth core functions
(those supported in the physical cylinder), not for all tests.

The solver below uses a readback `T` of the joined solutions only. There is no
left inverse `embed` of `T`, so no outer boundary condition has to match, and
the regularized perturbations need only converge after pairing with each fixed
test in `Loc`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

/-- Section 5.6, the limit of vanishing width of the averages. An operator-norm limit of the compact
regularized perturbations is compact. A perturbation containing second derivatives is not of this
kind, so the smoothing is removed only after pairing with a fixed test. -/
theorem isCompactOperator_of_tendsto_regularizer {ι E F : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {B : ι → E →L[ℝ] F} {B₀ : E →L[ℝ] F}
    (hB : Tendsto B l (𝓝 B₀)) (hc : ∀ i, IsCompactOperator (B i)) : IsCompactOperator B₀ :=
  isCompactOperator_of_tendsto hB (Eventually.of_forall hc)

/-- The pairing identity of the radial solve passes from the paired tests
`(lhs q, rhs q)` to every pair in the closure of their span. -/
theorem apply_eq_of_mem_pairedTest_closure {Q E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → F →L[ℝ] ℝ) (G : F →L[ℝ] E)
    (hG : ∀ g q, lhs q (G g) = rhs q g) {L : E →L[ℝ] ℝ} {M : F →L[ℝ] ℝ}
    (hmem : (L, M) ∈ (Submodule.span ℝ (range fun q ↦ (lhs q, rhs q))).topologicalClosure)
    (g : F) : L (G g) = M g := by
  let Φ : (E →L[ℝ] ℝ) × (F →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (G g)).comp (ContinuousLinearMap.fst ℝ _ _) -
      (ContinuousLinearMap.apply ℝ ℝ g).comp (ContinuousLinearMap.snd ℝ _ _)
  have hle : (Submodule.span ℝ (range fun q ↦ (lhs q, rhs q))).topologicalClosure ≤ Φ.ker := by
    apply Submodule.topologicalClosure_minimal _ _ Φ.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    change lhs q (G g) - rhs q g = 0
    rw [hG, sub_self]
  exact sub_eq_zero.mp (show L (G g) - M g = 0 from hle hmem)

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R₀ : ℝ)
variable {E Src : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Src] [NormedSpace ℝ Src] [CompleteSpace Src]

local notation "V" => (periodicDirichletEnergy d R₀ : Type _)
local notation "Core" => periodicDirichletCore R₀
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)

/-- Section 5.6 and Theorem 3(i). Compact regularized radial solves with a uniform bound give a
bounded operator into the periodic Dirichlet energy space whose values satisfy the weak equation for
every test in `Loc`.

`G` is the unperturbed radial solve with values in a closed subspace `W`, `T`
is the readback of `W` by the physical charts and a cutoff, and `hform` is the
weak form identity on a dense set of radial fields, for tests in `Loc`. The
regularizer limit `hP` is taken separately for each test. -/
theorem exists_periodicLocalSolver_of_compactBound
    {ι : Type*} {l : Filter ι} [l.NeBot] (W : Submodule ℝ E) [CompleteSpace W]
    (G : Src →L[ℝ] W) (Loc : Set Core)
    (L₀ : Core → E →L[ℝ] ℝ) (F₀ : Core → Src →L[ℝ] ℝ)
    (hG : ∀ v ∈ Loc, ∀ g, L₀ v (G g : E) = F₀ v g)
    (B : ι → E →L[ℝ] Src) (hcompact : ∀ i, IsCompactOperator (B i))
    {K : ℝ} (hK : 0 ≤ K) {Dsrc : Set Src} (hDsrc : Dense Dsrc)
    (hbound : ∀ i, ∀ g ∈ Dsrc, ‖(G g : E)‖ ≤ K * ‖g + B i (G g)‖)
    (P₀ : Core → E →L[ℝ] ℝ)
    (hP : ∀ v ∈ Loc, Tendsto (fun i ↦ (F₀ v).comp (B i)) l (𝓝 (P₀ v)))
    (T : W →L[ℝ] V) (A : PeriodicEnergyCoefficients I R₀)
    {Dread : Set W} (hDread : Dense Dread)
    (hform : ∀ v ∈ Loc, ∀ u ∈ Dread,
      periodicEnergyForm d R₀ A (T u) (periodicDirichletCoreInclusion d R₀ v) =
        (L₀ v + P₀ v) (u : E))
    (F : S₂ →L[ℝ] Src)
    (hsource : ∀ v ∈ Loc, ∀ f, F₀ v (F f) =
      periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v)) :
    ∃ H : S₂ →L[ℝ] V, ‖H‖ ≤ ‖T‖ * (K * ‖F‖) ∧
      ∀ f, ∀ v ∈ Loc,
        periodicEnergyForm d R₀ A (H f) (periodicDirichletCoreInclusion d R₀ v) =
          periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v) := by
  let inc := periodicDirichletCoreInclusion d R₀
  let G' : Src →L[ℝ] E := W.subtypeL.comp G
  have hbound' (i : ι) (g : Src) : ‖G' g‖ ≤ K * ‖g + B i (G' g)‖ := by
    have hcl : IsClosed {f : Src | ‖G' f‖ ≤ K * ‖f + B i (G' f)‖} :=
      isClosed_le G'.continuous.norm
        (continuous_const.mul (continuous_id.add ((B i).continuous.comp G'.continuous)).norm)
    exact closure_minimal (fun f hf ↦ hbound i f hf) hcl (hDsrc g)
  choose N hN hNb using fun i ↦
    exists_compactRegularizedSourceSolver_of_bound G' (B i) (hcompact i) (hbound' i)
  have hform' (v : Core) (hv : v ∈ Loc) (u : W) :
      periodicEnergyForm d R₀ A (T u) (inc v) = (L₀ v + P₀ v) (u : E) := by
    have hcl : IsClosed {u : W | periodicEnergyForm d R₀ A (T u) (inc v) =
        (L₀ v + P₀ v) (u : E)} :=
      isClosed_eq ((((periodicEnergyForm d R₀ A).flip (inc v)).comp T).continuous)
        (((L₀ v + P₀ v).comp W.subtypeL).continuous)
    exact closure_minimal (fun u hu ↦ hform v hv u hu) hcl (hDread u)
  have hsol (f : S₂) : ∃ u : W, ‖u‖ ≤ (K * ‖F‖) * ‖f‖ ∧
      ∀ v ∈ Loc, periodicEnergyForm d R₀ A (T u) (inc v) =
        periodicEnergySourceTest d R₀ f (inc v) := by
    let U (i : ι) : W := G (N i (F f))
    have hU (i : ι) : ‖U i‖ ≤ (K * ‖F‖) * ‖f‖ := by
      refine (hNb i (F f)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (F.le_opNorm f) hK
    obtain ⟨g, u, hg, hgl, hu, hlim⟩ :=
      exists_weak_limit_of_eventually_norm_le (l := l) (Eventually.of_forall hU)
    refine ⟨u, hu, fun v hv ↦ ?_⟩
    have hweak (q : W →L[ℝ] ℝ) : Tendsto (fun i ↦ q (U i)) g (𝓝 (q u)) := by
      have h := (tendsto_weakSpace_iff_inner.mp hlim) ((InnerProductSpace.toDual ℝ W).symm q)
      simpa only [InnerProductSpace.toDual_symm_apply] using h
    let c := periodicEnergySourceTest d R₀ f (inc v)
    let p (i : ι) : E →L[ℝ] ℝ := P₀ v - (F₀ v).comp (B i)
    have heq (i : ι) : (L₀ v + P₀ v) (U i : E) - c = p i (U i : E) := by
      have h₁ : L₀ v (U i : E) = F₀ v (N i (F f)) := hG v hv _
      have h₂ : F₀ v (N i (F f)) + F₀ v (B i (U i : E)) = c := by
        rw [← map_add]
        exact (congrArg (F₀ v) (hN i (F f))).trans (hsource v hv f)
      change L₀ v (U i : E) + P₀ v (U i : E) - c = P₀ v (U i : E) - F₀ v (B i (U i : E))
      rw [h₁, ← h₂]
      ring
    have hp : Tendsto (fun i ↦ ‖p i‖ * ((K * ‖F‖) * ‖f‖)) g (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := P₀ v)).sub ((hP v hv).mono_left hgl)).norm.mul_const
        ((K * ‖F‖) * ‖f‖)
      simpa only [sub_self, norm_zero, zero_mul] using h
    have hz : Tendsto (fun i ↦ (L₀ v + P₀ v) (U i : E) - c) g (𝓝 0) := by
      refine squeeze_zero_norm (fun i ↦ ?_) hp
      rw [heq]
      exact ((p i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hU i) (norm_nonneg _))
    have hz' := hz.add_const c
    simp only [sub_add_cancel, zero_add] at hz'
    rw [hform' v hv]
    exact tendsto_nhds_unique (hweak ((L₀ v + P₀ v).comp W.subtypeL)) hz'
  let Z : Submodule ℝ V := Submodule.span ℝ (inc '' Loc)
  let r : (V →L[ℝ] ℝ) →L[ℝ] (Z →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ Z.subtypeL
  let J : S₂ →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).precompR V |>.flip (periodicEnergyProj d R₀ none)
  let P₁ : W →L[ℝ] (Z →L[ℝ] ℝ) := r.comp ((periodicEnergyForm d R₀ A).comp T)
  let J₁ : S₂ →L[ℝ] (Z →L[ℝ] ℝ) := r.comp J
  have hsol' (f : S₂) : ∃ u : W, ‖u‖ ≤ (K * ‖F‖) * ‖f‖ ∧ P₁ u = J₁ f := by
    obtain ⟨u, hu, hs⟩ := hsol f
    refine ⟨u, hu, DFunLike.ext (P₁ u) (J₁ f) fun z ↦ ?_⟩
    have hle : Z ≤ (periodicEnergyForm d R₀ A (T u) - J f).ker := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      change periodicEnergyForm d R₀ A (T u) (inc v) - J f (inc v) = 0
      exact sub_eq_zero.mpr (hs v hv)
    exact sub_eq_zero.mp
      (show periodicEnergyForm d R₀ A (T u) z - J f z = 0 from hle z.property)
  obtain ⟨H, hH, he⟩ := exists_boundedLinearSolver_of_solvable
    (U := W) (F := Z →L[ℝ] ℝ) (S := S₂) P₁ J₁
    (mul_nonneg hK (norm_nonneg F)) hsol'
  refine ⟨T.comp H, (T.opNorm_comp_le H).trans
    (mul_le_mul_of_nonneg_left hH (norm_nonneg T)), fun f v hv ↦ ?_⟩
  exact DFunLike.congr_fun (DFunLike.congr_fun he f)
    ⟨inc v, Submodule.subset_span ⟨v, hv, rfl⟩⟩

end NLW
