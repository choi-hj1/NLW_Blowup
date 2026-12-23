module

public import NLW.Acoustic.ShiftedActualSolver
import all NLW.Acoustic.ShiftedActualSolver

/-! # The regularized periodic solves of the joined problem

Section 5.6 and Theorem 3(i). The proof of `exists_periodicEnergySolver_of_joinedCompactBound`
passes through regularized solves and keeps only the limit solver. Here these solves are returned,
with their linear dependence on the source, uniform bound, regularized equation, and the consistency
of that equation with the form. Each solve is the periodic readback of the radial solve of a source
`g` satisfying `g + B i (G g) = F f`, which determines `g`. Thus higher order estimates of the
regularized joined problem apply to it.
-/

public section

open Filter MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R₀ : ℝ)
variable {R a b S : ℝ} {J Q : Type*}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "V" => (periodicDirichletEnergy d R₀ : Type _)
local notation "Core" => periodicDirichletCore R₀
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "E" => JoinedPhysicalModalL2 R a b S

/-- **The regularized solves** (Section 5.6). Under the hypotheses of
`exists_periodicEnergySolver_of_joinedCompactBound` with the regularization converging in norm
against each test, the regularized solves `U i` and their equations `P i` satisfy the hypotheses of
`exists_selectedPeriodicSolver_of_regularized`. The last clause identifies `U i f` as the readback
of the unique regularized joined solve with source `F f`. -/
theorem exists_regularizedPeriodicSolves_of_joinedCompactBound
    {ι : Type*} {l : Filter ι} (hab : a < b)
    (test : J → E →L[ℝ] ℝ) (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (hG : ∀ f q, lhs q (G f : E) = rhs q f)
    (L₀ : Core → E →L[ℝ] ℝ) (F₀ : Core → Src →L[ℝ] ℝ)
    (combine : Core → ℕ → Q →₀ ℝ)
    (hL : ∀ v u, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * lhs q u) atTop (𝓝 (L₀ v u)))
    (hF : ∀ v f, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * rhs q f) atTop (𝓝 (F₀ v f)))
    (B : ι → E →L[ℝ] Src) (hcompact : ∀ i, IsCompactOperator (B i))
    {K : ℝ} (hK : 0 ≤ K) {Dsrc : Set Src} (hDsrc : Dense Dsrc)
    (hbound : ∀ i g, g ∈ Dsrc → ‖(G g : E)‖ ≤ K * ‖g + B i (G g)‖)
    {B₀ : E →L[ℝ] Src} (hB : ∀ v, Tendsto (fun i ↦ (F₀ v).comp (B i)) l (𝓝 ((F₀ v).comp B₀)))
    (T : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : V →L[ℝ] E) (hread : ∀ u, embed (T u) = u.val)
    (F : S₂ →L[ℝ] Src) (A : PeriodicEnergyCoefficients I R₀)
    (hA : ∀ p v : Core,
      (L₀ v + (F₀ v).comp B₀) (embed (periodicDirichletCoreInclusion d R₀ p)) =
        periodicEnergyForm d R₀ A (periodicDirichletCoreInclusion d R₀ p)
          (periodicDirichletCoreInclusion d R₀ v))
    (hsource : ∀ f v, F₀ v (F f) =
      periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v)) :
    ∃ (U : ι → S₂ →L[ℝ] V) (P : ι → Core → V →L[ℝ] ℝ),
      (∀ i, ‖U i‖ ≤ ‖T‖ * K * ‖F‖) ∧
      (∀ i f v, P i v (U i f) =
        periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v)) ∧
      (∀ v, Tendsto (fun i ↦ P i v) l
        (𝓝 ((periodicEnergyForm d R₀ A).flip (periodicDirichletCoreInclusion d R₀ v)))) ∧
      ∀ i f, ∃ g : Src, U i f = T (G g) ∧ ∀ g' : Src, g' + B i (G g' : E) = F f ↔ g' = g := by
  let W := joinedDirichletEnergy test (joinedPhysicalModalTrace hab)
  let G' : Src →L[ℝ] E := W.subtypeL.comp G
  have hbound' (i : ι) (g : Src) : ‖G' g‖ ≤ K * ‖g + B i (G' g)‖ := by
    have hcl : IsClosed {f : Src | ‖G' f‖ ≤ K * ‖f + B i (G' f)‖} :=
      isClosed_le G'.continuous.norm
        (continuous_const.mul (continuous_id.add ((B i).continuous.comp G'.continuous)).norm)
    exact closure_minimal (fun f hf ↦ hbound i f hf) hcl (hDsrc g)
  have hs (i : ι) := exists_compactRegularizedSourceSolver_of_bound G' (B i) (hcompact i)
    (hbound' i)
  choose N hN hNb using hs
  let U (i : ι) : S₂ →L[ℝ] V := (T.comp G).comp ((N i).comp F)
  let P (i : ι) (v : Core) : V →L[ℝ] ℝ := (L₀ v + (F₀ v).comp (B i)).comp embed
  refine ⟨U, P, fun i ↦ ?_, fun i f v ↦ ?_, fun v ↦ ?_, fun i f ↦ ⟨N i (F f), rfl, fun g' ↦ ?_⟩⟩
  · refine (U i).opNorm_le_bound (by positivity) fun f ↦ ?_
    calc
      ‖U i f‖ ≤ ‖T‖ * ‖G (N i (F f))‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (K * ‖F f‖) := mul_le_mul_of_nonneg_left (hNb i _) (norm_nonneg T)
      _ = (‖T‖ * K) * ‖F f‖ := (mul_assoc ..).symm
      _ ≤ (‖T‖ * K) * (‖F‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (F.le_opNorm f) (by positivity)
      _ = _ := (mul_assoc ..).symm
  · change L₀ v (embed (U i f)) + F₀ v (B i (embed (U i f))) = _
    rw [show embed (U i f) = (G (N i (F f)) : E) from hread _, ← hsource]
    have hbase (g : Src) : L₀ v (G g) = F₀ v g := by
      apply tendsto_nhds_unique (hL v (G g))
      exact (hF v g).congr fun n ↦
        Finset.sum_congr rfl fun q _ ↦ congrArg (_ * ·) (hG g q).symm
    rw [hbase, ← map_add]
    exact congrArg (F₀ v) (hN i (F f))
  · have ht : Tendsto (fun i ↦ P i v) l (𝓝 ((L₀ v + (F₀ v).comp B₀).comp embed)) :=
      tendsto_add_comp_fixed_shiftedActual (hB v) (L₀ v) embed
    have he : (L₀ v + (F₀ v).comp B₀).comp embed =
        (periodicEnergyForm d R₀ A).flip (periodicDirichletCoreInclusion d R₀ v) := by
      have hd : DenseRange (periodicDirichletCoreInclusion d R₀) :=
        denseRange_periodicDirichletCoreInclusion d R₀
      apply ContinuousLinearMap.ext_on (s := Set.range (periodicDirichletCoreInclusion d R₀))
        ((show Dense (Set.range (periodicDirichletCoreInclusion d R₀)) from hd).mono
          Submodule.subset_span)
      rintro _ ⟨p, rfl⟩
      exact hA p v
    rwa [← he]
  · constructor
    · intro h
      have hz : (g' - N i (F f)) + B i (G' (g' - N i (F f))) = 0 := by
        have h₁ : g' + B i (G' g') = F f := h
        have h₂ : N i (F f) + B i (G' (N i (F f))) = F f := hN i (F f)
        rw [map_sub, map_sub, sub_add_sub_comm, h₁, h₂, sub_self]
      have hb := hbound' i (g' - N i (F f))
      rw [hz, norm_zero, mul_zero, norm_le_zero_iff] at hb
      rw [hb, map_zero, add_zero] at hz
      exact sub_eq_zero.mp hz
    · rintro rfl
      exact hN i (F f)

end NLW
