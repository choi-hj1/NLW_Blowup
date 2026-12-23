module

public import NLW.Acoustic.ShiftedInteriorSectionTrace
public import NLW.Acoustic.ShiftedPhysicalCompletion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Scalar compatibility in the completed shifted system

The completed matrix equations recover the ordinary gradient evolution.
Matched scalar traces therefore propagate as gradients, and the added
cyclic projection vanishes on the reconstructed potential jets.
-/

public section

open Set
open scoped BigOperators Matrix NNReal

namespace NLW

private theorem potential_mass_action (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ℝ) (U : Fin 5 → ℝ) :
    finiteGraphPotentialMass A N *ᵥ Fin.cases h U =
      Fin.cases h (finiteGraphMass A N *ᵥ U) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [finiteGraphPotentialMass, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_succ (n := 5), Fin.cases_zero, Fin.cases_succ, zero_mul, one_mul,
      Finset.sum_const_zero, add_zero, zero_add]

private theorem potential_flux_action (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) (h : ℝ) (U : Fin 5 → ℝ) :
    finiteGraphPotentialPrincipal ε η A b T N k *ᵥ Fin.cases h U =
      Fin.cases 0 (finiteGraphPrincipal ε η A b T N k *ᵥ U) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [finiteGraphPotentialPrincipal, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_succ (n := 5), Fin.cases_zero, Fin.cases_succ, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]

section Derivations

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The mass and flux rows recover the potential equation and the unweighted
gradient evolution at a point. The gradient entries are independent fields. -/
theorem finite_graph_kinematic_rows_of_matrix_system
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) (p : Fin 4 → R) {ε η A μ : ℝ} (hε : ε ≠ 0) (hμ : 0 < μ)
    (T e : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) (c z f : ℝ)
    (hmass : ∀ w : Fin 6 → ℝ, μ * (∑ i, w i ^ 2) ≤
      w ⬝ᵥ (finiteGraphPotentialMass A N *ᵥ w))
    (hsys :
      let U := fun g : R → ℝ => Fin.cases (g h)
        (Fin.cases (g (u + η • p 0)) (fun i => g (finiteGraphWeight ε i • p i)))
      finiteGraphPotentialMass A N *ᵥ U (ev ∘ Dₜ) +
        (∑ k, finiteGraphPotentialPrincipal ε η A (ev b) T N k *ᵥ U (ev ∘ Y k)) =
        finiteGraphLowerMatrix ε η A (ev b) c z e (fun i => ev (Y i b)) N *ᵥ U ev +
          Fin.cases 0 (Fin.cases f fun _ => 0)) :
    ev (Dₜ h) = ev (b * u) ∧
      let v := u + η • p 0
      let q := fun i => finiteGraphWeight ε i • p i
      ∀ i, ev (Dₜ (q i) + η • (b * Y 0 (q i)) - b * (finiteGraphWeight ε i • Y i v)) =
        ev ((finiteGraphWeight ε i • Y i b) * u) := by
  dsimp only at hsys
  let v := u + η • p 0
  let q := fun i => finiteGraphWeight ε i • p i
  let qt := fun i => ev (Dₜ (q i))
  let qy := fun k i => ev (Y k (q i))
  let vy := fun k => ev (Y k v)
  let β := fun k => ev (Y k b)
  have hu : finiteGraphOrdinaryVelocity ε η (ev v) (fun i => ev (q i)) = ev u := by
    simpa only [v, q, map_add, map_smul, smul_eq_mul] using
      (finite_graph_ordinary_velocity_eq (η := η) (u := ev u) (fun i => ev (p i)) hε)
  simp_rw [potential_mass_action, potential_flux_action, finite_graph_mass_mulVec,
    finite_graph_principal_mulVec, finite_graph_lower_matrix_mulVec] at hsys
  constructor
  · have hh := congrFun hsys (0 : Fin 6)
    simp only [Pi.add_apply, Finset.sum_apply, Fin.cases_zero, Finset.sum_const_zero, add_zero,
      Function.comp_apply, finiteGraphLowerAction] at hh
    rw [hu] at hh
    simpa only [map_mul] using hh
  · have hflux (i : Fin 4) :
        (∑ k, (-ev b * (N * finiteGraphJ ε) i k * vy k +
          if k = 0 then η * ev b * (N *ᵥ qy k) i else 0)) =
        (η * ev b) * (N *ᵥ qy 0) i - ev b * (N *ᵥ (finiteGraphJ ε *ᵥ vy)) i := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
        Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
      ring
    have hg : N *ᵥ (qt + (η * ev b) • qy 0 - ev b • (finiteGraphJ ε *ᵥ vy)) =
        N *ᵥ ((ev u) • (finiteGraphJ ε *ᵥ β)) := by
      funext i
      have hi := congrFun hsys i.succ.succ
      simp only [Pi.add_apply, Finset.sum_apply, Fin.cases_succ, add_zero, Function.comp_apply,
        finiteGraphLowerAction] at hi
      change (N *ᵥ qt) i + _ = (N *ᵥ
        (finiteGraphOrdinaryVelocity ε η (ev v) (fun j => ev (q j)) •
          (finiteGraphJ ε *ᵥ β))) i at hi
      rw [hu, hflux i] at hi
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_sub_assoc]
      exact hi
    change ∀ i : Fin 4, ev (Dₜ (q i) + η • (b * Y 0 (q i)) -
      b * (finiteGraphWeight ε i • Y i v)) = ev ((finiteGraphWeight ε i • Y i b) * u)
    intro i
    have hi := congrFun (finite_graph_gradient_mulVec_injective_of_mass_lower hμ hmass hg) i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, finite_graph_j_mulVec] at hi
    simp only [map_add, map_sub, map_mul, map_smul, smul_eq_mul]
    convert hi using 1 <;> dsimp only [qt, qy, vy, β] <;> ring

/-- Rotation redundancy kills the completion on a matched weighted gradient
and in the contraction with the reconstructed ordered second jet. -/
theorem shifted_rotation_completion_eq_of_gradient
    (ev : R →ₐ[ℝ] ℝ) (Y : Fin 4 → Derivation ℝ R R)
    (h : R) (p : Fin 4 → R) (ε J : ℝ) (y : Space)
    (restrict : R → Space → ℝ)
    (hrot : ∀ (i : Fin 3) g, ev (Y i.succ g) = shiftedRotation (J / ε) i (restrict g) y)
    (hp : ∀ i, ev (p i) = ev (Y i h))
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    shiftedRotationProjector y *ᵥ (fun i => ev (finiteGraphWeight ε i • p i)) = 0 ∧
      finiteGraphContract (finiteGraphComplete (shiftedRotationKernel y) M)
        (Matrix.of fun i j => ev (Y i (Y j h))) =
      finiteGraphContract M (Matrix.of fun i j => ev (Y i (Y j h))) := by
  constructor
  · have hk : shiftedRotationKernel y ⬝ᵥ (fun i : Fin 3 => ev (p i.succ)) = 0 := by
      simp only [dotProduct, hp, hrot, sum_shifted_rotation_eq_zero]
    have hw : (fun i => ev (finiteGraphWeight ε i • p i)) =
        finiteGraphJ ε *ᵥ (fun i => ev (p i)) := by
      funext i
      rw [finite_graph_j_mulVec, map_smul, smul_eq_mul]
    rw [hw]
    exact finite_graph_kernel_projector_gradient ε (shiftedRotationKernel y) (fun i => ev (p i)) hk
  · apply finite_graph_complete_contract
    intro j
    simp only [Matrix.of_apply, hrot, sum_shifted_rotation_eq_zero]

end Derivations

section Slab

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommRing R] [Algebra ℝ R]

/-- The potential row and the cancelled gradient rows on a closed slab
propagate a matched shifted trace. Spatial differentiation of the initial
trace supplies the initial curl. The homogeneous transport is solved on
the clock lift, and both endpoints belong to the conclusion. -/
theorem finite_graph_gradient_of_matched_shifted_trace
    {a T ε η : ℝ} (ha : a ≤ T) (hε : ε ≠ 0) {B L : ℝ≥0}
    (ev : ℝ × E → R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h h₀ u₀ : R) (p : Fin 4 → R) (d₀ : E) (d : Fin 4 → E → E)
    (hd₀ : ∀ x, d 0 x = d₀)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (hdiff : ∀ (g : R) t, t ∈ Icc a T → ∀ x,
      DifferentiableAt ℝ (fun q => ev q g) (t, x))
    (htime : ∀ (g : R) t, t ∈ Icc a T → ∀ x,
      fderiv ℝ (fun q => ev q g) (t, x) (1, 0) = ev (t, x) (Dₜ g))
    (hspace : ∀ (g : R) t, t ∈ Icc a T → ∀ x i,
      fderiv ℝ (fun q => ev q g) (t, x) (0, d i x) = ev (t, x) (Y i g))
    (hB : ∀ t ∈ Icc a T, ∀ x, ‖ev (t, x) b‖ ≤ B)
    (hL : ∀ t ∈ Icc a T, ∀ x, ‖ev (t, x) (Y 0 b)‖ ≤ L)
    (htrace : ∀ x k, ev (a, x) (shiftedInteriorState ε η h u p k) =
      ev (a, x) (shiftedInteriorState ε η h₀ u₀ (fun i => Y i h₀) k))
    (hrows : ∀ t ∈ Icc a T, ∀ x,
      ev (t, x) (Dₜ h) = ev (t, x) (b * u) ∧
        let v := u + η • p 0
        let q := fun i => finiteGraphWeight ε i • p i
        ∀ i, ev (t, x) (Dₜ (q i) + η • (b * Y 0 (q i)) -
          b * (finiteGraphWeight ε i • Y i v)) =
          ev (t, x) ((finiteGraphWeight ε i • Y i b) * u)) :
    ∀ t ∈ Icc a T, ∀ x i, ev (t, x) (p i) = ev (t, x) (Y i h) := by
  have hsection (t : ℝ) (ht : t ∈ Icc a T) {g k : R}
      (hgk : ∀ x, ev (t, x) g = ev (t, x) k) (x : E) (i : Fin 4) :
      ev (t, x) (Y i g) = ev (t, x) (Y i k) := by
    have hline : HasDerivAt (fun s : ℝ => (t, x + s • d i x)) (0, d i x) 0 := by
      simpa only [one_smul] using HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t)
        (((hasDerivAt_id' (0 : ℝ)).smul_const (d i x)).const_add x)
    have hd (f : R) : HasDerivAt (fun s : ℝ => ev (t, x + s • d i x) f)
        (ev (t, x) (Y i f)) 0 := by
      have hf : HasFDerivAt (fun q => ev q f) (fderiv ℝ (fun q => ev q f) (t, x))
          (t, x + (0 : ℝ) • d i x) := by
        simpa only [zero_smul, add_zero] using (hdiff f t ht x).hasFDerivAt
      have hh := hf.comp_hasDerivAt 0 hline
      simpa only [zero_smul, add_zero, hspace f t ht x i, Function.comp_def] using hh
    rw [← (hd g).deriv, ← (hd k).deriv]
    exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun s => hgk (x + s • d i x))
  have hnormal (g : R) (t : ℝ) (ht : t ∈ Icc a T) (x : E) :
      HasDerivAt (fun r => ev (r, x) g) (ev (t, x) (Dₜ g)) t := by
    have hline : HasDerivAt (fun r => (r, x)) (1, 0) t :=
      HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x)
    exact ((hdiff g t ht x).hasFDerivAt.comp_hasDerivAt t hline).congr_deriv (htime g t ht x)
  let z := fun i => Y 0 (p i) - Y i (p 0)
  have hpotential (x : E) : ev (a, x) h = ev (a, x) h₀ := htrace x 0
  have hinit (i : Fin 4) (x : E) : ev (a, x) (p i) = ev (a, x) (Y i h) := by
    have hi := htrace x i.succ.succ
    change ev (a, x) (finiteGraphWeight ε i • p i) =
      ev (a, x) (finiteGraphWeight ε i • Y i h₀) at hi
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hi
    have hw : finiteGraphWeight ε i ≠ 0 := by
      by_cases h0 : i = 0
      · simpa only [finiteGraphWeight, h0, ite_true] using pow_ne_zero 2 hε
      · simpa only [finiteGraphWeight, h0, ite_false] using (one_ne_zero : (1 : ℝ) ≠ 0)
    exact (mul_left_cancel₀ hw hi).trans
      (hsection a ⟨le_rfl, ha⟩ hpotential x i).symm
  have hzinit (i : Fin 4) (x : E) : ev (a, x) (z i) = 0 := by
    change ev (a, x) (Y 0 (p i) - Y i (p 0)) = 0
    rw [map_sub, hsection a ⟨le_rfl, ha⟩ (hinit i) x 0,
      hsection a ⟨le_rfl, ha⟩ (hinit 0) x i, hY i h, sub_self]
  have hp (t : ℝ) (ht : t ∈ Icc a T) (i : Fin 4) (x : E) :
      ev (t, x) (Dₜ (p i)) = ev (t, x) (Y i (b * u) - η • (b * z i)) := by
    let e := ev (t, x)
    let P := Matrix.of fun j k => e (Y j (p k))
    have he := (finite_graph_gradient_eq_iff (η := η) (b := e b) (u := e u) hε
      (fun j => e (Dₜ (p j))) (fun j => e (Y j u)) (fun j => e (Y j b)) P i).1
    change e (Dₜ (p i)) = e (Y i (b * u) - η • (b * z i))
    simpa only [P, Matrix.of_apply, z, map_sub, map_add, map_mul, map_smul, mul_assoc,
      (Y i).leibniz, smul_eq_mul, mul_comm (e u)] using he (by
        simpa only [P, Matrix.of_apply, finite_graph_j_mulVec, Derivation.map_smul, map_add,
          map_sub, map_mul, map_smul, smul_eq_mul, mul_assoc] using (hrows t ht x).2 i)
  have hp₀ (t : ℝ) (ht : t ∈ Icc a T) (x : E) :
      ev (t, x) (Dₜ (p 0)) = ev (t, x) (Y 0 (b * u)) := by
    simpa only [z, sub_self, mul_zero, smul_zero, sub_zero] using hp t ht 0 x
  intro t ht x i
  refine finite_constraint_eq_gradient (η := η) (L := L) d₀ (fun q => ev q b) (fun q => ev q (z i))
    (fun q => ev q (p i)) (fun q => ev q (Y i h)) (fun q => ev q (Y i (b * u)))
    (hdiff b) (hdiff (z i)) hB ?_ ?_ (hzinit i) ?_ ?_ (hinit i) t ht x
  · intro s hs y
    rw [← hd₀ y, hspace b s hs y 0]
    exact hL s hs y
  · intro s hs y
    have hmul : (fun q => ev q b * ev q (z i)) = (fun q => ev q (b * z i)) :=
      funext fun q => (map_mul (ev q) b (z i)).symm
    rw [hmul, htime (z i) s hs y, ← hd₀ y, hspace (b * z i) s hs y 0]
    change ev (s, y) (Dₜ (Y 0 (p i) - Y i (p 0))) = _
    rw [map_sub, htY 0 (p i), htY i (p 0), map_sub,
      hsection s hs (hp s hs i) y 0, hsection s hs (hp₀ s hs) y i,
      map_sub, (Y 0).map_smul, hY i (b * u), map_sub, map_smul, smul_eq_mul]
    ring
  · intro s hs y
    apply (hnormal (p i) s hs y).congr_deriv
    simp only [hp s hs i y, map_sub, map_smul, map_mul, smul_eq_mul, mul_assoc]
  · intro s hs y
    apply (hnormal (Y i h) s hs y).congr_deriv
    rw [htY i h, hsection s hs (fun x => (hrows s hs x).1) y i]

/-- A smooth solution of the completed physical secant system with a
matched shifted interior trace has the scalar gradient at every section.
In the physical rotations of radius `J / ε`, the redundant component and
the extra contraction of the reconstructed second jet both vanish. -/
theorem acoustic_outer_completed_trace_compatibility
    {a T ε μ : ℝ} {B L₀ : ℝ≥0} (ha : a ≤ T) (hε : ε ≠ 0) (hμ : 0 < μ)
    (ev : ℝ × E → R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h h₀ u₀ : R) (p : Fin 4 → R) (d₀ : E) (d : Fin 4 → E → E)
    (hd₀ : ∀ x, d 0 x = d₀)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (mode : FiniteGraphNormalization) (α L δ γ J : ℝ)
    (dB κ : ℝ × E → ℝ) (P Pv : ℝ × E → AcousticOuterFirstJet)
    (Hv : ℝ × E → AcousticOuterSecondJet) (YB : ℝ × E → Fin 4 → ℝ)
    (X : ℝ × E → Matrix (Fin 2) (Fin 3) ℝ) (y : ℝ × E → UnitSphere)
    (Γ : ℝ × E → Fin 4 → Fin 4 → Fin 5 → ℝ)
    (restrict : ℝ × E → R → Space → ℝ)
    (hrot : ∀ t ∈ Icc a T, ∀ x (i : Fin 3) g,
      ev (t, x) (Y i.succ g) = shiftedRotation (J / ε) i (restrict (t, x) g) (y (t, x)))
    (hb : ∀ t ∈ Icc a T, ∀ x, ev (t, x) b = mode.b ε (dB (t, x)))
    (hdiff : ∀ (g : R) t, t ∈ Icc a T → ∀ x,
      DifferentiableAt ℝ (fun q => ev q g) (t, x))
    (htime : ∀ (g : R) t, t ∈ Icc a T → ∀ x,
      fderiv ℝ (fun q => ev q g) (t, x) (1, 0) = ev (t, x) (Dₜ g))
    (hspace : ∀ (g : R) t, t ∈ Icc a T → ∀ x i,
      fderiv ℝ (fun q => ev q g) (t, x) (0, d i x) = ev (t, x) (Y i g))
    (hB : ∀ t ∈ Icc a T, ∀ x, ‖ev (t, x) b‖ ≤ B)
    (hL : ∀ t ∈ Icc a T, ∀ x, ‖ev (t, x) (Y 0 b)‖ ≤ L₀)
    (htrace : ∀ x k, ev (a, x) (shiftedInteriorState ε (mode.eta ε) h u p k) =
      ev (a, x) (shiftedInteriorState ε (mode.eta ε) h₀ u₀ (fun i => Y i h₀) k))
    (hmass : ∀ t ∈ Icc a T, ∀ x (w : Fin 6 → ℝ),
      let q := (t, x)
      μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ
        (acousticOuterCompletedMass mode ε (dB q) α L (κ q) (P q) (YB q) (X q) (y q) *ᵥ w))
    (hsys : ∀ t ∈ Icc a T, ∀ x,
      let q := (t, x)
      let U := fun g : R → ℝ => Fin.cases (g h)
        (Fin.cases (g (u + mode.eta ε • p 0)) (fun i => g (finiteGraphWeight ε i • p i)))
      acousticOuterCompletedMass mode ε (dB q) α L (κ q) (P q) (YB q) (X q) (y q) *ᵥ
          U (ev q ∘ Dₜ) +
        (∑ k, acousticOuterCompletedFlux mode ε (dB q) α L (κ q) (P q) (YB q) (X q) (y q) k
          *ᵥ U (ev q ∘ Y k)) =
        acousticOuterCompletedSecantLower mode ε (dB q) α L (κ q) δ γ (P q) (Pv q) (Hv q)
          (YB q) (X q) (y q) (fun i => ev q (Y i b)) (ev q (Dₜ b)) (Γ q) *ᵥ U (ev q) +
        acousticOuterSignedComparisonForcing mode ε (dB q)
          (acousticOuterResidual α L (κ q) δ (Pv q) (Hv q))) :
    ∀ t ∈ Icc a T, ∀ x,
      let q := (t, x)
      let C := acousticOuterCompletedPrincipal mode ε (dB q) α L (κ q) (P q) (YB q) (X q) (y q)
      let S := acousticOuterPhysicalSignedPrincipal mode ε (dB q) α L (κ q) (P q) (YB q) (X q)
      (∀ i, ev q (p i) = ev q (Y i h)) ∧
        shiftedRotationProjector (y q) *ᵥ (fun i => ev q (finiteGraphWeight ε i • p i)) = 0 ∧
        finiteGraphContract C.2.2 (Matrix.of fun i j => ev q (Y i (Y j h))) =
          finiteGraphContract S.2.2 (Matrix.of fun i j => ev q (Y i (Y j h))) := by
  have hgrad := finite_graph_gradient_of_matched_shifted_trace ha hε ev Dₜ Y b u h h₀ u₀ p d₀ d hd₀
    htY hY hdiff htime hspace hB hL htrace
  have hp := hgrad (by
    intro t ht x
    let q := (t, x)
    let C := acousticOuterCompletedPrincipal mode ε (dB q) α L (κ q) (P q) (YB q) (X q) (y q)
    let Q := acousticOuterSignedSecantLower mode ε (dB q) α L (κ q) δ γ (P q) (Pv q) (Hv q)
      (YB q) (fun i => ev q (Y i b)) (ev q (Dₜ b)) (ε⁻¹ • X q) (Γ q)
    let N := finiteGraphModifiedMatrix ε (mode.eta ε) C.1 (mode.b ε (dB q)) C.2.1 C.2.2
    have hbq : ev q b = mode.b ε (dB q) := hb t ht x
    apply finite_graph_kinematic_rows_of_matrix_system (ev q) Dₜ Y b u h p hε hμ
      C.2.1 Q.2.1 N Q.1 Q.2.2 (acousticOuterSignedComparisonSource mode ε (dB q)
        (acousticOuterResidual α L (κ q) δ (Pv q) (Hv q)))
    · exact hmass t ht x
    · dsimp only
      rw [hbq]
      exact hsys t ht x)
  intro t ht x
  exact ⟨hp t ht x, shifted_rotation_completion_eq_of_gradient (ev (t, x)) Y h p ε J
    (y (t, x)) (restrict (t, x)) (hrot t ht x) (hp t ht x) _⟩

end Slab

end NLW
