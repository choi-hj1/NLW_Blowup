module

public import NLW.Acoustic.OuterSlowHeight
import NLW.Acoustic.OuterSlowUnique
public import NLW.Acoustic.ScaledModelEstimate
import NLW.Angular.LaplacianCommute
import NLW.Cauchy.Rotation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The slow solution solves the model equation

Lemma 4.7 (Section 4.5) in the form in which the comparison enters the coefficient estimates of
Section 6.3. The graph function `G (a, κ, y) = P (1 + ε² c₀ - κ, y)` satisfies the leading equation
(3.6) (Section 3.1) without damping and with `L = ε² ℓ`, on the exact sphere of radius `J`. The
solution has only finitely many derivatives, so the round Laplacian is computed for functions which
are twice continuously differentiable at one point.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

section Laplacian

/-- The generator of the rotations in the plane `(i, j)`. -/
private noncomputable def planeGenerator (i j : Fin 3) : Space →L[ℝ] Space :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ j) -
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem angular_of_differentiableAt {u : Space → ℝ} {i j : Fin 3} (hij : i ≠ j)
    {y : UnitSphere} (hu : DifferentiableAt ℝ u y) :
    sphereAngularDerivative i j (fun z => u (z : Space)) y =
      fderiv ℝ u y (planeGenerator i j y) := by
  rw [sphereAngularDerivative, dite_eq_left hij]
  have hr := hasDerivAt_rot_plane i j hij 0 (y : Space)
  have hu' : HasFDerivAt u (fderiv ℝ u y) (rotPlane i j hij 0 (y : Space)) := by
    rw [rot_plane_zero_apply]
    exact hu.hasFDerivAt
  have h := hu'.comp_hasDerivAt (0 : ℝ) hr
  rw [rot_plane_zero_apply] at h
  exact h.deriv

private theorem angular_sq_of_contDiffAt {u : Space → ℝ} (i j : Fin 3) {y : UnitSphere}
    (hu : ContDiffAt ℝ 2 u y) :
    sphereAngularDerivative i j (sphereAngularDerivative i j (fun z => u (z : Space))) y =
      if i = j then 0 else
        fderiv ℝ (fderiv ℝ u) y (planeGenerator i j y) (planeGenerator i j y) +
          fderiv ℝ u y (planeGenerator i j (planeGenerator i j y)) := by
  by_cases hij : i = j
  · subst j
    simp only [sphereAngularDerivative, ne_eq, not_true_eq_false, dite_false, ite_true]
  · have hev : ∀ᶠ z : UnitSphere in 𝓝 y, DifferentiableAt ℝ u z :=
      (continuous_subtypeVal.tendsto y).eventually ((hu.eventually (by simp)).mono fun z hz =>
        hz.differentiableAt (by simp))
    have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) (y : Space) :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have hZ := hd.clm_apply (planeGenerator i j).hasFDerivAt
    rw [ite_eq_right hij, (sphereAngularDerivative_congr_nhds (u := sphereAngularDerivative i j
        (fun z => u (z : Space))) (v := fun z => fderiv ℝ u z (planeGenerator i j z))
      (hev.mono fun z hz => angular_of_differentiableAt hij hz) i j).eq_of_nhds,
      angular_of_differentiableAt (u := fun z => fderiv ℝ u z (planeGenerator i j z)) hij
        hZ.differentiableAt, hZ.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring

/-- The intrinsic Laplacian of the restriction of a function which is `C²` at a
point of the unit sphere. -/
theorem sphereLaplacian_eq_of_contDiffAt {u : Space → ℝ} {y : UnitSphere}
    (hu : ContDiffAt ℝ 2 u y) :
    sphereLaplacian (fun z => u (z : Space)) y = sphericalLaplaceAt u y := by
  let D := fderiv ℝ u y
  let H := fderiv ℝ (fderiv ℝ u) y
  have hsymm : ∀ v w, H v w = H w v := hu.isSymmSndFDerivAt (by simp)
  let q : Space → ℝ := fun z => D (z - y) + (1 / 2 : ℝ) * H (z - y) (z - y)
  have hsub (z : Space) : HasFDerivAt (fun z : Space => z - y) (ContinuousLinearMap.id ℝ Space) z :=
    (hasFDerivAt_id z).sub_const _
  have hq (z : Space) : HasFDerivAt q (D + H (z - y)) z := by
    have h₁ := D.hasFDerivAt.comp z (hsub z)
    have h₂ := (H.hasFDerivAt.comp z (hsub z)).clm_apply (hsub z)
    refine (h₁.add (h₂.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Function.comp_apply]
    rw [hsymm v (z - y)]
    ring
  have hq₁ : fderiv ℝ q = fun z => D + H (z - y) := funext fun z => (hq z).fderiv
  have hq₂ : fderiv ℝ (fderiv ℝ q) y = H := by
    rw [hq₁]
    exact ((H.hasFDerivAt.comp (y : Space) (hsub y)).const_add D).fderiv
  have hqs : ContDiff ℝ ∞ q := by
    have hs : ContDiff ℝ ∞ (fun z : Space => z - y) := contDiff_id.sub contDiff_const
    exact (D.contDiff.comp hs).add (contDiff_const.mul ((H.contDiff.comp hs).clm_apply hs))
  have hq₀ : fderiv ℝ q y = D := by rw [(hq y).fderiv, sub_self, map_zero, add_zero]
  have hL : sphereLaplacian (fun z => u (z : Space)) y =
      sphereLaplacian (fun z => q (z : Space)) y := by
    simp only [sphereLaplacian]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [angular_sq_of_contDiffAt i j hu,
      angular_sq_of_contDiffAt i j (hqs.contDiffAt.of_le (by simp)), hq₂, hq₀]
  rw [hL, sphereLaplacian_restrict hqs]
  have hi : iteratedFDeriv ℝ 2 q (y : Space) = iteratedFDeriv ℝ 2 u y := by
    ext v
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hq₂]
  rw [sphericalLaplaceAt, sphericalLaplaceAt, hq₂, hq₀,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [hi]
  rfl

end Laplacian

/-- The potential of a slow solution as a function of the time `a`, of `κ` and of the
ambient spatial variable. It does not depend on `a`. -/
@[expose] noncomputable def outerSlowGraph (ε c₀ : ℝ) (P : ℝ × Space → ℝ) (p : ℝ × ℝ × Space) : ℝ :=
  P (roundSlowPacketTime ε c₀ p.2.1, p.2.2)

variable {ε c₀ ℓ J a b : ℝ} {k : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
  {V P : ℝ × Space → ℝ}

/-- (3.6) without damping for the slow solution, at all heights whose graph parameter `s = 1 + ε² c₀
- κ` is interior to the interval. The radial derivative of the potential is `V / 2`. -/
theorem OuterSlowSolution.modelGraphRhs_eq_zero (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P)
    (hk : 1 ≤ k) (hD : IsOpen D) {κ : ℝ} (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    {y : UnitSphere} (hy : y ∈ D) (τ : ℝ) :
    phaseGraphRadial (outerSlowGraph ε c₀ P) (τ, κ, (y : Space)) =
      V (roundSlowPacketTime ε c₀ κ, (y : Space)) ∧
    acousticModelGraphRhs J (ε ^ 2 * ℓ) 0 (outerSlowGraph ε c₀ P) τ κ y = 0 := by
  let σ : ℝ × ℝ × Space → ℝ × Space := fun p => (roundSlowPacketTime ε c₀ p.2.1, p.2.2)
  let O : Set (ℝ × Space) := Ioo a b ×ˢ outerSlowCone D
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_outerSlowCone hD)
  have hσ (p : ℝ × ℝ × Space) : HasFDerivAt σ
      ((-(ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))) p :=
    ((((ContinuousLinearMap.fst ℝ ℝ Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).hasFDerivAt).const_sub (1 + ε ^ 2 * c₀)).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).hasFDerivAt
  have hp₀ : σ (τ, κ, (y : Space)) ∈ O := ⟨hκ, coe_mem_outerSlowCone hy⟩
  have hnhds {q : ℝ × Space} (hq : q ∈ O) : Icc a b ×ˢ outerSlowCone D ∈ 𝓝 q :=
    mem_of_superset (hO.mem_nhds hq) (prod_mono Ioo_subset_Icc_self le_rfl)
  have hV {q : ℝ × Space} (hq : q ∈ O) : DifferentiableAt ℝ V q :=
    (h.velocity_smooth.contDiffAt (hnhds hq)).differentiableAt
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk))
  have hP {q : ℝ × Space} (hq : q ∈ O) : ContDiffAt ℝ 2 P q :=
    (h.potential_smooth.contDiffAt (hnhds hq)).of_le (by exact_mod_cast Nat.succ_le_succ hk)
  have hPt {q : ℝ × Space} (hq : q ∈ O) : fderiv ℝ P q (1, 0) = -(1 / 2 : ℝ) * V q := by
    have h₁ : HasDerivAt (fun s => P (s, q.2)) (fderiv ℝ P q (1, 0)) q.1 :=
      ((hP hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    have h₂ := (h.potential_rate q.1 (Ioo_subset_Icc_self hq.1) _ hq.2.2).hasDerivAt
      (Icc_mem_nhds hq.1.1 hq.1.2)
    simp only [h.potential_radial, h.velocity_radial] at h₂
    exact h₁.unique h₂
  have hR {p : ℝ × ℝ × Space} (hp : σ p ∈ O) :
      phaseGraphRadial (outerSlowGraph ε c₀ P) p = V (σ p) := by
    have hd : HasFDerivAt (outerSlowGraph ε c₀ P) _ p :=
      ((hP hp).differentiableAt (by simp)).hasFDerivAt.comp p (hσ p)
    rw [phaseGraphRadial, hd.fderiv]
    have he : ((-(ContinuousLinearMap.fst ℝ ℝ Space).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
          ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))
            ((0 : ℝ), (1 : ℝ), (0 : Space)) = -((1 : ℝ), (0 : Space)) := by
      ext <;> simp
    rw [ContinuousLinearMap.comp_apply, he, map_neg, hPt hp]
    ring
  refine ⟨hR hp₀, ?_⟩
  have hev : phaseGraphRadial (outerSlowGraph ε c₀ P) =ᶠ[𝓝 (τ, κ, (y : Space))] V ∘ σ :=
    ((hσ _).continuousAt.eventually (hO.mem_nhds hp₀)).mono fun p hp => hR hp
  have hRd : HasFDerivAt (phaseGraphRadial (outerSlowGraph ε c₀ P)) _ (τ, κ, (y : Space)) :=
    ((hV hp₀).hasFDerivAt.comp _ (hσ _)).congr_of_eventuallyEq hev
  obtain ⟨q, hq, he⟩ := h.equation _ (Ioo_subset_Icc_self hκ) y hy
  have hline : HasDerivAt (fun s : ℝ => (s, (y : Space))) ((1 : ℝ), (0 : Space))
      (roundSlowPacketTime ε c₀ κ) :=
    (hasDerivAt_id (roundSlowPacketTime ε c₀ κ)).prodMk
      (hasDerivAt_const (roundSlowPacketTime ε c₀ κ) (y : Space))
  have hVt : fderiv ℝ V (σ (τ, κ, (y : Space))) (1, 0) = q :=
    ((hV hp₀).hasFDerivAt.comp_hasDerivAt (roundSlowPacketTime ε c₀ κ) hline).unique
        (hq.hasDerivAt (Icc_mem_nhds hκ.1 hκ.2))
  have hlap : sphericalLaplaceAt (fun z => outerSlowGraph ε c₀ P (τ, κ, z)) (y : Space) =
      sphereLaplacian (fun z => P (roundSlowPacketTime ε c₀ κ, (z : Space))) y := by
    refine (sphereLaplacian_eq_of_contDiffAt ?_).symm
    exact (hP hp₀).comp (y : Space) (contDiffAt_const.prodMk contDiffAt_id)
  have e₁ : ((-(ContinuousLinearMap.fst ℝ ℝ Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))
          ((0 : ℝ), (1 : ℝ), (0 : Space)) = -((1 : ℝ), (0 : Space)) := by
    ext <;> simp
  have e₂ : ((-(ContinuousLinearMap.fst ℝ ℝ Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))
          ((1 : ℝ), (0 : ℝ), (0 : Space)) = 0 := by
    ext <;> simp
  rw [acousticModelGraphRhs]
  dsimp only
  rw [hRd.fderiv, hR hp₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e₁, e₂,
    map_neg, map_zero, hVt, sphericalLaplaceAtRadius, hlap]
  change 0 + (κ - 1 / V (roundSlowPacketTime ε c₀ κ, (y : Space))) * -q + _ / 2 +
    0 * V (roundSlowPacketTime ε c₀ κ, (y : Space)) + 2 * (ε ^ 2 * ℓ) = 0
  have hA : κ - 1 / V (roundSlowPacketTime ε c₀ κ, (y : Space)) =
      -outgoingSlowA ε c₀ (roundSlowPacketTime ε c₀ κ)
        (V (roundSlowPacketTime ε c₀ κ, (y : Space))) := by
    unfold outgoingSlowA roundSlowPacketTime
    ring
  rw [hA]
  linear_combination he

end NLW
