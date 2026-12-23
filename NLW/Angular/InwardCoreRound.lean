module

public import NLW.Angular.InwardPhysicalFlat
public import NLW.Angular.InwardPhasePullback

import NLW.Angular.RoundDefect
import NLW.Angular.InwardResidualHeat
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Ring

/-! # Round metric correction on the physical inward packet core -/

public section

open Filter Set Finset Polynomial
open scoped ContDiff Pointwise Topology

namespace NLW

noncomputable section

private theorem planar_uniqueDiff (a : ℝ) : UniqueDiffOn ℝ (inwardPlanarDomain a) :=
  UniqueDiffOn.prod uniqueDiffOn_univ (UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ)

private def angularDirection : InwardPlanarPoint →L[ℝ] InwardPlanarPoint :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ))).comp
    ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ)))))

/-- The signed round-minus-planar term in the physical model, with the
Hessian and gradient taken on the angular slice of the full potential. -/
@[expose] def inwardCoreRoundDefect (J : ℝ) (G : InwardPlanarPoint → ℝ)
    (q : InwardPlanarPoint) : ℝ :=
  let ψ := fun w ↦ G (q.1, q.2.1, w)
  (-(J ^ 2)⁻¹) *
    (iteratedFDeriv ℝ 2 ψ q.2.2 ![q.2.2, q.2.2] + 2 * fderiv ℝ ψ q.2.2 q.2.2) / 2

private theorem angular_slice_jet {a : ℝ} {G : InwardPlanarPoint → ℝ}
    (hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a))
    {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a)
    (j : ℕ) (v : Fin j → ℝ × ℝ) :
    iteratedFDeriv ℝ j (fun w ↦ G (q.1, q.2.1, w)) q.2.2 v =
      iteratedFDerivWithin ℝ j G (inwardPlanarDomain a) q (fun i ↦ (0, 0, v i)) := by
  let L : (ℝ × ℝ) →L[ℝ] InwardPlanarPoint :=
    (ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inr ℝ ℝ _)
  let b : InwardPlanarPoint := (q.1, q.2.1, 0)
  let s := (fun x ↦ x + b) ⁻¹' inwardPlanarDomain a
  have hs : s = inwardPlanarDomain (a - q.2.1) := by
    ext x
    change (_ ∈ univ ∧ a ≤ x.2.1 + q.2.1 ∧ _ ∈ univ) ↔
      (_ ∈ univ ∧ a - q.2.1 ≤ x.2.1 ∧ _ ∈ univ)
    simp only [mem_univ, true_and, and_true, sub_le_iff_le_add]
  have hpre : L ⁻¹' s = univ := by
    ext w
    change (_ ∈ univ ∧ a ≤ 0 + q.2.1 ∧ _ ∈ univ) ↔ w ∈ univ
    have hκ : a ≤ q.2.1 := hq.2.1
    simp only [mem_univ, and_true, zero_add, hκ]
  have hmem : L q.2.2 ∈ s := by
    change q.2.2 ∈ L ⁻¹' s
    rw [hpre]
    trivial
  have hf : ContDiffOn ℝ ∞ (fun x ↦ G (x + b)) s :=
    hG.comp (contDiff_id.add contDiff_const).contDiffOn (mapsTo_preimage _ _)
  have hc := L.iteratedFDerivWithin_comp_right hf (hs ▸ planar_uniqueDiff _)
    (hpre ▸ uniqueDiffOn_univ) hmem (show (j : ℕ∞ω) ≤ ∞ by simp)
  have hslice : (fun x ↦ G (x + b)) ∘ L = fun w ↦ G (q.1, q.2.1, w) := by
    funext w
    change G (0 + q.1, 0 + q.2.1, w + 0) = _
    rw [zero_add, zero_add, add_zero]
  have hshift : b +ᵥ s = inwardPlanarDomain a := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y + b ∈ inwardPlanarDomain a at hy
      simpa only [vadd_eq_add, add_comm] using hy
    · intro hx
      refine ⟨x - b, ?_, add_sub_cancel _ _⟩
      change x - b + b ∈ inwardPlanarDomain a
      rwa [sub_add_cancel]
  rw [hpre, iteratedFDerivWithin_univ, hslice] at hc
  rw [hc, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_comp_add_right, hshift]
  have hb : L q.2.2 + b = q := by
    change (0 + q.1, 0 + q.2.1, q.2.2 + 0) = q
    rw [zero_add, zero_add, add_zero]
  rw [hb]
  rfl

private theorem core_round_eq_within {a J : ℝ} {G : InwardPlanarPoint → ℝ}
    (hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a))
    {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    let s := inwardPlanarDomain a
    let v := angularDirection q
    inwardCoreRoundDefect J G q =
      (-2 / (4 * J ^ 2) : ℝ) *
        (fderivWithin ℝ (fderivWithin ℝ G s) s q v v + 2 * fderivWithin ℝ G s q v) := by
  intro s v
  have hs := planar_uniqueDiff a
  have h₁ := angular_slice_jet hG hq 1 (fun _ ↦ q.2.2)
  rw [iteratedFDeriv_one_apply, iteratedFDerivWithin_one_apply (hs q hq)] at h₁
  have h₂ := angular_slice_jet hG hq 2 ![q.2.2, q.2.2]
  rw [iteratedFDerivWithin_two_apply _ hs hq] at h₂
  change _ = fderivWithin ℝ (fderivWithin ℝ G s) s q v v at h₂
  change _ = fderivWithin ℝ G s q v at h₁
  dsimp only [inwardCoreRoundDefect]
  rw [h₁, h₂]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The within-slab angular formula agrees with the round model on an ambient
smooth chart, with the radial and time terms represented by the planar model. -/
theorem acousticModelGraphRhs_frameProjection_eq_planar_add_core_round
    {a J L : ℝ} (hJ : J ≠ 0) (p y : UnitSphere) (t κ : ℝ)
    {G : InwardPlanarPoint → ℝ} (hG : ContDiff ℝ ∞ G) (hκ : a ≤ κ) :
    let w := frameProjection p (J • (y : Space))
    let q := (t, κ, w)
    acousticModelGraphRhs J L 0
      (fun z ↦ G (z.1, z.2.1, frameProjection p (J • z.2.2))) t κ y =
      inwardPlanarModelResidual a L G q + inwardCoreRoundDefect J G q := by
  intro w q
  have hq : q ∈ inwardPlanarDomain a := ⟨mem_univ _, hκ, mem_univ _⟩
  have hs := planar_uniqueDiff a
  have hD {f : InwardPlanarPoint → ℝ} (hf : ContDiff ℝ ∞ f) (v : InwardPlanarPoint)
      {x : InwardPlanarPoint} (hx : x ∈ inwardPlanarDomain a) :
      inwardPlanarDeriv a v f x = fderiv ℝ f x v :=
    congrArg (fun A : InwardPlanarPoint →L[ℝ] ℝ ↦ A v)
      ((hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hs x hx))
  have hA (v : InwardPlanarPoint) : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ G x v) :=
    (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hR : ContDiff ℝ ∞ (fun x ↦ 2 * fderiv ℝ G x (0, 1, 0)) :=
    contDiff_const.mul (hA _)
  have hR' (v : InwardPlanarPoint) :
      inwardPlanarDeriv a v (fun x ↦ 2 * inwardPlanarDeriv a (0, 1, 0) G x) q =
        fderiv ℝ (fun x ↦ 2 * fderiv ℝ G x (0, 1, 0)) q v := by
    change fderivWithin ℝ (fun x ↦ 2 * inwardPlanarDeriv a (0, 1, 0) G x)
      (inwardPlanarDomain a) q v = _
    rw [fderivWithin_congr' (fun x hx ↦ congrArg (fun r : ℝ ↦ 2 * r)
      (hD hG (0, 1, 0) hx)) hq]
    exact hD hR v hq
  have hAngle (u : ℝ × ℝ) :
      inwardPlanarDeriv a (0, 0, u) (inwardPlanarDeriv a (0, 0, u) G) q =
        iteratedFDeriv ℝ 2 (fun x ↦ G (t, κ, x)) w ![u, u] := by
    let v : InwardPlanarPoint := (0, 0, u)
    let A := fderivWithin ℝ G (inwardPlanarDomain a)
    let ev := ContinuousLinearMap.apply ℝ ℝ v
    have hA' := (contDiffOn_infty_iff_fderivWithin hs).mp hG.contDiffOn |>.2
    have hd := fderiv_comp_fderivWithin q ev.differentiableAt
      (hA'.differentiableOn (by simp) q hq) (hs q hq)
    change fderivWithin ℝ (ev ∘ A) (inwardPlanarDomain a) q v = _
    rw [hd, ev.fderiv, ContinuousLinearMap.comp_apply]
    have he := angular_slice_jet hG.contDiffOn hq 2 ![u, u]
    rw [iteratedFDerivWithin_two_apply _ hs hq] at he
    exact he.symm
  rw [acousticModelGraphRhs_frameProjection hJ p y t κ (hG.of_le (by simp))]
  simp only [inwardPlanarModelResidual, inwardCoreRoundDefect, hR', hD hG _ hq,
    hAngle (1, 0), hAngle (0, 1)]
  dsimp only [q, w]
  ring

/-- The round acoustic model with `δ = 0` on the physical half-slab.
Time and radius derivatives use the half-slab, while the angular slice uses
the spherical Laplacian at radius `J`. -/
@[expose] def inwardRoundModelResidualWithin (a J L : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (t κ : ℝ) (y : UnitSphere) : ℝ :=
  let s : Set (ℝ × ℝ × Space) := univ ×ˢ Ici a ×ˢ univ
  let p := (t, κ, (y : Space))
  let R := fun x ↦ 2 * fderivWithin ℝ G s x (0, 1, 0)
  fderivWithin ℝ R s p (1, 0, 0) + (κ - 1 / R p) * fderivWithin ℝ R s p (0, 1, 0) +
    sphericalLaplaceAtRadius J (fun x ↦ G (t, κ, x)) y / 2 + 2 * L

/-- Away from the starting radius the half-slab formula is the ordinary
round acoustic model at `δ = 0`. -/
theorem inwardRoundModelResidualWithin_eq_acousticModelGraphRhs {a J L t κ : ℝ}
    (hκ : a < κ) (G : ℝ × ℝ × Space → ℝ) (y : UnitSphere) :
    inwardRoundModelResidualWithin a J L G t κ y = acousticModelGraphRhs J L 0 G t κ y := by
  let s : Set (ℝ × ℝ × Space) := univ ×ˢ Ici a ×ˢ univ
  let q := (t, κ, (y : Space))
  let R := fun x ↦ 2 * fderivWithin ℝ G s x (0, 1, 0)
  have hnear {x : ℝ × ℝ × Space} (hx : a < x.2.1) : s ∈ 𝓝 x :=
    prod_mem_nhds univ_mem (prod_mem_nhds (Ici_mem_nhds hx) univ_mem)
  have hR : R =ᶠ[𝓝 q] phaseGraphRadial G := by
    have hproj : Continuous (fun x : ℝ × ℝ × Space ↦ x.2.1) :=
      continuous_fst.comp continuous_snd
    filter_upwards [hproj.continuousAt (x := q) (Ioi_mem_nhds hκ)] with x hx
    change 2 * fderivWithin ℝ G s x (0, 1, 0) = _
    rw [fderivWithin_of_mem_nhds (hnear hx), phaseGraphRadial]
  have hd : fderivWithin ℝ R s q = fderiv ℝ (phaseGraphRadial G) q :=
    (fderivWithin_of_mem_nhds (hnear hκ)).trans hR.fderiv_eq
  change fderivWithin ℝ R s q (1, 0, 0) + (κ - 1 / R q) *
    fderivWithin ℝ R s q (0, 1, 0) +
    sphericalLaplaceAtRadius J (fun x ↦ G (t, κ, x)) y / 2 + 2 * L = _
  rw [hd, hR.eq_of_nhds]
  simp only [acousticModelGraphRhs, zero_mul, add_zero, q]

/-- The physical half-slab chart identity holds at every radius in the
half-slab, including the initial slice. -/
theorem inwardRoundModelResidualWithin_frameProjection {a J L : ℝ}
    (hJ : J ≠ 0) (p y : UnitSphere) (t κ : ℝ)
    {G : InwardPlanarPoint → ℝ} (hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a)) (hκ : a ≤ κ) :
    let w := frameProjection p (J • (y : Space))
    inwardRoundModelResidualWithin a J L
      (fun z ↦ G (z.1, z.2.1, frameProjection p (J • z.2.2))) t κ y =
      inwardPlanarModelResidual a L G (t, κ, w) + inwardCoreRoundDefect J G (t, κ, w) := by
  intro w
  let s := inwardPlanarDomain a
  let u : Set (ℝ × ℝ × Space) := univ ×ˢ Ici a ×ˢ univ
  let P : Space →L[ℝ] ℝ × ℝ :=
    J • planeProjection.comp (sphereFrame p).toContinuousLinearEquiv.toContinuousLinearMap
  let M : (ℝ × ℝ × Space) →L[ℝ] InwardPlanarPoint :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      (((ContinuousLinearMap.fst ℝ ℝ Space).prod
        (P.comp (ContinuousLinearMap.snd ℝ ℝ Space))).comp (ContinuousLinearMap.snd ℝ ℝ _))
  let q := (t, κ, (y : Space))
  let R := fun z ↦ 2 * inwardPlanarDeriv a (0, 1, 0) G z
  have hP (x : Space) : P x = frameProjection p (J • x) := by
    change J • planeProjection (sphereFrame p x) = _
    rw [frameProjection, map_smul, planeProjection_apply]
    rfl
  have hm (x : ℝ × ℝ × Space) : M x = (x.1, x.2.1, P x.2.2) := rfl
  have hmaps : MapsTo M u s := fun _ hx ↦ ⟨mem_univ _, hx.2.1, mem_univ _⟩
  have hu : UniqueDiffOn ℝ u :=
    UniqueDiffOn.prod uniqueDiffOn_univ (UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ)
  have hs := planar_uniqueDiff a
  have hq : q ∈ u := ⟨mem_univ _, hκ, mem_univ _⟩
  have ht : M (1, 0, 0) = (1, 0, 0) := by rw [hm, map_zero]
  have hr : M (0, 1, 0) = (0, 1, 0) := by rw [hm, map_zero]
  have hw : M q = (t, κ, w) := by rw [hm, hP]
  have hG' : (fun z : ℝ × ℝ × Space ↦ G (z.1, z.2.1, frameProjection p (J • z.2.2))) =
      G ∘ M := by
    funext z
    rw [Function.comp_apply, hm, hP]
  have hchain {f : InwardPlanarPoint → ℝ} (hf : ContDiffOn ℝ ∞ f s)
      {x : ℝ × ℝ × Space} (hx : x ∈ u) (v : ℝ × ℝ × Space) :
      fderivWithin ℝ (f ∘ M) u x v = fderivWithin ℝ f s (M x) (M v) := by
    have hd := hf.differentiableOn (by simp) (M x) (hmaps hx)
    exact congrArg (fun A : (ℝ × ℝ × Space) →L[ℝ] ℝ ↦ A v)
      ((hd.hasFDerivWithinAt.comp x M.hasFDerivAt.hasFDerivWithinAt hmaps).fderivWithin (hu x hx))
  have hR : EqOn (fun x ↦ 2 * fderivWithin ℝ (G ∘ M) u x (0, 1, 0)) (R ∘ M) u := by
    intro x hx
    change 2 * fderivWithin ℝ (G ∘ M) u x (0, 1, 0) = _
    rw [hchain hG hx, hr]
    rfl
  have hA := (contDiffOn_infty_iff_fderivWithin hs).mp hG |>.2
  have hRs : ContDiffOn ℝ ∞ R s := contDiffOn_const.mul (hA.clm_apply contDiffOn_const)
  have hψ : ContDiff ℝ 2 (fun x ↦ G (t, κ, x)) := by
    rw [← contDiffOn_univ]
    exact (hG.of_le (by simp)).comp
      ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn)
      (fun _ _ ↦ ⟨mem_univ _, hκ, mem_univ _⟩)
  have hAngle (v : ℝ × ℝ) :
      inwardPlanarDeriv a (0, 0, v) (inwardPlanarDeriv a (0, 0, v) G) (t, κ, w) =
      iteratedFDeriv ℝ 2 (fun x ↦ G (t, κ, x)) w ![v, v] := by
    let e : InwardPlanarPoint := (0, 0, v)
    let ev := ContinuousLinearMap.apply ℝ ℝ e
    let A := fderivWithin ℝ G s
    have hq' : (t, κ, w) ∈ s := ⟨mem_univ _, hκ, mem_univ _⟩
    have hd := fderiv_comp_fderivWithin (t, κ, w) ev.differentiableAt
      (hA.differentiableOn (by simp) _ hq') (hs _ hq')
    change fderivWithin ℝ (ev ∘ A) s (t, κ, w) e = _
    rw [hd, ev.fderiv, ContinuousLinearMap.comp_apply]
    have he := angular_slice_jet hG hq' 2 ![v, v]
    rw [iteratedFDerivWithin_two_apply _ hs hq'] at he
    exact he.symm
  have hround := inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry
    (sphereFrame p) hψ hJ (y : Space)
  change sphericalLaplaceAtRadius J
    (fun x ↦ G (t, κ, frameProjection p (J • x))) y =
      iteratedFDeriv ℝ 2 (fun x ↦ G (t, κ, x)) w ![(1, 0), (1, 0)] +
      iteratedFDeriv ℝ 2 (fun x ↦ G (t, κ, x)) w ![(0, 1), (0, 1)] -
      (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 (fun x ↦ G (t, κ, x)) w ![w, w] +
        2 * fderiv ℝ (fun x ↦ G (t, κ, x)) w w) at hround
  dsimp only [inwardRoundModelResidualWithin, inwardPlanarModelResidual, inwardCoreRoundDefect]
  have hRval : 2 * fderivWithin ℝ (G ∘ M) (univ ×ˢ Ici a ×ˢ univ)
      (t, κ, (y : Space)) (0, 1, 0) = R (M q) := hR hq
  rw [hG', fderivWithin_congr' hR hq, hRval, hround, hAngle (1, 0), hAngle (0, 1)]
  simp only [hchain hRs hq, ht, hr, hw]
  dsimp only [R, inwardPlanarDeriv, s]
  ring

/-- Every within-slab jet of the round-minus-planar residual equals the
corresponding chart correction jet. -/
theorem iteratedFDerivWithin_inwardRoundModelResidualWithin_sub_planar
    {a J L : ℝ} (hJ : J ≠ 0) (p : UnitSphere)
    {G : InwardPlanarPoint → ℝ} (hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a))
    {s : Set InwardPlanarPoint} (hs : s ⊆ inwardPlanarDomain a)
    (y : InwardPlanarPoint → UnitSphere)
    (hy : ∀ q ∈ s, frameProjection p (J • (y q : Space)) = q.2.2)
    {q : InwardPlanarPoint} (hq : q ∈ s) (n : ℕ) :
    iteratedFDerivWithin ℝ n (fun x ↦ inwardRoundModelResidualWithin a J L
      (fun z ↦ G (z.1, z.2.1, frameProjection p (J • z.2.2))) x.1 x.2.1 (y x) -
        inwardPlanarModelResidual a L G x) s q =
      iteratedFDerivWithin ℝ n (inwardCoreRoundDefect J G) s q := by
  apply iteratedFDerivWithin_congr _ hq
  intro x hx
  have hκ : a ≤ x.2.1 := (hs hx).2.1
  change inwardRoundModelResidualWithin a J L
    (fun z ↦ G (z.1, z.2.1, frameProjection p (J • z.2.2))) x.1 x.2.1 (y x) -
      inwardPlanarModelResidual a L G x = _
  rw [inwardRoundModelResidualWithin_frameProjection hJ p (y x) x.1 x.2.1 hG hκ, hy x hx]
  exact add_sub_cancel_left _ _

/-- The angular round correction is smooth within the physical half-slab
even when the potential is only smooth up to its initial slice. -/
theorem contDiffOn_inwardCoreRoundDefect {a J : ℝ} {G : InwardPlanarPoint → ℝ}
    (hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a)) :
    ContDiffOn ℝ ∞ (inwardCoreRoundDefect J G) (inwardPlanarDomain a) := by
  let s := inwardPlanarDomain a
  let A := fderivWithin ℝ G s
  let H := fderivWithin ℝ A s
  have hs := planar_uniqueDiff a
  have hA : ContDiffOn ℝ ∞ A s := (contDiffOn_infty_iff_fderivWithin hs).mp hG |>.2
  have hH : ContDiffOn ℝ ∞ H s := (contDiffOn_infty_iff_fderivWithin hs).mp hA |>.2
  have hV := angularDirection.contDiff.contDiffOn (s := s) (n := ∞)
  exact (contDiffOn_const.mul (((hH.clm_apply hV).clm_apply hV).add
    (contDiffOn_const.mul (hA.clm_apply hV)))).congr
      (fun _ hx ↦ core_round_eq_within hG hx)

private theorem norm_iteratedFDerivWithin_apply_linear_le
    {R B : ℝ} {s : Set InwardPlanarPoint} {z : InwardPlanarPoint}
    (hs : UniqueDiffOn ℝ s) (hz : z ∈ s)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : InwardPlanarPoint → InwardPlanarPoint →L[ℝ] F}
    {L : InwardPlanarPoint →L[ℝ] InwardPlanarPoint} {n : ℕ}
    (hA : ContDiffOn ℝ ∞ A s) (hR : 0 ≤ R)
    (hL : ‖L‖ ≤ R) (hLz : ‖L z‖ ≤ R)
    (hB : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j A s z‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ A x (L x)) s z‖ ≤
      (2 : ℝ) ^ n * B * R := by
  have hjet (j : ℕ) : ‖iteratedFDerivWithin ℝ j L s z‖ ≤ R := by
    have he := iteratedFDerivWithin_subset (n := j) (subset_univ s) hs uniqueDiffOn_univ
      (L.contDiff.contDiffOn) hz
    rw [he, iteratedFDerivWithin_univ]
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hLz
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv]
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero] using hL
      | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hR
  have hB₀ := (norm_nonneg _).trans (hB 0 (Nat.zero_le n))
  refine (norm_iteratedFDerivWithin_clm_apply hA L.contDiff.contDiffOn hs hz
    (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B * R := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hB j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (Nat.cast_nonneg _))
        (hjet _) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB₀)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      rfl

/-- A mixed physical jet of the round correction costs at most two extra
potential derivatives and the square of the packet radius. -/
theorem norm_iteratedFDerivWithin_inwardCoreRoundDefect_le {a J D B : ℝ}
    {V : InwardPlanarPoint → ℝ} {z : InwardPlanarPoint} {n : ℕ}
    (hz : z ∈ inwardPlanarDomain a) (hV : ContDiffOn ℝ ∞ V (inwardPlanarDomain a))
    (hD : 1 ≤ D) (hw : ‖z.2.2‖ ≤ 3 * D)
    (hB : ∀ i ≤ n + 2, ‖iteratedFDerivWithin ℝ i V (inwardPlanarDomain a) z‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (inwardCoreRoundDefect J V) (inwardPlanarDomain a) z‖ ≤
      (2 * (2 : ℝ) ^ n * (9 * 2 ^ n + 6)) * B * D ^ 2 / (4 * J ^ 2) := by
  let s := inwardPlanarDomain a
  let L := angularDirection
  let R := 3 * D
  let A := fderivWithin ℝ V s
  let H := fderivWithin ℝ A s
  let g : InwardPlanarPoint → ℝ := fun x ↦ A x (L x)
  let f : InwardPlanarPoint → InwardPlanarPoint →L[ℝ] ℝ := fun x ↦ H x (L x)
  let h : InwardPlanarPoint → ℝ := fun x ↦ f x (L x)
  have hs := planar_uniqueDiff a
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hnorm (x : InwardPlanarPoint) : ‖L x‖ = ‖x.2.2‖ := by
    change ‖((0 : ℝ), (0 : ℝ), x.2.2)‖ = _
    simp [Prod.norm_def]
  have hL : ‖L‖ ≤ R := by
    refine (ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦ ?_).trans hR
    rw [hnorm, one_mul]
    exact (norm_snd_le x.2).trans (norm_snd_le x)
  have hLz : ‖L z‖ ≤ R := (hnorm z).trans_le hw
  have hA : ContDiffOn ℝ ∞ A s := (contDiffOn_infty_iff_fderivWithin hs).mp hV |>.2
  have hH : ContDiffOn ℝ ∞ H s := (contDiffOn_infty_iff_fderivWithin hs).mp hA |>.2
  have hg : ContDiffOn ℝ ∞ g s := hA.clm_apply L.contDiff.contDiffOn
  have hf : ContDiffOn ℝ ∞ f s := hH.clm_apply L.contDiff.contDiffOn
  have hh : ContDiffOn ℝ ∞ h s := hf.clm_apply L.contDiff.contDiffOn
  have hB₀ := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hg' := norm_iteratedFDerivWithin_apply_linear_le hs hz hA (zero_le_one.trans hR) hL hLz
    (n := n) (B := B) (fun j hj ↦ by
      dsimp only [A]
      rw [norm_iteratedFDerivWithin_fderivWithin hs hz]
      exact hB _ (by omega))
  have hf' (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f s z‖ ≤ (2 : ℝ) ^ n * B * R := by
    refine (norm_iteratedFDerivWithin_apply_linear_le hs hz hH (zero_le_one.trans hR) hL hLz
      (B := B) (fun j hj ↦ ?_)).trans ?_
    · dsimp only [H, A]
      rw [norm_iteratedFDerivWithin_fderivWithin hs hz, norm_iteratedFDerivWithin_fderivWithin hs hz]
      exact hB _ (by omega)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hB₀)
        (zero_le_one.trans hR)
  have hh' := norm_iteratedFDerivWithin_apply_linear_le hs hz hf (zero_le_one.trans hR) hL hLz hf'
  have hgₙ : ContDiffWithinAt ℝ (n : ℕ∞ω) g s z := (hg z hz).of_le (by simp)
  have hhₙ : ContDiffWithinAt ℝ (n : ℕ∞ω) h s z := (hh z hz).of_le (by simp)
  have he : EqOn (inwardCoreRoundDefect J V)
      ((-2 / (4 * J ^ 2) : ℝ) • (h + (2 : ℝ) • g)) s :=
    fun x hx ↦ core_round_eq_within hV hx
  rw [iteratedFDerivWithin_congr he hz]
  have hsum : ContDiffWithinAt ℝ (n : ℕ∞ω) (h + (2 : ℝ) • g) s z :=
    hhₙ.add (hgₙ.const_smul (2 : ℝ))
  have hg₂ : ContDiffWithinAt ℝ (n : ℕ∞ω) ((2 : ℝ) • g) s z := hgₙ.const_smul (2 : ℝ)
  rw [iteratedFDerivWithin_const_smul_apply hsum hs hz,
    iteratedFDerivWithin_add_apply hhₙ hg₂ hs hz,
    iteratedFDerivWithin_const_smul_apply hgₙ hs hz, norm_smul,
    show ‖(-2 / (4 * J ^ 2) : ℝ)‖ = 2 / (4 * J ^ 2) by
      rw [neg_div, norm_neg, Real.norm_of_nonneg (by positivity)]]
  calc
    _ ≤ (2 / (4 * J ^ 2)) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * B * R) * R +
        2 * ((2 : ℝ) ^ n * B * R)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_add_le _ _).trans (add_le_add hh' (by
        simpa only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
          mul_le_mul_of_nonneg_left hg' (by norm_num : (0 : ℝ) ≤ 2)))
    _ = (2 * (2 : ℝ) ^ n * (9 * 2 ^ n) * B * D ^ 2 +
          2 * (2 : ℝ) ^ n * 6 * B * D) / (4 * J ^ 2) := by
      dsimp only [R]
      ring
    _ ≤ _ := by
      have hDsq : D ≤ D ^ 2 := by nlinarith only [hD, sq_nonneg (D - 1)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (2 * (2 : ℝ) ^ n * (9 * 2 ^ n) * B * D ^ 2 +
              2 * (2 : ℝ) ^ n * 6 * B * D ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hDsq (by positivity))
        _ = _ := by ring

open SlowProfile

private theorem planar_polynomial_eq_eval {a ε : ℝ} (P d Λ : ℕ)
    (p : (SlowProfile a)[X]) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    inwardPlanarPolynomial P d Λ ε p q =
      (layerPolynomialEval (inwardPhasePullback a P d Λ ε q) ε p).re := by
  have hφ (f : SlowProfile a) :
      inwardPlanarReal P d Λ ε f q = (inwardPhasePullback a P d Λ ε q f).re := by
    rw [inwardPhasePullback_apply_of_mem P d Λ q ⟨hq.2.1, hq.2.2⟩,
      layerProfileReconstruct_apply, inwardPlanarReal, inwardPlanarTrace]
    dsimp only
    rw [div_eq_inv_mul (q.2.1 - 1) ε]
    have he := funext (f.representative_apply ⟨q.2, hq.2.1, hq.2.2⟩)
    change f.representative q.2 = _ at he
    rw [he]
  simp only [inwardPlanarPolynomial, layerPolynomialEval, coe_eval₂RingHom, eval₂_eq_sum,
    Polynomial.sum, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hφ, mul_comm]

private theorem planar_potential_eq_sum {a ε : ℝ} (K P d Λ : ℕ)
    (F H Gb : ℕ → SlowProfile a) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    inwardPlanarPotential K P d Λ ε F H Gb q =
      (1 / 2 : ℝ) * Real.log q.2.1 +
        ∑ j ∈ range K, ε ^ (j + 2) *
          (inwardPhasePullback a P d Λ ε q (profilePotential F H Gb j)).re := by
  rw [inwardPlanarPotential, planar_polynomial_eq_eval _ _ _ _ hq, map_mul, map_pow]
  have hX : layerPolynomialEval (inwardPhasePullback a P d Λ ε q) ε X = (ε : ℂ) :=
    eval₂_X _ _
  have he : layerPolynomialEval (inwardPhasePullback a P d Λ ε q) ε
      (profilePolynomial K (profilePotential F H Gb)) =
        ∑ j ∈ range K, (ε : ℂ) ^ j *
          inwardPhasePullback a P d Λ ε q (profilePotential F H Gb j) := by
    simp only [profilePolynomial, map_sum, layerPolynomialEval, coe_eval₂RingHom,
      eval₂_monomial, mul_comm]
  rw [hX, he, Finset.mul_sum, Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc, ← pow_add, add_comm 2 j, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The full physical potential is smooth on its half-slab, including the
starting radius. -/
theorem contDiffOn_inwardPlanarPotential {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (K P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a) :
    ContDiffOn ℝ ∞ (inwardPlanarPotential K P d Λ ε F H Gb) (inwardPlanarDomain a) := by
  let s := inwardPlanarDomain a
  have hmaps : MapsTo Prod.snd s (profileDomain a) := fun _ hx ↦ hx.2
  have hlog : ContDiffOn ℝ ∞ (fun x : InwardPlanarPoint ↦ Real.log x.2.1) s :=
    (contDiff_snd.fst.contDiffOn).log (fun _ hx ↦ (ha.trans_le hx.2.1).ne')
  have hsum : ContDiffOn ℝ ∞ (fun x ↦ ∑ j ∈ range K, ε ^ (j + 2) *
      (inwardPhasePullback a P d Λ ε x (profilePotential F H Gb j)).re) s := by
    refine ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ?_
    exact Complex.reCLM.contDiff.comp_contDiffOn
      (((profilePotential F H Gb j).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
        P d Λ hε (planar_uniqueDiff a) hmaps).1)
  exact ((contDiffOn_const (c := (1 / 2 : ℝ))).mul hlog |>.add hsum).congr
    (fun _ hx ↦ planar_potential_eq_sum K P d Λ F H Gb hx)

/-- Restricting to a uniquely differentiable subslab preserves the physical
round jets, including at its radial endpoints. -/
theorem iteratedFDerivWithin_inwardCoreRoundDefect_subset {a J : ℝ}
    {G : InwardPlanarPoint → ℝ} (hG : ContDiffOn ℝ ∞ G (inwardPlanarDomain a))
    {s : Set InwardPlanarPoint} (hs : UniqueDiffOn ℝ s)
    (hsub : s ⊆ inwardPlanarDomain a) {x : InwardPlanarPoint} (hx : x ∈ s) (n : ℕ) :
    iteratedFDerivWithin ℝ n (inwardCoreRoundDefect J G) s x =
      iteratedFDerivWithin ℝ n (inwardCoreRoundDefect J G) (inwardPlanarDomain a) x :=
  iteratedFDerivWithin_subset hsub hs (planar_uniqueDiff a)
    ((contDiffOn_inwardCoreRoundDefect hG).of_le (by simp)) hx

private theorem phase_radial_re {a ε : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (j : ℕ) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    (inwardPhasePullback a P d Λ ε q (radialPotentialCoeff a c ℓ j)).re =
      radialProfilePotentialCoeff c ℓ j q.2.1 := by
  rw [inwardPhasePullback_apply_of_mem P d Λ q ⟨hq.2.1, hq.2.2⟩,
    layerProfileReconstruct_apply, latticeReconstruct, latticeSeries]
  rw [tsum_eq_single 0]
  · simp only [radialPotentialCoeff_apply, latticeDelta, eq_self, ite_true, mul_one,
      lattice_char_zero, Complex.ofReal_re]
  · intro m hm
    simp only [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hm, mul_zero, zero_mul]

private theorem core_round_add_slice_constant (J : ℝ) (G : InwardPlanarPoint → ℝ)
    (b : ℝ → ℝ) (q : InwardPlanarPoint)
    (h : ContDiff ℝ ∞ (fun w ↦ G (q.1, q.2.1, w))) :
    inwardCoreRoundDefect J (fun x ↦ b x.2.1 + G x) q = inwardCoreRoundDefect J G q := by
  dsimp only [inwardCoreRoundDefect]
  rw [fderiv_const_add (b q.2.1),
    fun_iteratedFDeriv_add_apply (contDiffAt_const :
      ContDiffAt ℝ 2 (fun _ : ℝ × ℝ ↦ b q.2.1) q.2.2)
      (h.contDiffAt.of_le (by simp)), iteratedFDeriv_succ_const, Pi.zero_apply, zero_add]

/-- The physical half-slab projects to the slow profile domain. -/
theorem inwardPlanarDomain_mapsTo_profileDomain {a : ℝ} :
    MapsTo Prod.snd (inwardPlanarDomain a) (profileDomain a) :=
  fun _ h ↦ h.2

private theorem norm_iteratedFDerivWithin_phase_re_le {a ε : ℝ} (P d Λ : ℕ)
    (hε : 0 < ε) (f : SlowProfile a) {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a)
    (n : ℕ) {B : ℝ} (hb : ∀ i ≤ n, f.jetSeminorm i (n - i) ⟨q.2, inwardPlanarDomain_mapsTo_profileDomain hq⟩ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ (inwardPhasePullback a P d Λ ε x f).re)
      (inwardPlanarDomain a) q‖ ≤ B * (1 + inwardPhaseSlope P Λ / ε) ^ n := by
  have hs := planar_uniqueDiff a
  have hf := (f.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
    P d Λ hε hs inwardPlanarDomain_mapsTo_profileDomain).1
  have h := Complex.reCLM.norm_iteratedFDerivWithin_comp_left
    ((hf q hq).of_le (by simp : (n : ℕ∞ω) ≤ ∞)) hs hq (show (n : ℕ∞ω) ≤ n from le_rfl)
  refine h.trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (f.norm_iteratedFDerivWithin_inward_reconstruct_le P d Λ hε hs inwardPlanarDomain_mapsTo_profileDomain hq n hb))
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm x

/-- The full evaluated potential has the same round term as the nonradial
finite phase sum. The logarithmic background and all radial Taylor
coefficients are constant on each angular slice. -/
theorem inwardCoreRoundDefect_inwardPlanarPotential_eq {a ε J : ℝ} (hε : 0 < ε)
    (K P d Λ : ℕ) (F H : ℕ → SlowProfile a) (c : ℕ → ℝ) (ℓ : ℝ)
    {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a) :
    inwardCoreRoundDefect J
        (inwardPlanarPotential K P d Λ ε F H (radialPotentialCoeff a c ℓ)) q =
      inwardCoreRoundDefect J (fun x ↦ ∑ j ∈ range K, ε ^ (j + 2) *
        (inwardPhasePullback a P d Λ ε x (H j + F j)).re) q := by
  let G : InwardPlanarPoint → ℝ := fun x ↦ ∑ j ∈ range K, ε ^ (j + 2) *
    (inwardPhasePullback a P d Λ ε x (H j + F j)).re
  let b : ℝ → ℝ := fun κ ↦ (1 / 2 : ℝ) * Real.log κ +
    ∑ j ∈ range K, ε ^ (j + 2) * radialProfilePotentialCoeff c ℓ j κ
  have he (x : InwardPlanarPoint) (hx : x ∈ inwardPlanarDomain a) :
      inwardPlanarPotential K P d Λ ε F H (radialPotentialCoeff a c ℓ) x = b x.2.1 + G x := by
    rw [planar_potential_eq_sum _ _ _ _ _ _ _ hx]
    simp only [profilePotential, add_assoc, map_add, Complex.add_re]
    simp only [phase_radial_re P d Λ c ℓ _ hx, b, G, map_add, Complex.add_re, mul_add, sum_add_distrib, add_assoc]
  have hslice : (fun w ↦ inwardPlanarPotential K P d Λ ε F H
      (radialPotentialCoeff a c ℓ) (q.1, q.2.1, w)) = fun w ↦ b q.2.1 + G (q.1, q.2.1, w) :=
    funext fun _ ↦ he _ ⟨mem_univ _, hq.2.1, mem_univ _⟩
  have hc : ContDiffOn ℝ ∞ G (inwardPlanarDomain a) := by
    refine ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ?_
    exact Complex.reCLM.contDiff.comp_contDiffOn
      (((H j + F j).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
        P d Λ hε (planar_uniqueDiff a) inwardPlanarDomain_mapsTo_profileDomain).1)
  have hG : ContDiff ℝ ∞ (fun w ↦ G (q.1, q.2.1, w)) := by
    rw [← contDiffOn_univ]
    exact hc.comp ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn)
      (fun _ _ ↦ ⟨mem_univ _, hq.2.1, mem_univ _⟩)
  have hh := core_round_add_slice_constant J G b q hG
  dsimp only [inwardCoreRoundDefect] at hh ⊢
  rw [hslice]
  exact hh

/-- A single coefficient budget through order `n + 2` gives a physical
round defect estimate for the full finite potential. -/
theorem norm_iteratedFDerivWithin_inwardCoreRoundDefect_potential_le
    {a ε J D B W : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (K P d Λ n : ℕ) (F H : ℕ → SlowProfile a) (c : ℕ → ℝ) (ℓ : ℝ)
    {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a)
    (hD : 1 ≤ D) (hw : ‖q.2.2‖ ≤ 3 * D)
    (hW : 0 ≤ W) (hεW : ε * W ≤ 3) (hB : 0 ≤ B)
    (hb : ∀ j < K, ∀ i l, i + l ≤ n + 2 →
      (H j + F j).jetSeminorm i l ⟨q.2, inwardPlanarDomain_mapsTo_profileDomain hq⟩ ≤ B * W ^ (j + 1)) :
    ‖iteratedFDerivWithin ℝ n (inwardCoreRoundDefect J
      (inwardPlanarPotential K P d Λ ε F H (radialPotentialCoeff a c ℓ)))
        (inwardPlanarDomain a) q‖ ≤
      (2 * (2 : ℝ) ^ n * (9 * 2 ^ n + 6)) *
        ((∑ j ∈ range K, (3 : ℝ) ^ (j + 1)) * B *
          ((1 + inwardPhaseSlope P Λ) / ε) ^ (n + 2)) * D ^ 2 / (4 * J ^ 2) := by
  let s := inwardPlanarDomain a
  let f (j : ℕ) (x : InwardPlanarPoint) :=
    (inwardPhasePullback a P d Λ ε x (H j + F j)).re
  let G (x : InwardPlanarPoint) := ∑ j ∈ range K, ε ^ (j + 2) * f j x
  have hs := planar_uniqueDiff a
  have hf (j : ℕ) : ContDiffOn ℝ ∞ (f j) s :=
    Complex.reCLM.contDiff.comp_contDiffOn
      (((H j + F j).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
        P d Λ hε hs inwardPlanarDomain_mapsTo_profileDomain).1)
  have hG : ContDiffOn ℝ ∞ G s :=
    ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hf j)
  rw [iteratedFDerivWithin_congr (fun _ hx ↦
    inwardCoreRoundDefect_inwardPlanarPotential_eq hε K P d Λ F H c ℓ hx) hq]
  refine norm_iteratedFDerivWithin_inwardCoreRoundDefect_le hq hG hD hw (fun i hi ↦ ?_)
  have hT := one_le_inward_phase_derivative_scale P Λ hε
  have hT' := inward_phase_derivative_scale_le P Λ hε hε₁
  have hscale : (1 + inwardPhaseSlope P Λ / ε) ^ i ≤
      ((1 + inwardPhaseSlope P Λ) / ε) ^ (n + 2) :=
    (pow_le_pow_right₀ hT hi).trans (pow_le_pow_left₀ (zero_le_one.trans hT) hT' _)
  change ‖iteratedFDerivWithin ℝ i (fun x ↦ ∑ j ∈ range K, ε ^ (j + 2) * f j x) s q‖ ≤ _
  rw [iteratedFDerivWithin_fun_sum_apply hs hq
    (fun j _ ↦ (contDiffOn_const.mul (hf j) q hq).of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro j hj
  change ‖iteratedFDerivWithin ℝ i ((ε ^ (j + 2)) • f j) s q‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((hf j q hq).of_le (by simp)) hs hq,
    norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le _)]
  have hb' := norm_iteratedFDerivWithin_phase_re_le P d Λ hε (H j + F j) hq i
    (fun l hl ↦ hb j (mem_range.mp hj) l (i - l) (by omega))
  have hweight : ε ^ (j + 2) * W ^ (j + 1) ≤ (3 : ℝ) ^ (j + 1) := by
    rw [show j + 2 = j + 1 + 1 by omega, pow_succ, mul_right_comm, ← mul_pow, mul_comm _ ε]
    exact (mul_le_of_le_one_left (pow_nonneg (mul_nonneg hε.le hW) _) hε₁).trans
      (pow_le_pow_left₀ (mul_nonneg hε.le hW) hεW _)
  calc
    _ ≤ ε ^ (j + 2) * ((B * W ^ (j + 1)) * (1 + inwardPhaseSlope P Λ / ε) ^ i) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = (ε ^ (j + 2) * W ^ (j + 1)) * B * (1 + inwardPhaseSlope P Λ / ε) ^ i := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hweight hB) hscale
      (pow_nonneg (zero_le_one.trans hT) _) (mul_nonneg (by positivity) hB)

/-- On the paper parameter scales the round correction of a finite physical potential is bounded by
every power of epsilon. The coefficient budget is uniform across starts and packets. -/
theorem eventually_norm_iteratedFDerivWithin_inwardCoreRoundDefect_potential_le_pow
    {ℓ : ℝ} (hℓ : 0 < ℓ) (K P d Λ n A : ℕ) (c : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {α a D D₁ : ℝ}, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      1 ≤ D → D ≤ D₁ → D₁ ^ 8 ≤ ε ^ (-(1 / 16) : ℝ) →
      ∀ {q : InwardPlanarPoint} (hq : q ∈ inwardPlanarDomain a),
        0 ≤ q.2.1 → q.2.1 ≤ 2 * ε ^ (-(1 / 32) : ℝ) → ‖q.2.2‖ ≤ 3 * D →
      ∀ (F H : ℕ → SlowProfile a),
        (∀ j < K, ∀ i l, i + l ≤ n + 2 →
          (H j + F j).jetSeminorm i l ⟨q.2, inwardPlanarDomain_mapsTo_profileDomain hq⟩ ≤
            B * (D₁ ^ 8 * (1 + q.2.1)) ^ (j + 1)) →
        ‖iteratedFDerivWithin ℝ n
          (inwardCoreRoundDefect (nullSphereRadius (α * (ε ^ 2 * ℓ)))
            (inwardPlanarPotential K P d Λ ε F H (radialPotentialCoeff a c ℓ)))
            (inwardPlanarDomain a) q‖ ≤ C * ε ^ A := by
  let C := (2 * (2 : ℝ) ^ n * (9 * 2 ^ n + 6)) *
    ((∑ j ∈ range K, (3 : ℝ) ^ (j + 1)) * B * (1 + inwardPhaseSlope P Λ) ^ (n + 2))
  have hP : 0 ≤ 1 + inwardPhaseSlope P Λ := by unfold inwardPhaseSlope; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_inv_four_mul_nullSphereRadius_sq_le_pow hℓ (A + (n + 2) + 1),
    (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hJ hε hε₁
  intro α a D D₁ hα hround hD hDD₁ hD₁ q hq hκ hκK hw F H hb
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := (show ε < 1 from hε₁).le
  have hD₁' := hD.trans hDD₁
  have hDε : D ^ 2 ≤ ε⁻¹ := by
    calc
      _ ≤ D₁ ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hD) hDD₁ _
      _ ≤ D₁ ^ 8 := pow_le_pow_right₀ hD₁' (by decide)
      _ ≤ ε ^ (-(1 / 16) : ℝ) := hD₁
      _ ≤ _ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  let W := D₁ ^ 8 * (1 + q.2.1)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have h₁ : 1 ≤ ε ^ (-(1 / 32) : ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hε hε₁
      (by norm_num : -(1 / 32 : ℝ) ≤ 0)
  have hεW : ε * W ≤ 3 := by
    have hW' : W ≤ 3 * ε ^ (-(3 / 32) : ℝ) := by
      calc
        _ ≤ ε ^ (-(1 / 16) : ℝ) * (3 * ε ^ (-(1 / 32) : ℝ)) :=
          mul_le_mul hD₁ (by linarith only [h₁, hκK]) (by positivity) (by positivity)
        _ = _ := by rw [mul_left_comm, ← Real.rpow_add hε]; norm_num
    calc
      _ ≤ ε * (3 * ε ^ (-(3 / 32) : ℝ)) := mul_le_mul_of_nonneg_left hW' hε.le
      _ = 3 * ε ^ (29 / 32 : ℝ) := by
        rw [mul_left_comm, mul_comm ε, ← Real.rpow_add_one hε.ne']
        norm_num
      _ ≤ 3 := by
        simpa only [Real.rpow_zero, mul_one] using mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num : (0 : ℝ) ≤ 29 / 32))
          (by norm_num : (0 : ℝ) ≤ 3)
  refine (norm_iteratedFDerivWithin_inwardCoreRoundDefect_potential_le hε hε₁ K P d Λ n
    F H c ℓ hq hD hw hW hεW hB hb).trans ?_
  calc
    _ = (C * (ε ^ (n + 2))⁻¹) * D ^ 2 *
        (1 / (4 * nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2)) := by
      dsimp only [C]
      rw [div_pow, div_eq_mul_inv (_ ^ (n + 2)), div_eq_mul_inv, one_div]
      ring
    _ ≤ (C * (ε ^ (n + 2))⁻¹) * ε⁻¹ * ε ^ (A + (n + 2) + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hDε (by positivity)) (hJ α hα hround)
        (by positivity) (by positivity)
    _ = C * ε ^ A := by
      field_simp
      simp only [pow_add]
      ring


namespace InwardSequenceStage

/-- Varying-start histories give a common bound for the physical round metric
defect on the packet cores, through the initial radius. The finite
truncations are those of the full planar potential. -/
theorem History.eventually_norm_iteratedFDerivWithin_inwardCoreRoundDefect_le_pow
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (hfast₀ : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) (hℓ : 0 < ℓ) (K n A : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ u (r : ℕ), r ≤ M → ∀ k
      {α : ℝ}, 0 < α → |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      J u = nullSphereRadius (α * (ε ^ 2 * ℓ)) →
      D u ≤ D₁ u → D₁ u ^ 8 ≤ ε ^ (-(1 / 16) : ℝ) →
      ∀ {q : InwardPlanarPoint}, q ∈ inwardPlanarDomain (a u) →
        q.2.1 ≤ 2 * ε ^ (-(1 / 32) : ℝ) → ‖q.2.2‖ ≤ 3 * D u →
        ∀ order ≤ n,
        let labels := incidentLabels hN hΛ
        let F := truncateProfile (r + 3) ((S u r).fast () k)
        let H := truncateProfile (r + 1) (fun j ↦
          ((S u r).slow () j).chart ((P u).centers k) (P u).chart_pos (P u).chart_lt
            (P u).chart_inside)
        ‖iteratedFDerivWithin ℝ order
          (inwardCoreRoundDefect (J u)
            (inwardPlanarPotential K labels.P labels.d Λ ε F H (radialPotentialCoeff (a u) c ℓ)))
            (inwardPlanarDomain (a u)) q‖ ≤ C * ε ^ A := by
  classical
  have hinit : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (∅ : Set (ℝ × ℝ)) b s z *
          ((S u 0).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
    intro n j b s
    obtain ⟨C, hC, h⟩ := hfast₀ n j b
    refine ⟨C, hC, fun u k m hm l hl w hw z ↦ ?_⟩
    simpa only [profileSlowWeight, Metric.infDist_empty, add_zero, one_pow, mul_one] using
      h u k m hm l hl w hw z
  have hjet := History.exists_uniform_weighted_jets_of_varying_starts P hist ha hD hJ hD₁
    B hB (fun _ _ ↦ ∅) hinit hslow₀
  obtain ⟨Bf, hBf, hfast, _⟩ := hjet (n + 2) (n + 2) 0 0
  choose Bs hBs _ hslow using fun i : ℕ ↦ hjet i (n + 2) 0 0
  obtain ⟨L, hL, htransfer⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  let Bh := ∑ i ∈ range (n + 3), L i * Bs i
  have hBh : 0 ≤ Bh := sum_nonneg fun i _ ↦ mul_nonneg (hL i) (hBs i)
  let labels := incidentLabels hN hΛ
  choose C hC hsmall using fun order : Fin (n + 1) ↦
    eventually_norm_iteratedFDerivWithin_inwardCoreRoundDefect_potential_le_pow
      hℓ K labels.P labels.d Λ order.val A c (add_nonneg hBh hBf)
  have hall := Filter.eventually_all.mpr hsmall
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  refine ⟨∑ order : Fin (n + 1), C order, sum_nonneg (fun order _ ↦ hC order),
    (hall.and hpos).mono ?_⟩
  rintro ε ⟨hε, hε₀⟩ u r hr k α hα hround hJ' hDD₁ hD₁ε q hq hκK hw order horder labels' F H
  let m : Fin (n + 1) := ⟨order, Nat.lt_succ_of_le horder⟩
  have hre := congrArg (fun radius ↦ ‖iteratedFDerivWithin ℝ order
    (inwardCoreRoundDefect radius
      (inwardPlanarPotential K labels'.P labels'.d Λ ε F H (radialPotentialCoeff (a u) c ℓ)))
      (inwardPlanarDomain (a u)) q‖) hJ'
  rw [hre]
  have hκ : 0 ≤ q.2.1 := ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1).trans hq.2.1
  refine ((hε m) hα hround (hD u) hDD₁ hD₁ε hq hκ hκK hw F H
    (fun j hj i l hil ↦ ?_)).trans
      (mul_le_mul_of_nonneg_right
        (single_le_sum (fun k _ ↦ hC k) (Finset.mem_univ m))
        (pow_nonneg (le_of_lt (show 0 < ε from hε₀)) _))
  change i + l ≤ order + 2 at hil
  let z : profileDomain (a u) := ⟨q.2, inwardPlanarDomain_mapsTo_profileDomain hq⟩
  let W := D₁ u ^ 8 * (1 + q.2.1)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hscale : D₁ u ^ (8 * j + 2) ≤ W ^ (j + 1) := by
    calc
      _ ≤ D₁ u ^ (8 * (j + 1)) := pow_le_pow_right₀ (hD₁ u) (by omega)
      _ = (D₁ u ^ 8) ^ (j + 1) := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hκ)) _
  have hf : (F j).jetSeminorm i l z ≤ Bf * W ^ (j + 1) := by
    dsimp only [F, truncateProfile]
    split
    · have hh := hfast r hr u k j (by omega) i (by omega) l (by omega) z
      simp only [profileSlowWeight, pow_zero, one_mul, mul_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ (hD₁ u) (by omega : 8 * j ≤ 8 * j + 2)).trans hscale) hBf)
    · rw [jetSeminorm_zero]
      positivity
  have hh : (H j).jetSeminorm i l z ≤ Bh * W ^ (j + 1) := by
    dsimp only [H, truncateProfile]
    split
    · have hslow' := hslow i r hr u j (by omega)
      simp only [pow_zero, div_one] at hslow'
      have hChart := htransfer (hD u) (hJ u) ((P u).centers k)
        ((S u r).slow () j).smooth (fun _ _ _ ↦ rfl)
        (fun _ ↦ Bs i * D₁ u ^ (8 * j + 2))
        (fun _ _ ↦ mul_nonneg (hBs i) (pow_nonneg (zero_le_one.trans (hD₁ u)) _))
        i l hslow' z
      refine hChart.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul
        (single_le_sum (fun k _ ↦ mul_nonneg (hL k) (hBs k))
          (mem_range.mpr (by omega))) hscale (pow_nonneg (zero_le_one.trans (hD₁ u)) _) hBh
    · rw [jetSeminorm_zero]
      positivity
  exact (jetSeminorm_add_le _ _ _ _ _).trans
    ((add_le_add hh hf).trans_eq (add_mul _ _ _).symm)

end InwardSequenceStage

end

end NLW
