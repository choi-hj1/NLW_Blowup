module

public import NLW.Angular.HeatRegularity
public import NLW.Angular.PacketBump

import NLW.Angular.RotationJets

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-! # Mixed derivatives of the radial spherical extension -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

noncomputable section

private abbrev slab (a : ℝ) : Set (ℝ × Space) := Ici a ×ˢ univ

private theorem uniqueDiffOn_slab (a : ℝ) : UniqueDiffOn ℝ (slab a) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

private def timePart (a : ℝ) (F : ℝ × Space → ℝ) (p : ℝ × Space) : ℝ :=
  fderivWithin ℝ F (slab a) p (1, 0)

private def spacePart (a : ℝ) (A : Space →L[ℝ] Space) (F : ℝ × Space → ℝ)
    (p : ℝ × Space) : ℝ :=
  fderivWithin ℝ F (slab a) p (0, A p.2)

private theorem contDiffOn_timePart {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) : ContDiffOn ℝ ∞ (timePart a F) (slab a) :=
  ((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_slab a)).mp hF).2.clm_apply contDiffOn_const

private theorem contDiffOn_spacePart {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) (A : Space →L[ℝ] Space) :
    ContDiffOn ℝ ∞ (spacePart a A F) (slab a) :=
  ((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_slab a)).mp hF).2.clm_apply
    ((ContinuousLinearMap.prod (0 : (ℝ × Space) →L[ℝ] ℝ)
      (A.comp (ContinuousLinearMap.snd ℝ ℝ Space))).contDiff.contDiffOn)

private theorem timePart_eq {a : ℝ} {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ ∞ F (slab a))
    {t : ℝ} (ht : a ≤ t) (x : Space) :
    timePart a F (t, x) = derivWithin (fun s ↦ F (s, x)) (Ici a) t := by
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, 0) (Ici a) t :=
    ((hasDerivAt_id' t).hasDerivWithinAt).prodMk (hasDerivWithinAt_const t (Ici a) x)
  have hF' := (hF.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hmap : MapsTo (fun s : ℝ ↦ (s, x)) (Ici a) (slab a) := fun _ hs ↦ ⟨hs, mem_univ x⟩
  exact (hF'.comp_hasDerivWithinAt t hline hmap
    |>.derivWithin (uniqueDiffOn_Ici a t ht)).symm

private theorem spacePart_eq {a : ℝ} {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ ∞ F (slab a))
    {t : ℝ} (ht : a ≤ t) (x : Space) (A : Space →L[ℝ] Space) :
    spacePart a A F (t, x) = fderiv ℝ (fun y ↦ F (t, y)) x (A x) := by
  have hline := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hF' := (hF.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hd := (hF'.comp x hline.hasFDerivWithinAt
    (fun y _ ↦ show (t, y) ∈ slab a from ⟨ht, mem_univ y⟩)
    |>.fderivWithin (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := x)))
  have he := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (A x)) hd
  rw [fderivWithin_univ] at he
  exact he.symm

private theorem timePart_spacePart {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) (A : Space →L[ℝ] Space) :
    EqOn (timePart a (spacePart a A F)) (spacePart a A (timePart a F)) (slab a) := by
  intro p hp
  let T : ℝ × Space := (1, 0)
  let S := (0 : (ℝ × Space) →L[ℝ] ℝ).prod (A.comp (ContinuousLinearMap.snd ℝ ℝ Space))
  let D := fderivWithin ℝ F (slab a)
  have hu := uniqueDiffOn_slab a p hp
  have hD : DifferentiableWithinAt ℝ D (slab a) p :=
    ((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_slab a)).mp hF).2.differentiableOn
      (by simp) p hp
  have hclosure : p ∈ closure (interior (slab a)) := by
    simpa only [slab, interior_prod_eq, interior_Ici, interior_univ, closure_prod_eq,
      closure_Ioi, closure_univ] using hp
  have hsym := (hF p hp).isSymmSndFDerivWithinAt (by simp) (uniqueDiffOn_slab a) hclosure hp
  change fderivWithin ℝ (fun q ↦ D q (S q)) (slab a) p T =
    fderivWithin ℝ (fun q ↦ D q T) (slab a) p (S p)
  rw [fderivWithin_clm_apply hu hD S.differentiableAt.differentiableWithinAt,
    fderivWithin_clm_apply hu hD (differentiableWithinAt_const T),
    S.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu,
    (hasFDerivWithinAt_const T p (slab a)).fderivWithin hu]
  have hzero : S T = 0 := by
    change (0, A 0) = (0, 0)
    rw [map_zero]
  change D p (S T) + fderivWithin ℝ D (slab a) p T (S p) =
    D p 0 + fderivWithin ℝ D (slab a) p (S p) T
  rw [hzero, hsym T (S p)]

private def timeJet (a : ℝ) (F : ℝ × Space → ℝ) (m : ℕ) : ℝ × Space → ℝ :=
  (timePart a)^[m] F

private theorem contDiffOn_timeJet {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) (m : ℕ) : ContDiffOn ℝ ∞ (timeJet a F m) (slab a) := by
  induction m with
  | zero => exact hF
  | succ m ih =>
    rw [timeJet, Function.iterate_succ', Function.comp_apply]
    exact contDiffOn_timePart ih

private theorem timeJet_eq {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) (m : ℕ) {t : ℝ} (ht : a ≤ t) (x : Space) :
    timeJet a F m (t, x) = iteratedDerivWithin m (fun s ↦ F (s, x)) (Ici a) t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [timeJet, Function.iterate_succ', Function.comp_apply]
    change timePart a (timeJet a F m) (t, x) = _
    rw [timePart_eq (contDiffOn_timeJet hF m) ht, iteratedDerivWithin_succ]
    exact derivWithin_congr (fun s hs ↦ ih hs) (ih ht)

private theorem timeJet_spacePart {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) (A : Space →L[ℝ] Space) (m : ℕ) :
    EqOn (timeJet a (spacePart a A F) m) (spacePart a A (timeJet a F m)) (slab a) := by
  induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    intro p hp
    simp only [timeJet, Function.iterate_succ', Function.comp_apply]
    calc
      _ = timePart a (spacePart a A (timeJet a F m)) p := by
        change fderivWithin ℝ (timeJet a (spacePart a A F) m) (slab a) p (1, 0) = _
        unfold timePart
        rw [fderivWithin_congr ih (ih hp)]
      _ = _ := timePart_spacePart (contDiffOn_timeJet hF m) A hp

private def rotationMap (J : ℝ) (ij : Fin 3 × Fin 3) : Space →L[ℝ] Space :=
  J⁻¹ • ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) ij.1).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ ij.2) -
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) ij.2).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ ij.1))

private def slabWord (J a : ℝ) (F : ℝ × Space → ℝ) :
    List (Fin 3 × Fin 3) → ℝ × Space → ℝ
  | [] => F
  | ij :: w => spacePart a (rotationMap J ij) (slabWord J a F w)

private theorem contDiffOn_slabWord {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) (J : ℝ) (w : List (Fin 3 × Fin 3)) :
    ContDiffOn ℝ ∞ (slabWord J a F w) (slab a) := by
  induction w with
  | nil => exact hF
  | cons ij w ih => exact contDiffOn_spacePart ih _

private theorem slabWord_eq {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) (J : ℝ) (w : List (Fin 3 × Fin 3))
    {t : ℝ} (ht : a ≤ t) :
    (fun x ↦ slabWord J a F w (t, x)) = scaledAngularWord J w (fun x ↦ F (t, x)) := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    funext x
    rw [slabWord, spacePart_eq (contDiffOn_slabWord hF J w) ht, ih]
    let v := x ij.1 • EuclideanSpace.basisFun (Fin 3) ℝ ij.2 -
      x ij.2 • EuclideanSpace.basisFun (Fin 3) ℝ ij.1
    change fderiv ℝ _ x (J⁻¹ • v) = J⁻¹ * fderiv ℝ _ x v
    rw [map_smul, smul_eq_mul]

private theorem timeJet_slabWord {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab a)) (J : ℝ) (m : ℕ) (w : List (Fin 3 × Fin 3)) :
    EqOn (timeJet a (slabWord J a F w) m) (slabWord J a (timeJet a F m) w) (slab a) := by
  induction w with
  | nil => exact fun _ _ ↦ rfl
  | cons ij w ih =>
    intro p hp
    simp only [slabWord]
    rw [timeJet_spacePart (contDiffOn_slabWord hF J w) (rotationMap J ij) m hp]
    unfold spacePart
    rw [fderivWithin_congr ih (ih hp)]

/-- Intrinsic rotation words commute with within-time differentiation on the
closed slab, including its initial time, whenever the datum has a jointly
smooth ambient representative. -/
theorem scaledSphereWord_iteratedDerivWithin_comm {a J : ℝ}
    {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (he : ∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x)
    (m : ℕ) (w : List (Fin 3 × Fin 3)) {t : ℝ} (ht : a ≤ t) (x : UnitSphere) :
    scaledSphereWord J w (fun y ↦ iteratedDerivWithin m (fun s ↦ u s y) (Ici a) t) x =
      iteratedDerivWithin m (fun s ↦ scaledSphereWord J w (u s) x) (Ici a) t := by
  have hGm := contDiffOn_timeJet hG m
  have hslice : ContDiff ℝ ∞ (fun y : Space ↦ timeJet a G m (t, y)) :=
    hGm.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨ht, mem_univ y⟩)
  have hdata : (fun y : UnitSphere ↦ iteratedDerivWithin m (fun s ↦ u s y) (Ici a) t) =
      fun y : UnitSphere ↦ timeJet a G m (t, y) := by
    funext y
    rw [timeJet_eq hG m ht]
    exact iteratedDerivWithin_congr (fun s hs ↦ (he s hs y).symm) ht
  have hword : EqOn (fun s ↦ slabWord J a G w (s, (x : Space)))
      (fun s ↦ scaledSphereWord J w (u s) x) (Ici a) := by
    intro s hs
    have hslice' : ContDiff ℝ ∞ (fun y : Space ↦ G (s, y)) :=
      hG.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hs, mem_univ y⟩)
    have hu : u s = fun y : UnitSphere ↦ G (s, y) := funext fun y ↦ (he s hs y).symm
    change slabWord J a G w (s, (x : Space)) = scaledSphereWord J w (u s) x
    rw [hu, scaledSphereWord_restrict J w hslice', ← slabWord_eq hG J w hs]
  rw [hdata, scaledSphereWord_restrict J w hslice]
  change scaledAngularWord J w (fun y ↦ timeJet a G m (t, y)) x = _
  rw [← slabWord_eq hGm J w ht]
  change slabWord J a (timeJet a G m) w (t, (x : Space)) = _
  rw [← timeJet_slabWord hG J m w (show (t, (x : Space)) ∈ slab a
    from ⟨ht, mem_univ _⟩), timeJet_eq (contDiffOn_slabWord hG J w) m ht]
  exact iteratedDerivWithin_congr hword ht

/-- The normalized spherical datum multiplied by the radial cutoff that
vanishes on the half-unit ball and equals one outside radius three quarters. -/
@[expose] def sphereJointNormalExtension (u : ℝ → UnitSphere → ℝ) (p : ℝ × Space) : ℝ :=
  (1 - radialCutoff (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 < 3 / 4 by norm_num) p.2) * u p.1 (sphereNormalize p.2)

private theorem sphereJointNormalExtension_eq {u : ℝ → UnitSphere → ℝ} {p : ℝ × Space}
    (hp : 3 / 4 ≤ ‖p.2‖) :
    sphereJointNormalExtension u p = u p.1 (sphereNormalize p.2) := by
  unfold sphereJointNormalExtension
  rw [radialCutoff_eq_zero _ _ hp, sub_zero, one_mul]

/-- The canonical radial cutoff extension restricts to the given datum at
every unit vector. -/
theorem sphereJointNormalExtension_coe (u : ℝ → UnitSphere → ℝ) (t : ℝ) (x : UnitSphere) :
    sphereJointNormalExtension u (t, x) = u t x := by
  rw [sphereJointNormalExtension_eq (p := (t, (x : Space))) (by
    change 3 / 4 ≤ ‖(x : Space)‖
    rw [mem_sphere_zero_iff_norm.mp x.property]
    norm_num)]
  exact congrArg (u t) (sphereNormalize_coe x)

/-- A jointly smooth ambient representative makes the canonical extension
smooth on the entire closed time slab. -/
theorem contDiffOn_sphereJointNormalExtension {a : ℝ}
    {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (he : ∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x) :
    ContDiffOn ℝ ∞ (sphereJointNormalExtension u) (Ici a ×ˢ (univ : Set Space)) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : (1 : ℝ) / 2 < 3 / 4 := by norm_num
  have hcut : ContDiff ℝ ∞ (fun q : ℝ × Space ↦ 1 - radialCutoff hr hR q.2) :=
    (contDiff_const.sub (contDiff_radialCutoff hr hR)).comp contDiff_snd
  intro p hp
  by_cases hx : p.2 = 0
  · have hloc : {q : ℝ × Space | ‖q.2‖ < 1 / 2} ∈ 𝓝 p :=
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
        (show ‖p.2‖ < 1 / 2 by simpa only [hx, norm_zero] using hr)
    apply (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds hloc] with q hq
      have hq' : ‖q.2‖ ≤ 1 / 2 := (show ‖q.2‖ < 1 / 2 from hq).le
      simp only [sphereJointNormalExtension, radialCutoff_eq_one hr hR hq', sub_self, zero_mul]
    · have hp' : ‖p.2‖ ≤ 1 / 2 := by simpa only [hx, norm_zero] using hr.le
      simp only [sphereJointNormalExtension, radialCutoff_eq_one hr hR hp', sub_self, zero_mul]
  · let N : ℝ × Space → ℝ × Space := fun q ↦ (q.1, (sphereNormalize q.2 : Space))
    have hN : ContDiffAt ℝ ∞ N p :=
      contDiff_fst.contDiffAt.prodMk ((contDiffAt_sphereNormalize hx).comp p contDiff_snd.contDiffAt)
    have hmap : MapsTo N (slab a) (slab a) := fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have hcomp := (hG (N p) (hmap hp)).comp p hN.contDiffWithinAt hmap
    refine (hcut.contDiffAt.contDiffWithinAt.mul hcomp).congr (fun q hq ↦ ?_) ?_
    · change (1 - radialCutoff hr hR q.2) * u q.1 (sphereNormalize q.2) =
        (1 - radialCutoff hr hR q.2) * G (q.1, sphereNormalize q.2)
      rw [he q.1 hq.1]
    · change (1 - radialCutoff hr hR p.2) * u p.1 (sphereNormalize p.2) =
        (1 - radialCutoff hr hR p.2) * G (p.1, sphereNormalize p.2)
      rw [he p.1 hp.1]

private theorem normalExtension_timeJet_eventuallyEq
    (u : ℝ → UnitSphere → ℝ) (a : ℝ) (m : ℕ) (t : ℝ) (x : UnitSphere) :
    (fun y : Space ↦ iteratedDerivWithin m
      (fun s ↦ sphereJointNormalExtension u (s, y)) (Ici a) t) =ᶠ[𝓝 (x : Space)]
    (fun y : Space ↦ iteratedDerivWithin m (fun s ↦ u s (sphereNormalize y)) (Ici a) t) := by
  have hx : 3 / 4 < ‖(x : Space)‖ := by
    rw [mem_sphere_zero_iff_norm.mp x.property]
    norm_num
  filter_upwards [(isOpen_lt (f := fun _ : Space ↦ (3 : ℝ) / 4) continuous_const
    continuous_norm).mem_nhds hx] with y hy
  have he : (fun s ↦ sphereJointNormalExtension u (s, y)) =
      fun s ↦ u s (sphereNormalize y) := by
    funext s
    exact sphereJointNormalExtension_eq (p := (s, y)) (show 3 / 4 < ‖y‖ from hy).le
  rw [he]

/-- A spatial jet of the canonical extension after (m) time derivatives
costs at most (J^n) times the time derivatives of rotation words through
length (n), evaluated at the same time and unit vector. -/
theorem exists_norm_iteratedFDeriv_iteratedDerivWithin_sphereJointNormalExtension_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a J : ℝ}, 1 ≤ J →
      ∀ {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ},
        ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) →
        (∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x) →
      ∀ (m : ℕ) {t : ℝ}, a ≤ t → ∀ (x : UnitSphere) {B : ℝ}, 0 ≤ B →
      (∀ w : List (Fin 3 × Fin 3), w.length ≤ n →
        |iteratedDerivWithin m (fun s ↦ scaledSphereWord J w (u s) x) (Ici a) t| ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m
        (fun s ↦ sphereJointNormalExtension u (s, y)) (Ici a) t) (x : Space)‖ ≤ C * B * J ^ n := by
  obtain ⟨C, hC, hspatial⟩ := exists_norm_iteratedFDeriv_normalizedSphereWord_le n
  refine ⟨C, hC, ?_⟩
  intro a J hJ u G hG he m t ht x B hB hwords
  let Gm : Space → ℝ := fun y ↦ timeJet a G m (t, y)
  let um : UnitSphere → ℝ := fun y ↦ iteratedDerivWithin m (fun s ↦ u s y) (Ici a) t
  have hGm : ContDiff ℝ ∞ Gm :=
    (contDiffOn_timeJet hG m).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y ↦ ⟨ht, mem_univ y⟩)
  have hem (y : UnitSphere) : Gm y = um y := by
    change timeJet a G m (t, y) = _
    rw [timeJet_eq hG m ht]
    exact iteratedDerivWithin_congr (fun s hs ↦ he s hs y) ht
  have hb := hspatial hJ hGm hem x [] hB (fun w hw ↦ by
    rw [show scaledSphereWord J w um x = _ from
      scaledSphereWord_iteratedDerivWithin_comm hG he m w ht x]
    exact hwords w (by simpa only [List.length_nil, Nat.zero_add] using hw))
  have hl := ((normalExtension_timeJet_eventuallyEq u a m t x).iteratedFDeriv ℝ n).eq_of_nhds
  rw [hl]
  exact hb

/-- Uniform rapid decay of the time derivatives of every scaled rotation
word transfers to all mixed spatial derivatives after time differentiation
of the canonical radial extension, uniformly on the sphere. -/
theorem sphereJointNormalExtension_rapid_mixed {a J : ℝ} (hJ : 1 ≤ J)
    {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (he : ∀ t ≥ a, ∀ x : UnitSphere, G (t, x) = u t x)
    (hdecay : ∀ (m N : ℕ) (w : List (Fin 3 × Fin 3)), ∃ A ≥ (0 : ℝ), ∀ t ≥ a,
      ∀ x : UnitSphere,
        |iteratedDerivWithin m (fun s ↦ scaledSphereWord J w (u s) x) (Ici a) t| ≤
          A * ((1 + t) ^ N)⁻¹) :
    ∀ (m n N : ℕ), ∃ A ≥ (0 : ℝ), ∀ t ≥ a, ∀ x : UnitSphere,
      ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m
        (fun s ↦ sphereJointNormalExtension u (s, y)) (Ici a) t) (x : Space)‖ ≤
        A * ((1 + t) ^ N)⁻¹ := by
  classical
  intro m n N
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_iteratedDerivWithin_sphereJointNormalExtension_le n
  choose A hA hword using hdecay m N
  let word (i : Σ k : Fin (n + 1), Fin k.val → Fin 3 × Fin 3) := List.ofFn i.2
  let B := ∑ i, A (word i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hA (word i)
  have hJn : 0 ≤ J ^ n := pow_nonneg (zero_le_one.trans hJ) _
  refine ⟨C * B * J ^ n, mul_nonneg (mul_nonneg hC hB) hJn, fun t ht x ↦ ?_⟩
  by_cases hweight : 0 ≤ ((1 + t) ^ N)⁻¹
  · refine (hbound hJ hG he m ht x (mul_nonneg hB hweight) (fun w hw ↦ ?_)).trans_eq ?_
    · apply (hword w t ht x).trans
      let i : Σ k : Fin (n + 1), Fin k.val → Fin 3 × Fin 3 :=
        ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩
      have hi : word i = w := List.ofFn_get w
      rw [← hi]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hA (word j))
        (Finset.mem_univ i)) hweight
    · ring
  · have hvanish (w : List (Fin 3 × Fin 3)) :
        |iteratedDerivWithin m (fun s ↦ scaledSphereWord J w (u s) x) (Ici a) t| = 0 :=
      le_antisymm ((hword w t ht x).trans (mul_nonpos_of_nonneg_of_nonpos (hA w)
        (le_of_not_ge hweight))) (abs_nonneg _)
    have hAz (w : List (Fin 3 × Fin 3)) : A w = 0 := by
      apply le_antisymm _ (hA w)
      by_contra! hpos
      exact (not_lt_of_ge ((abs_nonneg _).trans (hword w t ht x)))
        (mul_neg_of_pos_of_neg hpos (lt_of_not_ge hweight))
    have hBz : B = 0 := Finset.sum_eq_zero fun i _ ↦ hAz (word i)
    simpa only [hBz, mul_zero, zero_mul] using
      hbound hJ hG he m ht x (B := 0) le_rfl (fun w _ ↦ (hvanish w).le)

end

end NLW
