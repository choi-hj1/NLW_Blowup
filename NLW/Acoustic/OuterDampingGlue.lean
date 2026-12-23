module

public import NLW.Acoustic.OuterDampingCaps
public import NLW.Acoustic.FiniteNonlinearGluing
import NLW.Acoustic.OuterDampingAgreement
import NLW.Acoustic.OuterDampingReadback
import NLW.Acoustic.OuterDampingStart
import NLW.Acoustic.OuterDampingGradient
import all NLW.Acoustic.OuterDampingBackground
import all NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The glued damped evolution

Section 6.3, the agreement of the solutions on different caps, and the limit `δ → 0` in Corollary
6.4. The evolutions on the net of caps agree on the balls of radius `1/16`. The glued section has
continuous words, and its last components, divided by `finiteGraphWeight ε i`, are the derivatives
of its first component when two tangential orders are available.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingGlue : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ} {u : OuterDampingUndamped k ε α ℓ J a D Ω}
  {f : P → ℝ} {base : ℝ → P → ℝ} {cap η₀ : ℝ} {m r : ℕ}

/-- The point equation of an evolution in terms of the point coefficients. -/
theorem FiniteAcousticLocalEvolution.point_equation {mode : FiniteGraphNormalization} {ε : ℝ}
    {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ} {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ}
    {k : ℕ} {g : C(X, Vec)} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V) {t : ℝ}
    (ht : t ∈ Icc a b) (x : X) :
    (B t x, G [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
    (∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)).1 *ᵥ z)) ∧
    let C := finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)
    Matrix.of C.1 *ᵥ V t x +
      (∑ j, Matrix.of (C.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun i ↦ G [i] t x) j) =
      Matrix.of C.2.2.1 *ᵥ G [] t x + C.2.2.2 := by
  have hdom : ∀ y, ((B t).prodMk (G [] t)) y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    fun y ↦ ((h.2.2.2.2 t ht).2 y).1
  have he := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
    ((B t).prodMk (G [] t)) hdom x
  have hE := ((h.2.2.2.2 t ht).2 x).2
  refine ⟨hdom x, ?_⟩
  change (∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
    (finiteAcousticPointCoefficients mode ε α ℓ δ γ (((B t).prodMk (G [] t)) x)).1 *ᵥ z)) ∧
    (let C := finiteAcousticPointCoefficients mode ε α ℓ δ γ (((B t).prodMk (G [] t)) x)
    Matrix.of C.1 *ᵥ V t x +
      (∑ j, Matrix.of (C.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun i ↦ G [i] t x) j) =
      Matrix.of C.2.2.1 *ᵥ G [] t x + C.2.2.2)
  rw [← he]
  exact hE

namespace DampingCaps

variable (C : DampingCaps u f base cap η₀ m r)

/-- A point near the pole of a cap lies in the cap where the clamp is the
identity, and the background there is the physical one. -/
theorem background_read (i : Fin C.count) (t : ℝ) (θ : ℝ × ℝ) {y : UnitSphere}
    (hy : dist y (C.pole i) < 1 / 8) :
    (y : Space) ∈ acousticSphericalCap (C.pole i) (1 / 4) ∧ C.clamp i y = y ∧
      C.background i t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (C.pole i) y
          (acousticPhysicalTensorBackground .outgoing ε J Ω u.height f (t, θ, y)) := by
  have hc := mem_cap_quarter_of_dist hy
  have he := C.clamp_eq i y hc
  exact ⟨hc, he, (C.background_eq i t θ y).trans (dampingBackground_of_retract_eq t θ he)⟩

/-- Section 6.3: the evolutions on two caps agree on the common part of the balls of radius `1/16`.
-/
theorem agree (hr : 1 ≤ r) (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : δ ∈ Icc 0 cap)
    (i j : Fin C.count) {t : ℝ} (ht : t ∈ Icc a D) (x : X) (hi : dist x.2 (C.pole i) < 1 / 16)
    (hj : dist x.2 (C.pole j) < 1 / 16) : C.words i δ [] t x = C.words j δ [] t x := by
  have hε := u.eps_pos.ne'
  have hJ : 0 < J := by linarith only [u.radius_large]
  have hc : 0 < u.mass / 2 := half_pos u.mass_pos
  have hG₁ := C.evolution i δ hδ
  have hG₂ := C.evolution j δ hδ
  let Bf : P → FiniteAcousticBackground :=
    dampingBackground ε J Ω u.height (C.pole i) (C.clamp i) f
  have hBf : ContDiff ℝ ∞ Bf := contDiff_dampingBackground_infty hε u.height_smooth
    (fun x ↦ (u.height_rate x).ne) (C.clamp_smooth i) (C.clamp_mem i) hf
  have hnear {z : X} (hz : acousticChordSq x.2 z < 1 / 256) {l : Fin C.count}
      (hl : dist x.2 (C.pole l) < 1 / 16) : dist z.2 (C.pole l) < 1 / 8 := by
    have h₁ : dist z.2 x.2 < 1 / 16 := by
      have h : ‖(z.2 : Space) - (x.2 : Space)‖ ^ 2 < 1 / 256 := hz
      rw [Subtype.dist_eq, dist_eq_norm]
      nlinarith only [h, norm_nonneg ((z.2 : Space) - (x.2 : Space))]
    have h₂ := dist_triangle z.2 x.2 (C.pole l)
    linarith only [h₁, h₂, hl]
  have hsol : ∀ s ∈ Icc a D, ∀ z : X, acousticChordSq x.2 z < 1 / 256 →
      (C.background i s z, C.words j δ [] s z) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 ∧
        let K := finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0
          (C.background i s z, C.words j δ [] s z)
        Matrix.of K.1 *ᵥ C.velocity j δ s z + (∑ l, Matrix.of (K.2.1 l) *ᵥ
          finiteAcousticClockDirections Ω (fun q ↦ C.words j δ [q] s z) l) =
          Matrix.of K.2.2.1 *ᵥ C.words j δ [] s z + K.2.2.2 := by
    intro s hs z hz
    obtain ⟨hdom, -, heq⟩ := hG₂.point_equation hs z
    obtain ⟨θ, y, rfl⟩ := exists_section_lift z
    obtain ⟨hc₁, -, hb₁⟩ := C.background_read i s θ (hnear hz hi)
    obtain ⟨hc₂, -, hb₂⟩ := C.background_read j s θ (hnear hz hj)
    obtain ⟨hiff, hco⟩ := finiteAcousticPointCoefficients_cap_eq (mode := .outgoing) (α := α)
      (ℓ := ℓ) (δ := δ) (γ := 0) (ε := ε) hc₁ hc₂
      (acousticPhysicalTensorBackground .outgoing ε J Ω u.height f (s, θ, y))
      (fun v w ↦ acousticPhysicalProfileHessian_symmetric ε J Ω hf (u.height (s, θ, y), θ, y) v w)
      (C.words j δ [] s (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))
    rw [hb₂] at hdom heq
    rw [hb₁]
    refine ⟨hiff.mpr hdom, ?_⟩
    dsimp only
    rw [hco hdom]
    exact heq
  have hinit (z : X) (hz : acousticChordSq x.2 z < 1 / 256) :
      C.initial i δ z = C.words j δ [] a z := by
    rw [hG₂.1]
    obtain ⟨θ, y, rfl⟩ := exists_section_lift z
    rw [C.initial_eq i δ hδ, C.initial_eq j δ hδ, (C.background_read i a θ (hnear hz hi)).2.1,
      (C.background_read j a θ (hnear hz hj)).2.1]
  have hz : acousticChordSq x.2 x = 0 := by
    change ‖(x.2 : Space) - (x.2 : Space)‖ ^ 2 = 0
    rw [sub_self, norm_zero, zero_pow two_ne_zero]
  have hreach : acousticChordSq x.2 x + 72 * (2 * u.flux) / (J * (u.mass / 2)) * (t - a) <
      1 / 512 := by
    rw [hz, zero_add]
    have hr := u.reach
    have hta : t - a ≤ D - a := by linarith only [ht.2]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hJ hc)]
    have h₁ : u.flux * (t - a) ≤ u.flux * (D - a) := mul_le_mul_of_nonneg_left hta u.flux_pos.le
    have h₂ : 0 < u.mass * J := mul_pos u.mass_pos hJ
    nlinarith only [hr, h₁, h₂]
  exact hG₁.eq_on_shrinking_cap_of_section u.start_lt.le hc hJ (S₀ := 2 * u.flux) (R := 1 / 512)
    (R₀ := 1 / 256) (by linarith only [u.flux_pos]) (by norm_num) x.2 hr Bf hBf
    (C.background_eq i) hG₂.2.1 (fun q ↦ hG₂.2.2.1 [q] hr) (fun s hs ↦ (hG₂.2.2.2.2 s hs).1)
    (fun s hs q ↦ by
      have h := hG₂.2.2.2.1 s hs [] (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) q 0
      simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using h)
    hsol (fun s hs z _ q l l' ↦ C.flux_bound i δ hδ s hs z q l l') hinit t ht x hreach

/-- The evolution on one cap as a patch with the ball of radius `1/16`. -/
private def toPatch (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : δ ∈ Icc 0 cap) (i : Fin C.count) :
    FiniteAcousticPatchEvolution .outgoing u.eps_pos.ne' α ℓ δ 0 J Ω a r where
  stop := D
  time_pos := u.start_lt
  margin := u.mass / 2
  margin_pos := half_pos u.mass_pos
  background := C.background i
  ambient := dampingBackground ε J Ω u.height (C.pole i) (C.clamp i) f
  ambient_smooth := contDiff_dampingBackground_infty u.eps_pos.ne' u.height_smooth
    (fun x ↦ (u.height_rate x).ne) (C.clamp_smooth i) (C.clamp_mem i) hf
  background_eq := C.background_eq i
  initial := C.initial i δ
  words := C.words i δ
  velocity := C.velocity i δ
  equation := C.evolution i δ hδ
  core := ∅
  core_compact := isCompact_empty
  region := ball (C.pole i) (1 / 16)
  region_open := isOpen_ball
  core_subset_region := empty_subset _

/-- The sections glued from the evolutions on the caps at the damping `δ`. -/
structure Glued (δ : ℝ) (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)) : Prop where
  velocity_continuous : Continuous V
  words_continuous : ∀ w, Continuous (G w)
  words_eq : ∀ w, w.length ≤ r → ∀ i, ∀ t ∈ Icc a D, ∀ x : X, dist x.2 (C.pole i) < 1 / 16 →
    G w t x = C.words i δ w t x
  velocity_eq : ∀ i, ∀ t ∈ Icc a D, ∀ x : X, dist x.2 (C.pole i) < 1 / 16 →
    V t x = C.velocity i δ t x
  time : ∀ t ∈ Icc a D, HasDerivWithinAt (G []) (V t) (Icc a D) t
  space : ∀ t ∈ Icc a D, ∀ w : List L, w.length < r → ∀ (j : L) (s : ℝ),
    HasDerivAt (fun q ↦ (G w t).comp (finiteAcousticTangentialFlow J j q))
      ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j s)) s

/-- Section 6.3: the evolutions on the caps glue to one evolution on the whole section. -/
theorem exists_glued (hr : 1 ≤ r) (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : δ ∈ Icc 0 cap) :
    ∃ (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)), C.Glued δ G V := by
  obtain ⟨G, V, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_finiteAcousticGluedWords u.eps_pos.ne' u.start_lt
    (C.toPatch hf hδ) (fun i ↦ ball (C.pole i) (1 / 16)) (fun _ ↦ isOpen_ball) C.cover
    (fun _ ↦ le_rfl) (fun i j t ht x hi hj ↦ C.agree hr hf hδ i j ht x hi hj)
  exact ⟨G, V, h₁, h₂, fun w hw i t ht x hx ↦ h₃ w hw i t ht x hx, h₄, h₅, h₆⟩

variable {C}

/-- The point equation of the glued section in the frame of a cap. -/
theorem Glued.equation {δ : ℝ} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : C.Glued δ G V) (hr : 1 ≤ r) (hδ : δ ∈ Icc 0 cap) {t : ℝ} (ht : t ∈ Icc a D) (θ : ℝ × ℝ)
    (y : UnitSphere) : ∃ pole : UnitSphere, (y : Space) ∈ acousticSphericalCap pole (1 / 4) ∧
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let p : FiniteAcousticPoint := (acousticCapBackground pole y
        (acousticPhysicalTensorBackground .outgoing ε J Ω u.height f (t, θ, y)), G [] t x)
      let K := finiteAcousticPhysicalPointCoefficients .outgoing ε α ℓ δ 0 p y
      p ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 ∧
      (∀ z : Vec, u.mass / 2 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of K.1 *ᵥ z)) ∧
      Matrix.of K.1 *ᵥ V t x +
        (∑ j, Matrix.of (K.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun i ↦ G [i] t x) j) =
        Matrix.of K.2.2.1 *ᵥ G [] t x + K.2.2.2 := by
  obtain ⟨i, hi⟩ := C.cover y
  have hi' : dist y (C.pole i) < 1 / 8 := by linarith only [hi]
  obtain ⟨hc, -, hb⟩ := C.background_read i t θ hi'
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hE := (C.evolution i δ hδ).point_equation ht x
  have h₁ : G [] t x = C.words i δ [] t x := h.words_eq [] (Nat.zero_le _) i t ht x hi
  have h₂ : V t x = C.velocity i δ t x := h.velocity_eq i t ht x hi
  have h₃ : (fun l : L ↦ G [l] t x) = fun l ↦ C.words i δ [l] t x :=
    funext fun l ↦ h.words_eq [l] hr i t ht x hi
  have hb' : C.background i t x = _ := hb
  rw [hb', ← h₁, ← h₂, ← h₃] at hE
  exact ⟨C.pole i, hc, hE⟩

/-- The initial array of the glued section. -/
theorem Glued.initial {δ : ℝ} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : C.Glued δ G V) (hδ : δ ∈ Icc 0 cap) (θ : ℝ × ℝ) (y : UnitSphere) :
    G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      dampingArray ε J Ω u.height (base δ) f (a, (θ, (y : Space))) := by
  obtain ⟨i, hi⟩ := C.cover y
  have hi' : dist y (C.pole i) < 1 / 8 := by linarith only [hi]
  have haI : a ∈ Icc a D := ⟨le_rfl, u.start_lt.le⟩
  have h₁ := h.words_eq [] (Nat.zero_le _) i a haI
    (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) hi
  have h₂ := C.initial_eq i δ hδ θ y
  have h₃ := (C.background_read i a θ hi').2.1
  have h₄ := (C.evolution i δ hδ).1
  rw [h₃] at h₂
  exact h₁.trans ((congrArg (fun g : C(X, Vec) ↦ g _) h₄).trans h₂)

/-- Section 6.2, after (6.6): for `2 ≤ r`, the last components of the glued section, divided by
`finiteGraphWeight ε i`, are the derivatives of its first component along the section. -/
theorem Glued.gradient {δ : ℝ} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : C.Glued δ G V) (hr : 2 ≤ r) (hf : ContDiff ℝ ∞ f) (hδ : δ ∈ Icc 0 cap)
    (hb : ContDiff ℝ 2 (base δ)) {t : ℝ} (ht : t ∈ Icc a D) (θ : ℝ × ℝ) (y : UnitSphere)
    (i : Fin 4) :
    (finiteGraphWeight ε i)⁻¹ *
      G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) i.succ.succ =
      fderiv ℝ (fun z ↦ finiteAcousticAmbientLift (G [] t) z 0) (θ, y)
        (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2 := by
  have hJ : J ≠ 0 := by linarith only [u.radius_large]
  refine damping_gradient_eq_of_glued hJ u.eps_pos.ne' Ω .outgoing α ℓ δ u.start_lt.le u.height f
    (dampingPotential ε u.height (base δ) f) (dampingRadial ε u.height (base δ) f) u.height_smooth
    u.height_periodic (fun θ y ↦ ?_) G V h.words_continuous h.time (fun t ht w hw j ↦ ?_)
    (fun θ y ↦ h.initial hδ θ y) (half_pos u.mass_pos) (fun t ht θ y ↦ ?_) t ht θ y i
  · exact (contDiffAt_dampingPotential (x := (a, θ, (y : Space))) u.height_smooth hb.contDiffAt
      (hf.of_le (by simp)).contDiffAt).differentiableAt (by simp)
  · have h' := h.space t ht w (by omega) j 0
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using h'
  · obtain ⟨pole, -, -, h₁, h₂⟩ := h.equation (by omega) hδ ht θ y
    exact ⟨pole, h₁, h₂⟩

end DampingCaps

end NLW
