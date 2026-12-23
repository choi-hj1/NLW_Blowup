module

public import NLW.Acoustic.OuterSlowJoint
public import NLW.Angular.HeatRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite joint regularity of the slow velocity and potential

Lemma 4.7 (Section 4.5), regularity. The slow equation (4.39) is a first-order rate for each
rotation word of the velocity, with the ordered quotient of the force words by the mass words on the
right, and the rate of a potential word is `-1/2` times the velocity word. Assume that the words
through order `K` are continuous, that each spatial derivative of a word is given by the next
rotation words, that these rates hold, and that the zeroth velocity and mass words (the
denominators) are nonzero. Then on the cone over an open part of the sphere, up to both ends of the
time interval, a velocity word `w` has joint regularity of order `n` if `|w| + n + 1 ≤ K`, and a
potential word if `|w| + n ≤ K`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- The radial extension of a time-dependent function on the sphere. -/
@[expose] noncomputable def outerSlowLift (f : ℝ → UnitSphere → ℝ) (p : ℝ × Space) : ℝ :=
  f p.1 (sphereNormalize p.2)

/-- The punctured cone over a part of the sphere. -/
@[expose] def outerSlowCone (D : Set UnitSphere) : Set Space :=
  {x | x ≠ 0 ∧ sphereNormalize x ∈ D}

theorem continuousAt_outerSlow_normalize {x : Space} (hx : x ≠ 0) :
    ContinuousAt sphereNormalize x :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (contDiffAt_sphereNormalize hx).continuousAt

theorem isOpen_outerSlowCone {D : Set UnitSphere} (hD : IsOpen D) : IsOpen (outerSlowCone D) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hxD⟩
  filter_upwards [isOpen_compl_singleton.mem_nhds hx,
    (continuousAt_outerSlow_normalize hx).preimage_mem_nhds (hD.mem_nhds hxD)] with y hy hyD
  exact ⟨hy, hyD⟩

theorem coe_mem_outerSlowCone {D : Set UnitSphere} {y : UnitSphere} (hy : y ∈ D) :
    (y : Space) ∈ outerSlowCone D := by
  refine ⟨fun h => ?_, by rwa [sphereNormalize_coe]⟩
  have hn := mem_sphere_zero_iff_norm.mp y.property
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem outerSlowLift_coe (f : ℝ → UnitSphere → ℝ) (t : ℝ) (y : UnitSphere) :
    outerSlowLift f (t, (y : Space)) = f t y := by
  simp only [outerSlowLift, sphereNormalize_coe]

/-- Continuity on the sphere passes to the radial extension. -/
theorem continuousOn_outerSlowLift {f : ℝ → UnitSphere → ℝ} {I : Set ℝ} {D : Set UnitSphere}
    (hf : ContinuousOn (fun q : ℝ × UnitSphere => f q.1 q.2) (I ×ˢ D)) :
    ContinuousOn (outerSlowLift f) (I ×ˢ outerSlowCone D) := by
  refine hf.comp (g := fun q : ℝ × UnitSphere => f q.1 q.2)
    (f := fun p : ℝ × Space => (p.1, sphereNormalize p.2)) ?_ (fun p hp => ⟨hp.1, hp.2.2⟩)
  intro p hp
  exact (continuousAt_fst.prodMk
    ((continuousAt_outerSlow_normalize hp.2.1).comp continuousAt_snd)).continuousWithinAt

/-- The rotation coefficients of the spatial derivative are smooth away from
the origin. -/
theorem contDiffOn_outerSlow_coefficient (J : ℝ) (ij : Fin 3 × Fin 3) (I : Set ℝ)
    (D : Set UnitSphere) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => normalizedHeatSpaceCoefficient J ij p.2)
      (I ×ˢ outerSlowCone D) := by
  intro p hp
  have hn : ContDiffAt ℝ ∞ (fun z : Space => ‖z‖⁻¹) p.2 :=
    (contDiffAt_norm ℝ hp.2.1).inv (norm_ne_zero_iff.mpr hp.2.1)
  have ha := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) ij.1).contDiff.contDiffAt.comp p.2
    (contDiffAt_sphereNormalize hp.2.1)
  have hh : ContDiffAt ℝ ∞ (normalizedHeatSpaceCoefficient J ij) p.2 :=
    ((contDiffAt_const.mul hn).mul ha).smul contDiffAt_const
  exact (hh.comp p contDiff_snd.contDiffAt).contDiffWithinAt

/-- The words of the full velocity `r + W`. -/
@[expose] noncomputable def outerSlowVelocityWord (r : ℝ → ℝ) (W : Word → ℝ → UnitSphere → ℝ)
    (w : Word) (t : ℝ) (y : UnitSphere) : ℝ :=
  (if w.isEmpty then r t else 0) + W w t y

/-- The words of the time coefficient `1 / R - 1 + s - c`. -/
@[expose] noncomputable def outerSlowMassWord (c : ℝ) (r : ℝ → ℝ) (W : Word → ℝ → UnitSphere → ℝ)
    (w : Word) (t : ℝ) (y : UnitSphere) : ℝ :=
  roundSlowSpatialQuotient (fun v => outerSlowVelocityWord r W v t y)
    (fun v : Word => if v.isEmpty then (1 : ℝ) else 0) w + (if w.isEmpty then t - 1 - c else 0)

/-- The words of the right side `S + e - (1 / 2) Δ_y G`. -/
@[expose] noncomputable def outerSlowForceWord (e : ℝ) (S : Word → UnitSphere → ℝ)
    (G : Word → ℝ → UnitSphere → ℝ) (w : Word) (t : ℝ) (y : UnitSphere) : ℝ :=
  S w y + (if w.isEmpty then e else 0) + -(1 / 4 : ℝ) * ∑ ij : Fin 3 × Fin 3, G (w ++ [ij, ij]) t y

/-- The words of the velocity rate, the quotient of the force by the time
coefficient. -/
@[expose] noncomputable def outerSlowRateWord (c e : ℝ) (r : ℝ → ℝ) (S : Word → UnitSphere → ℝ)
    (W G : Word → ℝ → UnitSphere → ℝ) (w : Word) (t : ℝ) (y : UnitSphere) : ℝ :=
  roundSlowSpatialQuotient (fun v => outerSlowMassWord c r W v t y)
    (fun v => outerSlowForceWord e S G v t y) w

/-- The word families of a solution of the slow equation on a part `D` of the
sphere: spatial derivatives of the words, and the two rates of the system.
`K` is the number of retained rotations. -/
structure OuterSlowWordSystem (a b J c e : ℝ) (K : ℕ) (D : Set UnitSphere) (r : ℝ → ℝ)
    (S : Word → UnitSphere → ℝ) (W G : Word → ℝ → UnitSphere → ℝ) : Prop where
  velocity_continuous : ∀ w : Word, w.length ≤ K →
    ContinuousOn (fun q : ℝ × UnitSphere => W w q.1 q.2) (Icc a b ×ˢ D)
  potential_continuous : ∀ w : Word, w.length ≤ K →
    ContinuousOn (fun q : ℝ × UnitSphere => G w q.1 q.2) (Icc a b ×ˢ D)
  velocity_space : ∀ w : Word, w.length < K → ∀ t ∈ Icc a b, ∀ x ∈ outerSlowCone D,
    HasFDerivAt (fun x => W w t (sphereNormalize x)) (∑ ij : Fin 3 × Fin 3,
      W (ij :: w) t (sphereNormalize x) • normalizedHeatSpaceCoefficient J ij x) x
  potential_space : ∀ w : Word, w.length < K → ∀ t ∈ Icc a b, ∀ x ∈ outerSlowCone D,
    HasFDerivAt (fun x => G w t (sphereNormalize x)) (∑ ij : Fin 3 × Fin 3,
      G (ij :: w) t (sphereNormalize x) • normalizedHeatSpaceCoefficient J ij x) x
  source : ∀ w : Word, w.length ≤ K →
    ContDiffOn ℝ ∞ (fun x : Space => S w (sphereNormalize x)) (outerSlowCone D)
  velocity_ne : ∀ t ∈ Icc a b, ∀ y ∈ D, outerSlowVelocityWord r W [] t y ≠ 0
  mass_ne : ∀ t ∈ Icc a b, ∀ y ∈ D, outerSlowMassWord c r W [] t y ≠ 0
  potential_rate : ∀ w : Word, w.length ≤ K → ∀ t ∈ Icc a b, ∀ y ∈ D,
    HasDerivWithinAt (fun s => G w s y) (-(1 / 2 : ℝ) * W w t y) (Icc a b) t
  velocity_rate : ∀ w : Word, w.length + 2 ≤ K → ∀ t ∈ Icc a b, ∀ y ∈ D,
    HasDerivWithinAt (fun s => outerSlowVelocityWord r W w s y)
      (outerSlowRateWord c e r S W G w t y) (Icc a b) t

section Regularity

variable {a b J c e : ℝ} {K : ℕ} {D : Set UnitSphere} {r : ℝ → ℝ}
  {S : Word → UnitSphere → ℝ} {W G : Word → ℝ → UnitSphere → ℝ}

private theorem contDiffOn_outerSlow_constant_word {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : Word) (T : Set (ℝ × Space)) :
    ContDiffOn ℝ n (fun p : ℝ × Space => if w.isEmpty then f p.1 else 0) T := by
  cases w with
  | nil => exact ((hf.of_le (by exact_mod_cast le_top)).comp contDiff_fst).contDiffOn
  | cons _ _ => exact contDiffOn_const

/-- The rate words keep the joint regularity of the velocity words of no larger
length and of the potential words with two more letters. -/
private theorem OuterSlowWordSystem.contDiffOn_rate (h : OuterSlowWordSystem a b J c e K D r S W G)
    {n : ℕ} {w : Word}
    (hV : ∀ v : Word, v.length ≤ w.length →
      ContDiffOn ℝ n (outerSlowLift (outerSlowVelocityWord r W v)) (Icc a b ×ˢ outerSlowCone D))
    (hG : ∀ v : Word, v.length ≤ w.length + 2 →
      ContDiffOn ℝ n (outerSlowLift (G v)) (Icc a b ×ˢ outerSlowCone D))
    (hw : w.length ≤ K) :
    ContDiffOn ℝ n (outerSlowLift (outerSlowRateWord c e r S W G w))
      (Icc a b ×ˢ outerSlowCone D) := by
  have hinv := contDiffOn_roundSlowSpatialQuotient (n := (n : ℕ∞ω)) (N := w.length)
    (f := fun v p => outerSlowLift (outerSlowVelocityWord r W v) p)
    (g := fun (v : Word) (_ : ℝ × Space) => if v.isEmpty then (1 : ℝ) else 0)
    (U := Icc a b ×ˢ outerSlowCone D)
    (fun p hp => h.velocity_ne p.1 hp.1 _ hp.2.2) hV (fun _ _ => contDiffOn_const)
  have hmass (v : Word) (hv : v.length ≤ w.length) :
      ContDiffOn ℝ n (outerSlowLift (outerSlowMassWord c r W v)) (Icc a b ×ˢ outerSlowCone D) :=
    (hinv v hv).add (contDiffOn_outerSlow_constant_word (f := fun t => t - 1 - c)
      ((contDiff_id.sub contDiff_const).sub contDiff_const) v _)
  have hforce (v : Word) (hv : v.length ≤ w.length) :
      ContDiffOn ℝ n (outerSlowLift (outerSlowForceWord e S G v)) (Icc a b ×ˢ outerSlowCone D) := by
    have hS : ContDiffOn ℝ n (fun p : ℝ × Space => S v (sphereNormalize p.2))
        (Icc a b ×ˢ outerSlowCone D) :=
      ((h.source v (hv.trans hw)).of_le (by exact_mod_cast le_top)).comp contDiffOn_snd
        (fun p hp => hp.2)
    refine (hS.add contDiffOn_const).add (contDiffOn_const.mul (ContDiffOn.sum fun ij _ =>
      hG (v ++ [ij, ij]) ?_))
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  exact contDiffOn_roundSlowSpatialQuotient (n := (n : ℕ∞ω)) (N := w.length)
    (f := fun v p => outerSlowLift (outerSlowMassWord c r W v) p)
    (g := fun v p => outerSlowLift (outerSlowForceWord e S G v) p)
    (U := Icc a b ×ˢ outerSlowCone D)
    (fun p hp => h.mass_ne p.1 hp.1 _ hp.2.2) hmass hforce w le_rfl

private theorem contDiffOn_outerSlow_space_sum {n : ℕ} {F : Word → ℝ → UnitSphere → ℝ} {w : Word}
    (hF : ∀ ij, ContDiffOn ℝ n (outerSlowLift (F (ij :: w))) (Icc a b ×ˢ outerSlowCone D)) :
    ContDiffOn ℝ n (fun p : ℝ × Space => ∑ ij : Fin 3 × Fin 3,
      F (ij :: w) p.1 (sphereNormalize p.2) • normalizedHeatSpaceCoefficient J ij p.2)
      (Icc a b ×ˢ outerSlowCone D) :=
  ContDiffOn.sum fun ij _ => (hF ij).smul
    ((contDiffOn_outerSlow_coefficient J ij _ D).of_le (by exact_mod_cast le_top))

/-- Lemma 4.7, finite joint regularity, for a word system (which supplies the continuity, the
spatial derivatives, the nonzero denominators and the rates), with `a < b`, `D` open and `r` smooth.
A velocity word `w` is `C^n` if `|w| + n + 1 ≤ K`, and a potential word is `C^n` if `|w| + n ≤ K`,
up to both ends of the time interval. -/
theorem OuterSlowWordSystem.contDiffOn_words (h : OuterSlowWordSystem a b J c e K D r S W G)
    (hab : a < b) (hD : IsOpen D) (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    (∀ w : Word, w.length + n + 1 ≤ K →
      ContDiffOn ℝ n (outerSlowLift (outerSlowVelocityWord r W w)) (Icc a b ×ˢ outerSlowCone D)) ∧
    ∀ w : Word, w.length + n ≤ K →
      ContDiffOn ℝ n (outerSlowLift (G w)) (Icc a b ×ˢ outerSlowCone D) := by
  have hU := isOpen_outerSlowCone hD
  have hrw (n : ℕ) (w : Word) := contDiffOn_outerSlow_constant_word (n := n) hr w
    (Icc a b ×ˢ outerSlowCone D)
  induction n with
  | zero =>
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · exact (hrw 0 w).add (contDiffOn_zero.mpr
        (continuousOn_outerSlowLift (h.velocity_continuous w (by omega))))
    · exact contDiffOn_zero.mpr (continuousOn_outerSlowLift (h.potential_continuous w (by omega)))
  | succ n ih =>
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · refine contDiffOn_succ_outerSlow_prod hab hU
        (ft := outerSlowLift (outerSlowRateWord c e r S W G w))
        (fx := fun p => ∑ ij : Fin 3 × Fin 3, outerSlowVelocityWord r W (ij :: w) p.1
          (sphereNormalize p.2) • normalizedHeatSpaceCoefficient J ij p.2)
        (fun p hp => h.velocity_rate w (by omega) p.1 hp.1 _ hp.2.2) (fun p hp => ?_)
        (h.contDiffOn_rate (fun v hv => ih.1 v (by omega)) (fun v hv => ih.2 v (by omega)) (by omega))
        (contDiffOn_outerSlow_space_sum fun ij => ih.1 (ij :: w) (by
          simp only [List.length_cons]; omega))
      have hd := (h.velocity_space w (by omega) p.1 hp.1 p.2 hp.2).const_add
        (if w.isEmpty then r p.1 else 0)
      refine hd.congr_fderiv (Finset.sum_congr rfl fun ij _ => ?_)
      simp only [outerSlowVelocityWord, List.isEmpty_cons, Bool.false_eq_true, ite_false, zero_add]
    · refine contDiffOn_succ_outerSlow_prod hab hU
        (ft := fun p => -(1 / 2 : ℝ) * W w p.1 (sphereNormalize p.2))
        (fx := fun p => ∑ ij : Fin 3 × Fin 3, G (ij :: w) p.1
          (sphereNormalize p.2) • normalizedHeatSpaceCoefficient J ij p.2)
        (fun p hp => h.potential_rate w (by omega) p.1 hp.1 _ hp.2.2)
        (fun p hp => h.potential_space w (by omega) p.1 hp.1 p.2 hp.2) ?_
        (contDiffOn_outerSlow_space_sum fun ij => ih.2 (ij :: w) (by
          simp only [List.length_cons]; omega))
      refine contDiffOn_const.mul (((ih.1 w (by omega)).sub (hrw n w)).congr fun p _ => ?_)
      simp only [outerSlowLift, outerSlowVelocityWord, add_sub_cancel_left]

end Regularity

end NLW
