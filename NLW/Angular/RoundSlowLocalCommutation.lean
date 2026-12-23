module

public import NLW.Angular.InverseWords
public import NLW.Angular.RoundDiskSobolev
public import NLW.Angular.OutgoingSlowComparison
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local time and rotation commutation for the round slow equation -/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace NLW

private theorem hasDerivAt_integral_on_rotation_rectangle
    {F D : ℝ → ℝ → ℝ} {V : Set ℝ} {a b : ℝ}
    (hV : V ∈ 𝓝 0)
    (hF : ContinuousOn (Function.uncurry F) (V ×ˢ uIcc a b))
    (hD : ContinuousOn (Function.uncurry D) (V ×ˢ uIcc a b))
    (hd : ∀ s ∈ V, ∀ t ∈ uIcc a b, HasDerivAt (fun z => F z t) (D s t) s) :
    HasDerivAt (fun z => ∫ t in a..b, F z t) (∫ t in a..b, D 0 t) 0 := by
  have hfderiv : Set.EqOn (fun q : ℝ × ℝ => fderiv ℝ (fun z => F z q.2) q.1)
      (fun q => ContinuousLinearMap.toSpanSingleton ℝ (D q.1 q.2)) (V ×ˢ uIcc a b) :=
    fun q hq => (hd q.1 hq.1 q.2 hq.2).hasFDerivAt.fderiv
  have hc := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn hD
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) hV hF
    (fun t ht s hs => (hd s hs t ht).differentiableAt.differentiableWithinAt)
    (hc.congr hfderiv)
  have hslice : ContinuousOn (fun t => fderiv ℝ (fun z => F z t) 0) (uIcc a b) :=
    ContinuousOn.uncurry_left (f := fun s t => fderiv ℝ (fun z => F z t) s)
      0 (mem_of_mem_nhds hV) (hc.congr hfderiv)
  convert h.hasDerivAt using 1
  rw [ContinuousLinearMap.intervalIntegral_apply (hslice.intervalIntegrable)]
  exact intervalIntegral.integral_congr fun t ht => (hd 0 (mem_of_mem_nhds hV) t ht).deriv.symm

private theorem rotation_orbit_add (i j : Fin 3) (hij : i ≠ j)
    (r s : ℝ) (x : UnitSphere) :
    sphereMap (rotPlane i j hij (r + s)) x =
      sphereMap (rotPlane i j hij r) (sphereMap (rotPlane i j hij s) x) := by
  apply Subtype.ext
  change rotPlane i j hij (r + s) (x : Space) = rotPlane i j hij r (rotPlane i j hij s (x : Space))
  apply PiLp.ext
  intro k
  simp only [rot_plane_apply, ite_eq_right hij, ite_eq_right hij.symm, Real.sin_add, Real.cos_add]
  split_ifs <;> ring

private theorem hasDerivAt_rotation_orbit {u : UnitSphere → ℝ}
    (i j : Fin 3) (hij : i ≠ j) (x : UnitSphere) (s : ℝ)
    (h : DifferentiableAt ℝ
      (fun z => u (sphereMap (rotPlane i j hij z) (sphereMap (rotPlane i j hij s) x))) 0) :
    HasDerivAt (fun z => u (sphereMap (rotPlane i j hij z) x))
      (sphereAngularDerivative i j u (sphereMap (rotPlane i j hij s) x)) s := by
  rw [sphereAngularDerivative, dite_eq_left hij]
  have hshift : HasDerivAt (fun z : ℝ => z - s) 1 s := (hasDerivAt_id s).sub_const s
  have hd := h.hasDerivAt.comp_of_eq s hshift (sub_self s).symm
  rw [mul_one] at hd
  have he (z : ℝ) :
      u (sphereMap (rotPlane i j hij z) x) =
        u (sphereMap (rotPlane i j hij (z - s)) (sphereMap (rotPlane i j hij s) x)) := by
    rw [← rotation_orbit_add, sub_add_cancel]
  exact hd.congr_of_eventuallyEq (Eventually.of_forall he)

/-- On a product rectangle the time-increment identity survives every retained
rotation word. The lower words have genuine rotation derivatives at points of
the rectangle, and the forcing words are jointly continuous there. -/
theorem scaledSphereWord_sub_eq_integral_on_rectangle
    {U : Set UnitSphere} {a b J : ℝ} {W Q : ℝ → UnitSphere → ℝ} {k : ℕ}
    (hU : IsOpen U)
    (hQ : ∀ w : List (Fin 3 × Fin 3), w.length ≤ k →
      ContinuousOn (fun q : ℝ × UnitSphere => scaledSphereWord J w (Q q.1) q.2)
        (uIcc a b ×ˢ U))
    (hrot : ∀ w : List (Fin 3 × Fin 3), w.length < k →
      ∀ t ∈ uIcc a b, ∀ x ∈ U, ∀ (i j : Fin 3) (hij : i ≠ j),
        DifferentiableAt ℝ
          (fun z => scaledSphereWord J w (W t) (sphereMap (rotPlane i j hij z) x)) 0 ∧
        DifferentiableAt ℝ
          (fun z => scaledSphereWord J w (Q t) (sphereMap (rotPlane i j hij z) x)) 0)
    (hW : ∀ x ∈ U, W b x - W a x = ∫ t in a..b, Q t x)
    (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ k) {x : UnitSphere} (hx : x ∈ U) :
    scaledSphereWord J w (W b) x - scaledSphereWord J w (W a) x =
      ∫ t in a..b, scaledSphereWord J w (Q t) x := by
  induction w generalizing x with
  | nil => exact hW x hx
  | cons ij w ih =>
    obtain ⟨i, j⟩ := ij
    have hw' : w.length < k := Nat.lt_of_succ_le hw
    by_cases hij : i = j
    · subst j
      simp [scaledSphereWord, sphereAngularDerivative]
    let γ (z : ℝ) := sphereMap (rotPlane i j hij z) x
    have hγ : Continuous γ :=
      ((continuous_rot_plane i j hij).comp (continuous_id.prodMk continuous_const)).subtype_mk _
    have hzero : γ 0 = x := Subtype.ext (rot_plane_zero_apply i j hij (x : Space))
    let V := γ ⁻¹' U
    have hV : V ∈ 𝓝 0 := (hU.preimage hγ).mem_nhds (show γ 0 ∈ U from hzero ▸ hx)
    have hmaps : MapsTo (fun q : ℝ × ℝ => (q.2, γ q.1)) (V ×ˢ uIcc a b) (uIcc a b ×ˢ U) :=
      fun _ hq => ⟨hq.2, hq.1⟩
    have hcont : Continuous (fun q : ℝ × ℝ => (q.2, γ q.1)) :=
      continuous_snd.prodMk (hγ.comp continuous_fst)
    have hraw (s : ℝ) (hs : s ∈ V) (t : ℝ) (ht : t ∈ uIcc a b) :
        HasDerivAt (fun z => scaledSphereWord J w (Q t) (γ z))
          (sphereAngularDerivative i j (scaledSphereWord J w (Q t)) (γ s)) s :=
      hasDerivAt_rotation_orbit i j hij x s (hrot w hw' t ht (γ s) hs i j hij).2
    by_cases hJ : J = 0
    · subst J
      simp [scaledSphereWord]
    have hDc : ContinuousOn
        (fun q : ℝ × ℝ => sphereAngularDerivative i j (scaledSphereWord J w (Q q.2)) (γ q.1))
        (V ×ˢ uIcc a b) := by
      have hc := (continuous_const (y := J)).continuousOn.mul
        ((hQ ((i, j) :: w) hw).comp hcont.continuousOn hmaps)
      exact hc.congr (fun q _ => by simp [scaledSphereWord, hJ])
    have hi := hasDerivAt_integral_on_rotation_rectangle (a := a) (b := b)
      (F := fun z t => scaledSphereWord J w (Q t) (γ z))
      (D := fun z t => sphereAngularDerivative i j (scaledSphereWord J w (Q t)) (γ z)) hV
      ((hQ w hw'.le).comp hcont.continuousOn hmaps) hDc hraw
    have he := hi.congr_of_eventuallyEq (eventually_of_mem hV fun z hz => ih hw'.le hz)
    have hder (t : ℝ) (ht : t ∈ uIcc a b) :
        HasDerivAt (fun z => scaledSphereWord J w (W t) (γ z))
          (sphereAngularDerivative i j (scaledSphereWord J w (W t)) x) 0 := by
      rw [sphereAngularDerivative, dite_eq_left hij]
      exact (hrot w hw' t ht x hx i j hij).1.hasDerivAt
    have hdiff := ((hder b right_mem_uIcc).sub (hder a left_mem_uIcc)).unique he
    rw [hzero] at hdiff
    simp only [scaledSphereWord, ← mul_sub, ← intervalIntegral.integral_const_mul, hdiff]


/-- On a relatively open moving region, the local velocity integral equation
commutes with all retained rotation words, including at both time endpoints. -/
theorem hasDerivWithinAt_scaledSphereWord_of_local_integral
    {Ω : Set (ℝ × UnitSphere)} {a b J t : ℝ} {x : UnitSphere}
    {W Q : ℝ → UnitSphere → ℝ} {k : ℕ}
    (ht : t ∈ Icc a b) (hΩ : Ω ∈ 𝓝[Icc a b ×ˢ (univ : Set UnitSphere)] (t, x))
    (hQ : ∀ w : List (Fin 3 × Fin 3), w.length ≤ k →
      ContinuousOn (fun q : ℝ × UnitSphere => scaledSphereWord J w (Q q.1) q.2) Ω)
    (hrot : ∀ w : List (Fin 3 × Fin 3), w.length < k →
      ∀ s y, (s, y) ∈ Ω → ∀ (i j : Fin 3) (hij : i ≠ j),
        DifferentiableAt ℝ
          (fun z => scaledSphereWord J w (W s) (sphereMap (rotPlane i j hij z) y)) 0 ∧
        DifferentiableAt ℝ
          (fun z => scaledSphereWord J w (Q s) (sphereMap (rotPlane i j hij z) y)) 0)
    (hW : ∀ u v y, (∀ s ∈ uIcc u v, (s, y) ∈ Ω) →
      W v y - W u y = ∫ s in u..v, Q s y)
    (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ k) :
    HasDerivWithinAt (fun s => scaledSphereWord J w (W s) x)
      (scaledSphereWord J w (Q t) x) (Icc a b) t := by
  obtain ⟨I, hI, V, hV, hrect⟩ := mem_nhdsWithin_prod_iff.mp hΩ
  rw [nhdsWithin_univ] at hV
  let U := interior V
  have hx : x ∈ U := mem_interior_iff_mem_nhds.mpr hV
  obtain ⟨δ, hδ, hδI⟩ := Metric.mem_nhdsWithin_iff.mp hI
  let l := max a (t - δ / 2)
  let r := min b (t + δ / 2)
  have ht' : t ∈ Icc l r :=
    ⟨max_le ht.1 (by linarith only [hδ]), le_min ht.2 (by linarith only [hδ])⟩
  have hsmall : Icc l r ∈ 𝓝[Icc a b] t := by
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    intro s hs
    have hs' := abs_lt.mp (by simpa only [Metric.mem_ball, Real.dist_eq] using hs.1)
    exact ⟨max_le hs.2.1 (by linarith only [hs'.1]), le_min hs.2.2 (by linarith only [hs'.2])⟩
  have hsub : Icc l r ×ˢ U ⊆ Ω := by
    intro q hq
    have hl := (le_max_right a (t - δ / 2)).trans hq.1.1
    have hr := hq.1.2.trans (min_le_right b (t + δ / 2))
    have hball : q.1 ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hl, hδ], by linarith only [hr, hδ]⟩
    exact hrect ⟨hδI ⟨hball, (le_max_left _ _).trans hq.1.1,
      hq.1.2.trans (min_le_left _ _)⟩, interior_subset hq.2⟩
  have hinc (s : ℝ) (hs : s ∈ Icc l r) :
      scaledSphereWord J w (W s) x - scaledSphereWord J w (W t) x =
        ∫ τ in t..s, scaledSphereWord J w (Q τ) x := by
    have hrect' : uIcc t s ×ˢ U ⊆ Ω := (prod_mono_left (uIcc_subset_Icc ht' hs)).trans hsub
    exact scaledSphereWord_sub_eq_integral_on_rectangle isOpen_interior
      (fun v hv => (hQ v hv).mono hrect')
      (fun v hv τ hτ y hy => hrot v hv τ y (hrect' ⟨hτ, hy⟩))
      (fun y hy => hW t s y (fun τ hτ => hrect' ⟨hτ, hy⟩)) w hw hx
  let f (s : ℝ) := scaledSphereWord J w (Q s) x
  have hf : ContinuousOn f (Icc l r) := (hQ w hw).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => hsub ⟨hs, hx⟩)
  let π := projIcc l r (ht'.1.trans ht'.2)
  let g (s : ℝ) := f (π s)
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hgf : EqOn g f (Icc l r) := fun s hs => by
    change f (π s) = f s
    rw [show π s = ⟨s, hs⟩ from projIcc_of_mem _ hs]
  have hd := integral_hasDerivAt_right (hg.intervalIntegrable t t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [hgf ht'] at hd
  refine ((hd.const_add (scaledSphereWord J w (W t) x)).hasDerivWithinAt.congr_of_mem
    (s := Icc l r) (fun s hs => ?_) ht').mono_of_mem_nhdsWithin hsmall
  have heq := intervalIntegral.integral_congr (μ := volume) (hgf.mono (uIcc_subset_Icc ht' hs))
  rw [heq]
  exact eq_add_of_sub_eq' (hinc s hs)


/-- The perturbation-velocity right-hand side on a round cap, in the split
form used by the classical slow comparison. -/
@[expose] noncomputable def roundSlowVelocityRhs (ε c₀ J : ℝ) (r : ℝ → ℝ)
    (S : UnitSphere → ℝ) (W G : ℝ → UnitSphere → ℝ) (t : ℝ) (x : UnitSphere) : ℝ :=
  (S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x +
    deriv r t / ((r t + W t x) * r t) * W t x) /
    outgoingSlowA ε c₀ t (r t + W t x)

/-- At a strict interior point of a moving physical round disk, the time
derivative of every retained rotation of the velocity perturbation is the
same rotation of the equation's right-hand side. -/
theorem hasDerivWithinAt_roundSlow_velocity_word_on_moving_disk
    {a b t J ε c₀ : ℝ} {k : ℕ} {p x : UnitSphere} {radius r : ℝ → ℝ}
    {S : UnitSphere → ℝ} {W G : ℝ → UnitSphere → ℝ}
    (hradius : ContinuousOn radius (Icc a b))
    (ht : t ∈ Icc a b) (hx : x ∈ physicalRoundDisk p J (radius t)) :
    let Ω : Set (ℝ × UnitSphere) :=
      {q | q.1 ∈ Icc a b ∧ q.2 ∈ physicalRoundDisk p J (radius q.1)}
    let Q := roundSlowVelocityRhs ε c₀ J r S W G
    (∀ w : List (Fin 3 × Fin 3), w.length ≤ k →
      ContinuousOn (fun q : ℝ × UnitSphere => scaledSphereWord J w (Q q.1) q.2) Ω) →
    (∀ w : List (Fin 3 × Fin 3), w.length < k →
      ∀ s y, (s, y) ∈ Ω → ∀ (i j : Fin 3) (hij : i ≠ j),
        DifferentiableAt ℝ
          (fun z => scaledSphereWord J w (W s) (sphereMap (rotPlane i j hij z) y)) 0 ∧
        DifferentiableAt ℝ
          (fun z => scaledSphereWord J w (Q s) (sphereMap (rotPlane i j hij z) y)) 0) →
    (∀ u v y, (∀ s ∈ uIcc u v, (s, y) ∈ Ω) →
      W v y - W u y = ∫ s in u..v, Q s y) →
    ∀ w : List (Fin 3 × Fin 3), w.length ≤ k →
      HasDerivWithinAt (fun s => scaledSphereWord J w (W s) x)
        (scaledSphereWord J w (Q t) x) (Icc a b) t := by
  intro Ω Q hQ hrot hW w hw
  apply hasDerivWithinAt_scaledSphereWord_of_local_integral ht ?_ hQ hrot hW w hw
  let B := Icc a b ×ˢ (univ : Set UnitSphere)
  let depth (q : ℝ × UnitSphere) := sphereFrame p (q.2 : Space) 2
  let distFromCenter (q : ℝ × UnitSphere) :=
    let y := frameProjection p (J • (q.2 : Space))
    ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖
  have hd : Continuous depth :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      ((sphereFrame p).continuous.comp (continuous_subtypeVal.comp continuous_snd))
  have hdist : Continuous distFromCenter := by
    let P (q : ℝ × UnitSphere) := frameProjection p (J • (q.2 : Space))
    have hP : Continuous P := (contDiff_frameProjection (n := ∞) p).continuous.comp
      ((continuous_const (y := J)).smul (continuous_subtypeVal.comp continuous_snd))
    have hsq : Continuous (fun q => Real.sqrt ((P q).1 ^ 2 + (P q).2 ^ 2)) :=
      Real.continuous_sqrt.comp (((continuous_fst.comp hP).pow 2).add ((continuous_snd.comp hP).pow 2))
    convert hsq using 1
    funext q
    change ‖(!₂[(P q).1, (P q).2] : EuclideanSpace ℝ (Fin 2))‖ = _
    rw [← frameChart_pair_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hrad : ContinuousOn (fun q : ℝ × UnitSphere => radius q.1) B :=
    hradius.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hpos : {q | 0 < depth q} ∈ 𝓝[B] (t, x) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hd).mem_nhds hx.1)
  have hgap : {q : ℝ × UnitSphere | distFromCenter q < radius q.1} ∈ 𝓝[B] (t, x) := by
    simpa only [preimage, mem_Ioi, Pi.sub_apply, sub_pos] using
      ((hrad (t, x) ⟨ht, mem_univ _⟩).sub hdist.continuousWithinAt).preimage_mem_nhdsWithin
        (Ioi_mem_nhds (sub_pos.mpr hx.2))
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (inter_mem hpos hgap)) fun _ h =>
    ⟨h.1.1, h.2.1, h.2.2⟩

end NLW
