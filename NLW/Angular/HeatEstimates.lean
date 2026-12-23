module

public import NLW.Angular.HeatExtensionBounds
public import NLW.Angular.AdjustedHigher

import NLW.Angular.MixedLaplacian
import Mathlib.Tactic.Linarith

/-! # Full estimates for the adjusted spherical heat solution -/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- The homogeneous correction uses only the restriction of its input to the sphere. -/
theorem angularHeatTraceAdjustment_congr_on_sphere {r b a : ℝ} {F G : Space → ℝ}
    (h : ∀ z : UnitSphere, F (z : Space) = G (z : Space)) :
    angularHeatTraceAdjustment r b a F = angularHeatTraceAdjustment r b a G := by
  funext x y
  unfold angularHeatTraceAdjustment
  apply tsum_congr
  intro l
  have hmode : heatSourceMode (fun _ => F) y l a = heatSourceMode (fun _ => G) y l a := by
    unfold heatSourceMode zonalIntegral
    rw [show (fun z : UnitSphere => legendre l (inner ℝ (y : Space) (z : Space)) *
        F (z : Space)) = (fun z : UnitSphere => legendre l (inner ℝ (y : Space) (z : Space)) *
        G (z : Space)) from funext fun z => congrArg (fun s => _ * s) (h z)]
  rw [hmode]

/-- Smooth extensions with the same initial sphere values give the same adjusted
solution. The equality holds as a function, so it also transfers all intrinsic
word, trace, and time derivative estimates. -/
theorem angularHeatAdjusted_congr_initial_extension
    {J D₁ a : ℝ} {f : ℝ → Space → ℝ} {F Uₐ Vₐ : Space → ℝ}
    (hUₐ : ContDiff ℝ ∞ Uₐ) (hVₐ : ContDiff ℝ ∞ Vₐ)
    (h : ∀ z : UnitSphere, Uₐ (z : Space) = Vₐ (z : Space)) :
    angularHeatAdjusted J D₁ a f F Uₐ = angularHeatAdjusted J D₁ a f F Vₐ := by
  have hLap (z : UnitSphere) :
      sphericalLaplaceAt Uₐ (z : Space) = sphericalLaplaceAt Vₐ (z : Space) := by
    rw [← sphereLaplacian_restrict hUₐ z, ← sphereLaplacian_restrict hVₐ z, funext h]
  have hcorrection := angularHeatTraceAdjustment_congr_on_sphere
    (r := 1 / (2 * J)) (b := D₁ ^ 2) (a := a)
    (F := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z)
    (G := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Vₐ z)
    (fun z => by rw [hLap z])
  funext x y
  simp only [angularHeatAdjusted, hcorrection]

/-- Every angular word of the adjusted solution admits a jointly smooth ambient
extension on the closed forward half-space. -/
theorem exists_contDiffOn_scaledSphereWord_angularHeatAdjusted_joint_extension
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ} {J D₁ a c : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hc : 0 < c) (hcb : c ≤ D₁ ^ 2)
    (hdec : HasScaledSphereSourceDecay J a c f) (w : List (Fin 3 × Fin 3)) :
    ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ x ≥ a, ∀ y : UnitSphere,
        G (x, y) = scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ x) y := by
  let g := fun t => scaledAngularWord J w (f t)
  let F₀ := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  have hg : ContDiff ℝ ∞ (uncurry g) := contDiff_uncurry_scaledAngularWord J w hf
  have hF₀ : ContDiff ℝ ∞ F₀ := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hdecg : HasScaledSphereSourceDecay J a c g := by
    intro v j
    obtain ⟨M, hM, hbound⟩ := hdec (v ++ w) j
    refine ⟨M, hM, fun t ht z => ?_⟩
    have hs : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
    rw [scaledSphereWord_restrict J v (contDiff_scaledAngularWord J w hs)]
    simpa only [g, scaledSphereWord_restrict J (v ++ w) hs, scaledAngularWord_append] using
      hbound t ht z
  obtain ⟨U, hU, hUeq⟩ := exists_contDiffOn_angularHeatInverse_joint_extension hg hJ ha hb hc hcb hdecg
  obtain ⟨V, hV, hVeq⟩ := exists_contDiffOn_angularHeatTraceAdjustment_joint_extension
    (r := 1 / (2 * J)) (a := a) (contDiff_scaledAngularWord J w hF₀) (zero_lt_one.trans_le hb)
  refine ⟨fun p => U p + V p, hU.add hV, fun x hx y => ?_⟩
  change U (x, y) + V (x, y) = _
  rw [hUeq x hx y, hVeq x hx y, scaledSphereWord_angularHeatAdjusted hf hF hUₐ hJ ha hb hx
    (hdec.exists_heatSourceDecay hf hJ ha hc hcb) w]

/-- Lemma 3.8 at the scales of the paper: a single adjusted solution satisfies the heat equation,
admits a jointly smooth ambient extension up to the initial time, and satisfies the trace and
forward bounds. The value costs a factor `D₁ ^ 2`, which is `d₁ ^ 4` in the paper. The normalized
Laplacian and all positive orders of time differentiation have no such factor. All constants precede
the geometric parameters and the source and target data. -/
theorem exists_angularHeatAdjusted_heat_estimates :
    ∃ Ctrace : ℝ, 0 < Ctrace ∧
      ∃ Cforward : ℕ → ℝ, (∀ j, 0 ≤ Cforward j) ∧
      ∃ Ctime : ℕ → ℕ → ℝ, (∀ k j, 0 ≤ Ctime k j) ∧
      ∀ {ε J r : ℝ}, 0 < ε → ε ≤ 1 →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
          AngularPacketGeometry (D / J) r p S →
          ∀ {f : ℝ → Space → ℝ} {F : Space → ℝ},
            ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → HasScaledSphereSourceDecay J a 1 f →
            (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
            ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
              (∀ z : UnitSphere, Uₐ (z : Space) =
                angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) ∧
              let H := angularHeatAdjusted J D₁ a f F Uₐ
              (∀ Vₐ : Space → ℝ, ContDiff ℝ ∞ Vₐ →
                (∀ z : UnitSphere, Vₐ (z : Space) =
                  angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) →
                angularHeatAdjusted J D₁ a f F Vₐ = H) ∧
              (∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
                ∀ x ≥ a, ∀ y : UnitSphere, G (x, y) = H x y) ∧
              (∀ x ≥ a, ∀ y : UnitSphere,
                HasDerivWithinAt (fun t => H t y)
                  (f x (y : Space) + (1 / (2 * J)) ^ 2 * sphereLaplacian (H x) y) (Ici a) x) ∧
              (∀ x ≥ a, HasScaledSphereWordRotation J (H x)) ∧
              (∀ (w : List (Fin 3 × Fin 3)) (y : UnitSphere),
                ContDiffOn ℝ ∞ (fun t => scaledSphereWord J w (H t) y) (Ici a)) ∧
              (∀ (w : List (Fin 3 × Fin 3)) {M : ℝ}, 0 ≤ M →
                (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ z : UnitSphere,
                  |scaledSphereWord J v (fun y => F (y : Space)) z| ≤ M) →
                (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 4 → ∀ t ≥ a, ∀ z : UnitSphere,
                  |scaledSphereWord J v (fun y => f t (y : Space)) z| ≤ M * ((1 + t) ^ 2)⁻¹) →
                ∀ y : UnitSphere,
                  let E := fun t => scaledSphereWord J w
                    (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y
                  |E a| ≤ Ctrace * M * ε ^ (1 / 256 : ℝ) ∧
                  |E 1| ≤ Ctrace * M * ε ^ (1 / 256 : ℝ)) ∧
              (∀ (j : ℕ) (w : List (Fin 3 × Fin 3)) {M : ℝ}, 0 ≤ M →
                (∀ z : UnitSphere, |scaledSphereWord J w (fun y => F (y : Space)) z| ≤ M) →
                (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ t ≥ a, ∀ z : UnitSphere,
                  |scaledSphereWord J v (fun y => f t (y : Space)) z| ≤
                    M * ((1 + t) ^ (j + 2))⁻¹) →
                ∀ x ≥ a, ∀ y : UnitSphere,
                  |scaledSphereWord J w (H x) y| ≤
                    Cforward j * (D₁ ^ 2) * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ ∧
                  |scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian (H x) z) y| ≤
                    Cforward j * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ ∧
                  |derivWithin (fun t => scaledSphereWord J w (H t) y) (Ici a) x| ≤
                    Cforward j * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹) ∧
              ∀ (k j : ℕ) (w : List (Fin 3 × Fin 3)) {M : ℝ},
                (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * k → ∀ z : UnitSphere,
                  |scaledSphereWord J v (fun y => F (y : Space)) z| ≤ M) →
                (∀ m ≤ k + 1, ∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * (k + 1) →
                  ∀ t ≥ a, ∀ z : UnitSphere,
                    |iteratedDerivWithin m
                      (fun s => scaledSphereWord J v (fun y => f s (y : Space)) z) (Ici a) t| ≤
                      M * ((1 + t) ^ (j + 2))⁻¹) →
                ∀ x ≥ a, ∀ y : UnitSphere,
                  |iteratedDerivWithin (k + 1) (fun t => scaledSphereWord J w (H t) y) (Ici a) x| ≤
                    Ctime k j * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
  obtain ⟨Ctrace, hCtrace, Cforward, hCforward, hest⟩ :=
    exists_angularHeatAdjusted_trace_bound_and_word_decay
  choose Ctime hCtime htime using
    exists_abs_iteratedDerivWithin_succ_scaledSphereWord_angularHeatAdjusted_le
  refine ⟨Ctrace, hCtrace, Cforward, hCforward, Ctime, hCtime, ?_⟩
  intro ε J r hε hε₁ D D₁ a hD₁ hJ n hn p S hgeom f F hf hF hdec hmean
  obtain ⟨Uₐ, hUₐ, hext, hsolve, hrot, htrace, hforward⟩ :=
    hest hε hε₁ hD₁ hJ hn hgeom hf hF hdec hmean
  obtain ⟨hD, _, ha, ha₁, hb⟩ := trace_scales_bounds hε hε₁
  have hD' : 1 ≤ D := hD
  have hJpos : 0 < J := by linarith only [hD', hD₁, hJ]
  have htarget (v : List (Fin 3 × Fin 3)) (z : UnitSphere) :=
    congrFun (scaledSphereWord_restrict J v hF) z
  have hsource (t : ℝ) (v : List (Fin 3 × Fin 3)) (z : UnitSphere) :=
    congrFun (scaledSphereWord_restrict J v (show ContDiff ℝ ∞ (f t) from
      hf.comp (contDiff_const.prodMk contDiff_id))) z
  refine ⟨Uₐ, hUₐ, hext, ?_,
    exists_contDiffOn_angularHeatAdjusted_joint_extension hf hF hUₐ hJpos ha hb
      zero_lt_one hb hdec, hsolve, hrot, ?_, htrace, ?_, ?_⟩
  · intro Vₐ hVₐ hVe
    exact angularHeatAdjusted_congr_initial_extension hVₐ hUₐ
      (fun z => (hVe z).trans (hext z).symm)
  · intro w y
    obtain ⟨G, hG, heq⟩ := exists_contDiffOn_scaledSphereWord_angularHeatAdjusted_joint_extension
      hf hF hUₐ hJpos ha hb zero_lt_one hb hdec w
    exact (hG.comp (contDiff_id.prodMk (contDiff_const (c := (y : Space)))).contDiffOn
      (fun t ht => ⟨ht, mem_univ (y : Space)⟩)).congr (fun t ht => (heq t ht y).symm)
  · intro j w M hM hFbound hfbound x hx y
    obtain ⟨hvalue, hlap, d, hd, hdBound⟩ := hforward j w hM
      (fun z => by rw [← htarget w z]; exact hFbound z)
      (fun v hv t ht z => by rw [← hsource t v z]; exact hfbound v hv t ht z) x hx y
    exact ⟨hvalue, hlap, by rw [hd.derivWithin ((uniqueDiffOn_Ici a) x hx)]; exact hdBound⟩
  · intro k j w M hFbound hfbound x hx y
    exact htime k j hf hF hUₐ hJpos ha ha₁ hb hdec hext w
      (fun v hv z => by rw [← htarget v z]; exact hFbound v hv z) hfbound x hx y

end NLW
