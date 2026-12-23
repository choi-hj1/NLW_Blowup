module

public import NLW.Acoustic.ShiftedChartGluing

/-! # Polar transfer for the shifted acoustic inverse

The shifted null chart transfers radial-angular regularity to the punctured
similarity ball. A compatible Cartesian field supplies the germ at the axis.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => Angles × ℝ × Space

private theorem nullPlaneCoords_snd_lt_of_lt_radius {lam s t : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s) (hst : s < t) :
    (nullPlaneCoords lam 1 t).2 < (nullPlaneCoords lam 1 s).2 := by
  change (1 - t) / (lam * (1 + t)) < (1 - s) / (lam * (1 + s))
  have hds : 0 < lam * (1 + s) := mul_pos hlam (by linarith only [hs])
  have hdt : 0 < lam * (1 + t) := mul_pos hlam (by linarith only [hs, hst])
  apply (div_lt_div_iff₀ hdt hds).2
  calc
    (1 - t) * (lam * (1 + s)) <
        (1 - t) * (lam * (1 + s)) + 2 * lam * (t - s) :=
      lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) hlam) (sub_pos.mpr hst))
    _ = (1 - s) * (lam * (1 + t)) := by ring

/-- **Polar transfer for the shifted inverse** (Theorem 3(i)). Read the polar field in the shifted
null chart, with the clock translation and inverse scalar conjugation. If the readback agrees with a
`C^m` Cartesian field on a punctured neighborhood of the axis, assigning that field's axis values
gives a `C^m` field on the entire open ball. The polar regularity is within the radial interval
times the unit sphere. -/
theorem contDiffOn_shiftedOuterCartesian_of_axis_agreement
    {m : ℕ} {r R α L ε : ℝ} {Ω : Angles} {H d : ℝ → ℝ}
    {F : Outer → ℝ} {g : Slow → ℝ}
    (hαL : 0 < α * L) (hr : 0 < r)
    (hg : ContDiffOn ℝ m g (univ ×ˢ ball (0 : Space) r))
    (hmatch : ∀ z : Slow, z.2 ∈ ball (0 : Space) r → z.2 ≠ 0 →
      shiftedOuterCartesian α L ε Ω H d F z = g z) :
    let J := Ioo (nullPlaneCoords (α * L) 1 R).2 (nullPlaneCoords (α * L) 1 0).2
    ContDiffOn ℝ m H J →
    ContDiffOn ℝ m d J →
    (∀ k ∈ J, d k ≠ 0) →
    ContDiffOn ℝ m F (univ ×ˢ (J ×ˢ sphere (0 : Space) 1)) →
    ContDiffOn ℝ m
      (fun z : Slow ↦ if z.2 = 0 then g z else shiftedOuterCartesian α L ε Ω H d F z)
      (univ ×ˢ ball (0 : Space) R) := by
  intro J hH hd hd₀ hF
  let U : Set Slow := univ ×ˢ (ball (0 : Space) R \ {0})
  have hU : IsOpen U := isOpen_univ.prod (isOpen_ball.sdiff isClosed_singleton)
  let C : Slow → Outer := shiftedCartesianNullChart α L
  let T : Slow → Outer := fun p ↦ ((C p).1 + (H (C p).2.1 / ε) • Ω, (C p).2)
  have nonzero (p : Slow) (hp : p ∈ U) : p.2 ≠ 0 :=
    fun h ↦ hp.2.2 (mem_singleton_iff.mpr h)
  have hJ (p : Slow) (hp : p ∈ U) : (C p).2.1 ∈ J := by
    have hpR : ‖p.2‖ < R := mem_ball_zero_iff.mp hp.2.1
    exact ⟨nullPlaneCoords_snd_lt_of_lt_radius hαL (norm_nonneg _) hpR,
      nullPlaneCoords_snd_lt_of_lt_radius hαL le_rfl (norm_pos_iff.mpr (nonzero p hp))⟩
  have hT : MapsTo T U (univ ×ˢ (J ×ˢ sphere (0 : Space) 1)) := by
    intro p hp
    exact ⟨mem_univ _, hJ p hp, mem_sphere_zero_iff_norm.mpr (norm_sphereNormalize p.2)⟩
  have hOuter : ContDiffOn ℝ m (shiftedOuterCartesian α L ε Ω H d F) U := by
    intro p hp
    have hC : ContDiffAt ℝ m C p :=
      contDiffAt_shiftedCartesianNullChart (by simp) hαL.ne' (nonzero p hp)
    have hk : ContDiffAt ℝ m (fun z : Slow ↦ (C z).2.1) p := hC.snd.fst
    have hnear : J ∈ 𝓝 (C p).2.1 := isOpen_Ioo.mem_nhds (hJ p hp)
    have hH' := (hH.contDiffAt hnear).fun_comp p hk
    have hd' := (hd.contDiffAt hnear).fun_comp p hk
    have hT' : ContDiffAt ℝ m T p :=
      (hC.fst.add ((hH'.div_const ε).smul contDiffAt_const)).prodMk hC.snd
    have hread : ContDiffWithinAt ℝ m (F ∘ T) U p :=
      (hF (T p) (hT hp)).comp p hT'.contDiffWithinAt hT
    change ContDiffWithinAt ℝ m (fun z ↦ (d (C z).2.1)⁻¹ * (F ∘ T) z) U p
    exact (hd'.inv (hd₀ _ (hJ p hp))).contDiffWithinAt.mul hread
  let u : Slow → ℝ := fun z ↦
    if z.2 = 0 then g z else shiftedOuterCartesian α L ε Ω H d F z
  change ContDiffOn ℝ m u (univ ×ˢ ball (0 : Space) R)
  intro p hp
  by_cases hp₀ : p.2 = 0
  · have hV : IsOpen ((univ : Set Angles) ×ˢ ball (0 : Space) r) :=
      isOpen_univ.prod isOpen_ball
    have hpV : p ∈ (univ : Set Angles) ×ˢ ball (0 : Space) r :=
      ⟨mem_univ _, mem_ball_zero_iff.mpr (by simpa only [hp₀, norm_zero] using hr)⟩
    have he : u =ᶠ[𝓝 p] g := by
      filter_upwards [hV.mem_nhds hpV] with z hz
      by_cases hz₀ : z.2 = 0
      · simp only [u, if_pos hz₀]
      · simpa only [u, if_neg hz₀] using hmatch z hz.2 hz₀
    exact ((hg.contDiffAt (hV.mem_nhds hpV)).congr_of_eventuallyEq he).contDiffWithinAt
  · have hpU : p ∈ U :=
      ⟨mem_univ _, hp.2, fun h ↦ hp₀ (mem_singleton_iff.mp h)⟩
    have he : u =ᶠ[𝓝 p] shiftedOuterCartesian α L ε Ω H d F := by
      filter_upwards [hU.mem_nhds hpU] with z hz
      simp only [u, if_neg (nonzero z hz)]
    exact ((hOuter.contDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq he).contDiffWithinAt

end NLW
