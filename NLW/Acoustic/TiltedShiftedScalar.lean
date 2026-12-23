module

public import NLW.Acoustic.OutwardFoliationScalar
public import NLW.Acoustic.TiltedShiftedSpacelike
import all NLW.Acoustic.OutwardFoliationForward

/-! # The forward problem on the levels of a time function

Section 6.2, (6.6), and Lemma 6.5. A second order equation with periodic coefficients is solved
outward from the level `τ = a₀` with zero data, when the levels of `τ` are spacelike for its
principal part. The straightening map turns the levels into round spheres, on which
`exists_outwardFoliation_scalar` applies to the principal matrix `DΦ a DΦᵀ`. The loss of derivatives
is the same number five as on spheres, because `τ` is smooth.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

namespace TiltedRadii

variable {τ : Slow → ℝ} {r₀ ρ₀ S' S σ a₀ a' : ℝ}

/-- The initial level lies below one: it is below the value of `τ` on a round
sphere of radius less than one. -/
theorem level_lt_one (H : TiltedRadii τ r₀ ρ₀ S' S σ a₀ a') : a₀ < 1 := by
  let T : ℝ := max S' σ
  have hT1 : T < 1 := max_lt (H.radii.2.2.2.1.trans H.radii.2.2.2.2.1) H.radii.2.2.2.2.2.2
  have hT0 : 0 < T := H.radii.2.2.2.2.2.1.trans_le (le_max_right _ _)
  let x : Slow := ((0, 0), T • EuclideanSpace.single 0 1)
  have hx : ‖x.2‖ = T := by
    change ‖T • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = T
    simp [norm_smul, abs_of_pos hT0]
  have h := H.outside x (by rw [hx]; exact le_max_left _ _)
  rw [H.sphere x (by rw [hx]; exact le_max_right _ _), hx] at h
  exact (H.levels.2.trans h).trans (pow_lt_one₀ hT0.le hT1 two_ne_zero)

/-- The open set carried by the inverse map into a given open set. -/
private theorem isOpen_preimage_inverse (H : TiltedRadii τ r₀ ρ₀ S' S σ a₀ a') {b : ℝ}
    (hb0 : 0 < b) (hb : ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < b) {G : Set Slow} (hG : IsOpen G) :
    IsOpen {w : Slow | b < ‖w.2‖ ^ 2 ∧ tiltedShiftedInverse τ ρ₀ w ∈ G} := by
  have hc : ContinuousOn (tiltedShiftedInverse τ ρ₀) {w : Slow | b < ‖w.2‖ ^ 2} := fun w hw ↦
    (H.contDiffAt_inverse hb0 hb (le_of_lt hw)).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (isOpen_lt continuous_const (continuous_snd.norm.pow 2)) hG

/-- The points of the inverse image of a level region at most as large as the
target ball stay in the target ball. -/
private theorem inverse_mem_region (H : TiltedRadii τ r₀ ρ₀ S' S σ a₀ a') {b R : ℝ}
    (hb0 : 0 < b) (hba : b < a₀) (hb : ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < b) (hR : 1 ≤ R) {w : Slow}
    (hw₁ : √a₀ ≤ ‖w.2‖) (hw₂ : ‖w.2‖ ≤ R) :
    b < ‖w.2‖ ^ 2 ∧ a₀ ≤ τ (tiltedShiftedInverse τ ρ₀ w) ∧
      ‖(tiltedShiftedInverse τ ρ₀ w).2‖ ≤ R := by
  have ha : a₀ ≤ ‖w.2‖ ^ 2 := by
    rw [← Real.sq_sqrt H.levels.1.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hw₁ 2
  have hbw : b < ‖w.2‖ ^ 2 := hba.trans_le ha
  obtain ⟨-, hτ⟩ := H.inverse_spec hb0 hb hbw.le
  refine ⟨hbw, by rwa [hτ], ?_⟩
  by_contra h
  have h₁ := H.sq_lt_of_lt_norm (H.radii.2.2.2.2.2.2.le.trans hR) (not_le.mp h)
  rw [hτ] at h₁
  exact absurd (pow_le_pow_left₀ (norm_nonneg _) hw₂ 2) (not_le.mpr h₁)

/-- Pulling a spherical solution back by the straightening map gives a field
regular up to the same radius and vanishing below the initial level. -/
private theorem contDiffAt_comp_map (H : TiltedRadii τ r₀ ρ₀ S' S σ a₀ a') {t₁ : ℝ}
    (ht : 1 < t₁) {h : Slow → ℝ} {m : ℕ}
    (hreg : ContDiffOn ℝ m h {z | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁})
    (hzero : ∀ z : Slow, ‖z.2‖ ≤ √a₀ → h z = 0) {z : Slow} (hz : ‖z.2‖ < t₁) :
    ContDiffAt ℝ m (fun x ↦ h (tiltedShiftedMap τ x)) z := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  rcases lt_or_ge (τ z) a₀ with hlt | hge
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt H.smooth.continuous continuous_const).mem_nhds hlt] with x hx
    exact hzero _ ((norm_tiltedShiftedMap_le x).trans (Real.sqrt_le_sqrt (le_of_lt hx)))
  have hpos : 0 < τ z := H.levels.1.trans_le hge
  have hzρ : ρ₀ < ‖z.2‖ := lt_of_not_ge fun hle ↦ (H.inside z hle).not_ge hge
  have hz0 : z.2 ≠ 0 := norm_pos_iff.mp (hρ₀.trans hzρ)
  have hT : max σ ‖z.2‖ < t₁ := max_lt (H.radii.2.2.2.2.2.2.trans ht) hz
  have hle := H.le_sq_of_norm_le (T := max σ ‖z.2‖) (le_max_left _ _) hzρ.le (le_max_right _ _)
  have hn : ‖(tiltedShiftedMap τ z).2‖ < t₁ := by
    rw [norm_tiltedShiftedMap hz0]
    exact (Real.sqrt_le_iff.mpr ⟨(norm_nonneg _).trans (le_max_right _ _), hle⟩).trans_lt hT
  have hn0 : 0 < ‖(tiltedShiftedMap τ z).2‖ := by
    rw [norm_tiltedShiftedMap hz0]
    exact Real.sqrt_pos.mpr hpos
  have hopen : IsOpen {z : Slow | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁} :=
    (isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  exact (hreg.contDiffAt (hopen.mem_nhds ⟨hn0, hn⟩)).comp z
    ((contDiffAt_tiltedShiftedMap H.smooth hz0 hpos).of_le (by exact_mod_cast le_top))

/-- Section 6.2, (6.3), and Lemma 6.5. The forward problem with zero data on the level `τ = a₀` of a
time function with the geometry `TiltedRadii`. The coefficients are of class `C^k` on a periodic
open set `G` containing the region between the initial level and the target sphere. There the
principal part is symmetric and negative on `dτ`, and the energy form of `dτ` is positive. A source
vanishing below the initial level has a periodic solution vanishing there, with a loss of five
derivatives. The equation is asserted up to the target sphere, the regularity on a larger ball. -/
theorem exists_tiltedShifted_scalar (H : TiltedRadii τ r₀ ρ₀ S' S σ a₀ a') {rate : Angles}
    {a : Fin 4 → Fin 4 → Slow → ℝ} {b : Fin 4 → Slow → ℝ} {c g : Slow → ℝ} {R : ℝ} {k : ℕ}
    (hk : 7 ≤ k) (hR : 1 ≤ R) {G : Set Slow} (hG : IsOpen G)
    (hG₁ : Periodic (fun z ↦ z ∈ G) ((1, 0), 0)) (hG₂ : Periodic (fun z ↦ z ∈ G) ((0, 1), 0))
    (hGsub : ∀ z : Slow, a₀ ≤ τ z → ‖z.2‖ ≤ R → z ∈ G)
    (ha : ∀ i j, ∀ z ∈ G, ContDiffAt ℝ k (a i j) z) (hb : ∀ i, ∀ z ∈ G, ContDiffAt ℝ k (b i) z)
    (hc : ∀ z ∈ G, ContDiffAt ℝ k c z) (hg : ContDiff ℝ k g)
    (hper : ∀ d ∈ ({(1, 0), (0, 1)} : Set Angles), (∀ i j, Periodic (a i j) (d, 0)) ∧
      (∀ i, Periodic (b i) (d, 0)) ∧ Periodic c (d, 0) ∧ Periodic g (d, 0))
    (hsymm : ∀ z i j, a i j z = a j i z)
    (hn : ∀ z ∈ G, ∑ i, ∑ j, a i j z * outwardFoliationGradient rate τ z i *
      outwardFoliationGradient rate τ z j < 0)
    (hpos : ∀ z ∈ G, ∀ w : Fin 4 → ℝ, w ≠ 0 →
      0 < 2 * (∑ i, ∑ j, a i j z * outwardFoliationGradient rate τ z i * w j) ^ 2 -
        (∑ i, ∑ j, a i j z * outwardFoliationGradient rate τ z i *
          outwardFoliationGradient rate τ z j) * ∑ i, ∑ j, a i j z * w i * w j)
    (hsource : ∀ z, τ z < a₀ → g z = 0) :
    ∃ R' : ℝ, R < R' ∧ ∃ v : Slow → ℝ,
      (∀ m : ℕ, m + 5 ≤ k → ∀ z : Slow, ‖z.2‖ < R' → ContDiffAt ℝ m v z) ∧
      (∀ d ∈ ({(1, 0), (0, 1)} : Set Angles), Periodic v (d, 0)) ∧
      (∀ z, τ z < a₀ → v z = 0) ∧
      ∀ z : Slow, a₀ ≤ τ z → ‖z.2‖ ≤ R →
        (∑ i, ∑ j, a i j z * fderiv ℝ (fun x ↦ fderiv ℝ v x (outwardFoliationDirection rate j)) z
          (outwardFoliationDirection rate i)) +
            (∑ i, b i z * fderiv ℝ v z (outwardFoliationDirection rate i)) + c z * v z = g z := by
  have hρ₀ : 0 < ρ₀ := H.radii.1.trans H.radii.2.1
  have hσR : σ ≤ R := H.radii.2.2.2.2.2.2.le.trans hR
  obtain ⟨β, hβ0, hβa, hβ⟩ := H.exists_level
  have hτper : ∀ d ∈ ({(1, 0), (0, 1)} : Set Angles), Periodic τ (d, 0) := fun d hd ↦ by
    rcases hd with rfl | rfl
    exacts [H.periodic₁, H.periodic₂]
  set t₀ : ℝ := √a₀ with ht₀
  have ht₀0 : 0 < t₀ := Real.sqrt_pos.mpr H.levels.1
  have ht₀sq : t₀ ^ 2 = a₀ := Real.sq_sqrt H.levels.1.le
  have ht₀1 : t₀ < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact H.level_lt_one)
  let Ψ := tiltedShiftedInverse τ ρ₀
  let G' : Set Slow := {w | β < ‖w.2‖ ^ 2 ∧ Ψ w ∈ G}
  have hG'per {d : Angles} (hd : Periodic τ (d, 0)) (h : Periodic (fun z ↦ z ∈ G) (d, 0)) :
      Periodic (fun w ↦ w ∈ G') (d, 0) := fun w ↦ by
    have h₁ : (Ψ (w + (d, 0)) ∈ G) = (Ψ w ∈ G) := by
      rw [show Ψ (w + (d, 0)) = Ψ w + (d, 0) from tiltedShiftedInverse_add hd ρ₀ w]
      exact h (Ψ w)
    change (β < ‖(w + (d, 0)).2‖ ^ 2 ∧ Ψ (w + (d, 0)) ∈ G) = (β < ‖w.2‖ ^ 2 ∧ Ψ w ∈ G)
    rw [h₁, Prod.snd_add, add_zero]
  obtain ⟨r, R'', hr, hrt, hRR, hann⟩ := exists_outwardFoliation_annulus
    (G := G') (H.isOpen_preimage_inverse hβ0 hβ hG) (hG'per H.periodic₁ hG₁)
    (hG'per H.periodic₂ hG₂) ht₀0 (ht₀1.le.trans hR) fun w hw₁ hw₂ ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := H.inverse_mem_region hβ0 hβa hβ hR hw₁ hw₂
      exact ⟨h₁, hGsub _ h₂ h₃⟩
  obtain ⟨t₁, hRt, htR⟩ := exists_between hRR
  -- the point above a point of the annulus
  have hpt {w : Slow} (hw : w ∈ G') : (Ψ w).2 ≠ 0 ∧ 0 < τ (Ψ w) ∧ ρ₀ ≤ ‖(Ψ w).2‖ ∧
      tiltedShiftedMap τ (Ψ w) = w := by
    obtain ⟨h₁, h₂⟩ := H.inverse_spec hβ0 hβ hw.1.le
    refine ⟨norm_pos_iff.mp (hρ₀.trans h₁), ?_, h₁.le, H.map_inverse hβ0 hβ hw.1.le⟩
    change 0 < τ (tiltedShiftedInverse τ ρ₀ w)
    rw [h₂]
    exact hβ0.trans hw.1
  have hΨ {w : Slow} (hw : w ∈ G') : ContDiffAt ℝ k Ψ w :=
    (H.contDiffAt_inverse hβ0 hβ hw.1.le).of_le (by exact_mod_cast le_top)
  have hcoeff {w : Slow} (hw : w ∈ G') := contDiffAt_tiltedShifted_coefficients (rate := rate)
    H.smooth (hpt hw).1 (hpt hw).2.1 (fun i j ↦ ha i j _ hw.2) (fun i ↦ hb i _ hw.2)
  classical
  let g' : Slow → ℝ := fun w ↦ if β < ‖w.2‖ ^ 2 then g (Ψ w) else 0
  have hg' {w : Slow} (hw : w ∈ G') : ContDiffAt ℝ k g' w := by
    refine (hg.contDiffAt.comp w (hΨ hw)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_snd.norm.pow 2)).mem_nhds hw.1]
      with x hx
    exact ite_eq_left hx
  obtain ⟨h, hreg, hzero, hhper, heq⟩ := exists_outwardFoliation_scalar (rate := rate)
    (a := fun l m w ↦ tiltedShiftedPrincipal rate τ a l m (Ψ w))
    (b := fun m w ↦ tiltedShiftedDrift rate τ a b m (Ψ w)) (c := fun w ↦ c (Ψ w)) (g := g')
    hk hr hrt ((ht₀1.trans_le hR).trans hRt) htR
    (fun l m w hw ↦ (((hcoeff (hann w hw.1 hw.2)).1 l m).comp w
      (hΨ (hann w hw.1 hw.2))).contDiffWithinAt)
    (fun m w hw ↦ (((hcoeff (hann w hw.1 hw.2)).2 m).comp w
      (hΨ (hann w hw.1 hw.2))).contDiffWithinAt)
    (fun w hw ↦ ((hc _ (hann w hw.1 hw.2).2).comp w (hΨ (hann w hw.1 hw.2))).contDiffWithinAt)
    (fun w hw ↦ (hg' (hann w hw.1 hw.2)).contDiffWithinAt)
    (fun d hd ↦ by
      obtain ⟨p₁, p₂, p₃, p₄⟩ := hper d hd
      obtain ⟨q₁, q₂⟩ := periodic_tiltedShifted_coefficients (rate := rate) (hτper d hd) p₁ p₂
      have hΨd (w : Slow) : Ψ (w + (d, 0)) = Ψ w + (d, 0) :=
        tiltedShiftedInverse_add (hτper d hd) ρ₀ w
      exact ⟨fun l m w ↦ by simp only [hΨd, q₁ l m _], fun m w ↦ by simp only [hΨd, q₂ m _],
        fun w ↦ by simp only [hΨd, p₃ _],
        fun w ↦ by simp only [g', hΨd, p₄ _, Prod.snd_add, add_zero]⟩)
    (fun w l m ↦ tiltedShiftedPrincipal_symm (hsymm _) l m)
    (fun w hw₁ hw₂ ↦ by
      have hw := hann w hw₁ hw₂
      have h := tiltedShiftedPrincipal_normal_neg H.smooth (hpt hw).1 (hpt hw).2.1 (hn _ hw.2)
      rwa [(hpt hw).2.2.2] at h)
    (fun w hw₁ hw₂ q hq ↦ by
      have hw := hann w hw₁ hw₂
      have h := tiltedShiftedPrincipal_energy_pos H.smooth (hpt hw).1 (hpt hw).2.1
        (H.radial _ (hpt hw).2.2.1) (hpos _ hw.2) hq
      rwa [(hpt hw).2.2.2] at h)
    (fun w hw ↦ by
      by_cases h : β < ‖w.2‖ ^ 2
      · refine (ite_eq_left h).trans (H.source_eq_zero hg.continuous hsource ?_)
        rw [show τ (Ψ w) = ‖w.2‖ ^ 2 from (H.inverse_spec hβ0 hβ h.le).2, ← ht₀sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hw 2
      · exact ite_eq_right h)
  refine ⟨t₁, hRt, fun x ↦ h (tiltedShiftedMap τ x),
    fun m hm z hz ↦ H.contDiffAt_comp_map (hR.trans_lt hRt) (hreg m hm) hzero hz,
    fun d hd z ↦ ?_, fun z hz ↦ ?_, fun z hz₁ hz₂ ↦ ?_⟩
  · change h (tiltedShiftedMap τ (z + (d, 0))) = h (tiltedShiftedMap τ z)
    rw [tiltedShiftedMap_add (hτper d hd)]
    exact hhper d hd _
  · exact hzero _ ((norm_tiltedShiftedMap_le z).trans (Real.sqrt_le_sqrt hz.le))
  · have hτz : 0 < τ z := H.levels.1.trans_le hz₁
    have hzρ : ρ₀ < ‖z.2‖ := lt_of_not_ge fun hle ↦ (H.inside z hle).not_ge hz₁
    have hz0 : z.2 ≠ 0 := norm_pos_iff.mp (hρ₀.trans hzρ)
    have hΨΦ : Ψ (tiltedShiftedMap τ z) = z := H.inverse_map hzρ.le hτz
    have hnorm : ‖(tiltedShiftedMap τ z).2‖ = √(τ z) := norm_tiltedShiftedMap hz0
    have hw₁ : t₀ ≤ ‖(tiltedShiftedMap τ z).2‖ := by
      rw [hnorm]
      exact Real.sqrt_le_sqrt hz₁
    have hw₂ : ‖(tiltedShiftedMap τ z).2‖ < t₁ := by
      rw [hnorm]
      exact (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hR,
        H.le_sq_of_norm_le hσR hzρ.le hz₂⟩).trans_lt hRt
    have hopen : IsOpen {z : Slow | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁} :=
      (isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    have hh : ContDiffAt ℝ 2 h (tiltedShiftedMap τ z) :=
      (hreg 2 (by omega)).contDiffAt (hopen.mem_nhds ⟨ht₀0.trans_le hw₁, hw₂⟩)
    have hβw : β < ‖(tiltedShiftedMap τ z).2‖ ^ 2 := by
      rw [hnorm, Real.sq_sqrt hτz.le]
      exact hβa.trans_le hz₁
    rw [tiltedShifted_operator_comp H.smooth hz0 hτz hh a b c]
    have h' := heq _ hw₁ hw₂
    simp only [g', hΨΦ, ite_eq_left hβw] at h'
    exact h'

end TiltedRadii

end NLW
