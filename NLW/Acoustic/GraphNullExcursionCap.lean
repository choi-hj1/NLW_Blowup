module

public import NLW.Acoustic.GraphSignedNullArc
public import NLW.Scalar.LightOuterEstimate
public import NLW.Scalar.LightLine
public import NLW.Scalar.PacketLargeMomentum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Magnitude bounds during physical null excursions -/

public section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace NLW

/-- The radial deficit is nondecreasing on a unit-speed light line, including
at times when the line goes through the axis. -/
theorem monotone_lightLine_deficit {x e : Space} (he : ‖e‖ = 1) :
    Monotone (fun T ↦ T - ‖lightLine x e T‖) := by
  intro S T hST
  have hline : lightLine x e T = lightLine x e S + (T - S) • e := by
    rw [lightLine, lightLine, sub_smul, add_assoc, add_sub_cancel]
  have h := norm_add_le (lightLine x e S) ((T - S) • e)
  rw [← hline, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hST),
    he, mul_one] at h
  linarith only [h]

/-- The backward integral of the radial deficit derivative is at least the
elapsed time times the angular factor at the later endpoint. The supporting
inequality for the norm also gives this estimate when the earlier endpoint
is on the axis. -/
theorem lightLine_deficit_sub_ge {x e : Space} {S T : ℝ}
    (hx : lightLine x e T ≠ 0) :
    (T - S) * lightLineZ x e T ≤
      (T - ‖lightLine x e T‖) - (S - ‖lightLine x e S‖) := by
  have h := inner_sub_radialDirection_le hx (lightLine x e S)
  have hline : lightLine x e S - lightLine x e T = (S - T) • e := by
    rw [lightLine, lightLine, add_sub_add_left_eq_sub, sub_smul]
  rw [hline, real_inner_smul_left] at h
  unfold lightLineZ
  linarith only [h]

private theorem light_excursion_radius_le {lam T r : ℝ} (hlam : 0 < lam) (hlam₁ : lam < 1)
    (hT : 0 < T) (hr : 0 ≤ r)
    (hκ : -(1 / 8) ≤ (nullPlaneCoords lam T r).2) : r ≤ 2 * T := by
  have hden := mul_pos hlam (add_pos_of_pos_of_nonneg hT hr)
  change -(1 / 8) ≤ (T - r) / (lam * (T + r)) at hκ
  have h := (le_div_iff₀ hden).mp hκ
  have hmul := mul_le_mul_of_nonneg_right hlam₁.le (add_nonneg hT.le hr)
  nlinarith only [h, hmul, hT]

/-- On the backward part of a sufficiently oblique light line, remaining
inside the ball forces the radial coordinate to stay below its starting
value and forces the time to stay within a relative distance `4 * α`. -/
theorem lightLine_backward_slab_bounds {x e : Space} {α L S T : ℝ}
    (hα : 0 < α) (hα₈ : α ≤ 1 / 8) (hL : 0 < L) (hlam₁ : α * L < 1)
    (he : ‖e‖ = 1) (hS : 0 < S) (hST : S ≤ T) (hx : lightLine x e T ≠ 0)
    (hwall : -(1 / 8) ≤ (nullPlaneCoords (α * L) S ‖lightLine x e S‖).2)
    (hwall₀ : -(1 / 8) ≤ (nullPlaneCoords (α * L) T ‖lightLine x e T‖).2)
    (hz : L * (1 + max (nullPlaneCoords (α * L) T ‖lightLine x e T‖).2 0) ≤
      lightLineZ x e T) :
    (nullPlaneCoords (α * L) S ‖lightLine x e S‖).2 ≤
      (nullPlaneCoords (α * L) T ‖lightLine x e T‖).2 ∧
    T - S ≤ 4 * α * T := by
  let r := fun s ↦ ‖lightLine x e s‖
  let q := fun s ↦ s + r s
  let κ := fun s ↦ (nullPlaneCoords (α * L) s (r s)).2
  let z := lightLineZ x e T
  have hT : 0 < T := hS.trans_le hST
  have hlam := mul_pos hα hL
  have hqS : 0 < q S := add_pos_of_pos_of_nonneg hS (norm_nonneg _)
  have hqT : 0 < q T := add_pos_of_pos_of_nonneg hT (norm_nonneg _)
  have hqS' : q S ≤ 3 * T := by
    have h := light_excursion_radius_le hlam hlam₁ hS (norm_nonneg _) hwall
    dsimp only [q, r]
    linarith only [h, hST]
  have hqT' : q T ≤ 3 * T := by
    have h := light_excursion_radius_le hlam hlam₁ hT (norm_nonneg _) hwall₀
    dsimp only [q, r]
    linarith only [h]
  have hdef (s : ℝ) (hs : 0 < q s) : κ s * (α * L * q s) = s - r s :=
    (div_mul_cancel₀ _ (mul_pos hlam hs).ne')
  have hstep : (T - S) * z ≤ (T - r T) - (S - r S) :=
    lightLine_deficit_sub_ge hx
  have hqstep : 0 ≤ q T - q S ∧ q T - q S ≤ 2 * (T - S) := by
    have h₁ := monotone_lightLine_deficit (x := x) he hST
    have hline : lightLine x e S = lightLine x e T + (S - T) • e := by
      rw [lightLine, lightLine, sub_smul, add_assoc, add_comm (T • e),
        sub_add_cancel]
    have h₂ := norm_add_le (lightLine x e T) ((S - T) • e)
    rw [← hline, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hST),
      he, mul_one] at h₂
    change S - r S ≤ T - r T at h₁
    change r S ≤ r T + -(S - T) at h₂
    dsimp only [q]
    constructor <;> linarith only [h₁, h₂]
  change L * (1 + max (κ T) 0) ≤ z at hz
  have hmax : 0 ≤ max (κ T) 0 := le_max_right _ _
  have hz₀ : 0 ≤ z := (mul_nonneg hL.le (by linarith only [hmax])).trans hz
  have hκmul : α * L * κ T * (q T - q S) ≤ (T - S) * z := by
    by_cases hκ : 0 ≤ κ T
    · have hscale : 2 * (α * L * κ T) ≤ z := by
        have hm := mul_le_mul_of_nonneg_right
          (show 2 * α ≤ 1 by linarith only [hα₈]) (mul_nonneg hL.le hκ)
        rw [max_eq_left hκ] at hz
        nlinarith only [hm, hz, hL]
      calc
        _ ≤ (α * L * κ T) * (2 * (T - S)) :=
          mul_le_mul_of_nonneg_left hqstep.2 (mul_nonneg hlam.le hκ)
        _ = (T - S) * (2 * (α * L * κ T)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscale (sub_nonneg.mpr hST)
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hlam.le (le_of_not_ge hκ)) hqstep.1).trans
          (mul_nonneg (sub_nonneg.mpr hST) hz₀)
  constructor
  · apply (mul_le_mul_iff_right₀ (mul_pos hlam hqS)).mp
    linarith only [hdef S hqS, hdef T hqT, hstep, hκmul]
  · have hlow := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hST)
    have hhigh : κ T * (α * L * q T) ≤ max (κ T) 0 * (α * L * (3 * T)) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hlam hqT).le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqT' hlam.le) hmax)
    change -(1 / 8) ≤ κ S at hwall
    have hbottom' : -(1 / 8) * (α * L * (3 * T)) ≤ κ S * (α * L * q S) := by
      have hh := mul_le_mul_of_nonneg_left hqS' hlam.le
      have hb := mul_le_mul_of_nonneg_right hwall (mul_pos hlam hqS).le
      linarith only [hh, hb]
    apply (mul_le_mul_iff_right₀ (mul_pos hL (by linarith only [hmax] :
      0 < 1 + max (κ T) 0))).mp
    linarith only [hdef S hqS, hdef T hqT, hstep, hlow, hhigh, hbottom',
      show 0 ≤ α * L * T from (mul_pos hlam hT).le,
      show 0 ≤ α * L * T * max (κ T) 0 from mul_nonneg (mul_pos hlam hT).le hmax]

/-- The forward deficit estimate propagates the starting radial scale through
any part of the spatial ball, with a numerical factor of three. -/
theorem lightLine_forward_radial_scale {x e : Space} {lam S T : ℝ}
    (hlam : 0 < lam) (hlam₁ : lam < 1) (he : ‖e‖ = 1)
    (hS : 0 < S) (hST : S ≤ T)
    (hwall : -(1 / 8) ≤ (nullPlaneCoords lam T ‖lightLine x e T‖).2) :
    S * (1 + max (nullPlaneCoords lam S ‖lightLine x e S‖).2 0) ≤
      3 * (T * (1 + max (nullPlaneCoords lam T ‖lightLine x e T‖).2 0)) := by
  let r := fun s ↦ ‖lightLine x e s‖
  let q := fun s ↦ s + r s
  let κ := fun s ↦ (nullPlaneCoords lam s (r s)).2
  have hT := hS.trans_le hST
  have hq (s : ℝ) (hs : 0 < s) : 0 < q s :=
    add_pos_of_pos_of_nonneg hs (norm_nonneg _)
  have hdef (s : ℝ) (hs : 0 < s) :
      max (κ s) 0 * (lam * q s) = max (s - r s) 0 := by
    rw [max_mul_of_nonneg _ _ (mul_pos hlam (hq s hs)).le, zero_mul]
    exact congrArg (fun t : ℝ ↦ max t 0)
      (div_mul_cancel₀ _ (mul_pos hlam (hq s hs)).ne')
  have h := max_le_max (monotone_lightLine_deficit (x := x) he hST) (le_refl (0 : ℝ))
  change max (S - r S) 0 ≤ max (T - r T) 0 at h
  rw [← hdef S hS, ← hdef T hT] at h
  have hqT : q T ≤ 3 * T := by
    have hr := light_excursion_radius_le hlam hlam₁ hT (norm_nonneg _) hwall
    dsimp only [q, r]
    linarith only [hr]
  have hqS : S ≤ q S := le_add_of_nonneg_right (norm_nonneg (lightLine x e S))
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hqS hlam.le)
    (le_max_right (κ S) 0)
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqT hlam.le)
    (le_max_right (κ T) 0)
  have hh := (mul_le_mul_iff_left₀ hlam).mp (show
      (S * max (κ S) 0) * lam ≤ (3 * T * max (κ T) 0) * lam by
    linarith only [h, hl, hu])
  change S * (1 + max (κ S) 0) ≤ 3 * (T * (1 + max (κ T) 0))
  linarith only [hh, hST, hT]


/-- The core bound follows from the upper bound on the largest null derivative.
The radial estimate and the perturbation estimate can be inserted separately
before applying this reciprocal bound. -/
theorem core_light_magnitude_lower {T L K B N δ a b : ℝ} {e g : Space}
    (hT : 0 < T) (hL : 0 < L) (hK : 0 < K) (hB : 0 < B)
    (hN : 0 < N) (he : ‖e‖ = 1) (hb : ‖g‖ < b)
    (hcore : b + ‖g‖ ≤ B / (T * L * K)) :
    Real.exp (-δ * a) * N * (T * L * K / B) ≤ highLightMagnitude δ a N b e g := by
  have hp : 0 < b + ‖g‖ := by linarith only [hb, norm_nonneg g]
  have ht := mul_pos (mul_pos hT hL) hK
  have h : T * L * K / B ≤ 1 / (b + ‖g‖) := by
    apply (div_le_div_iff₀ hB hp).mpr
    rw [one_mul, mul_comm]
    exact (le_div_iff₀ ht).mp hcore
  exact mul_le_mul_of_nonneg_left
    (h.trans (high_light_quotient_reciprocal_bounds he hb).1)
    (mul_nonneg (Real.exp_pos _).le hN.le)

private theorem null_excursion_halfline {k : ℝ → ℝ} {M s m : ℝ} {H : Set ℝ}
    (hk : Continuous k) (hm : M < m) (hH : IsPreconnected H)
    (hs : s ∈ H) (hks : m < k s)
    (hlower : ∀ t ∈ H ∩ connectedComponentIn {t | M < k t} s, m < k t) :
    H ⊆ connectedComponentIn {t | M < k t} s := by
  let V := {t | M < k t}
  let I := connectedComponentIn V s
  let U := I ∩ {t | m < k t}
  have hV : IsOpen V := isOpen_lt continuous_const hk
  have hI : IsOpen I := hV.connectedComponentIn
  have hsV : s ∈ V := hm.trans hks
  have hsI : s ∈ I := mem_connectedComponentIn hsV
  have hU : IsOpen U := hI.inter (isOpen_lt continuous_const hk)
  have hclosure : closure U ⊆ {t | m ≤ k t} :=
    closure_minimal (fun t ht ↦ show m ≤ k t from (show m < k t from ht.2).le) (isClosed_le continuous_const hk)
  have hsub : closure U ∩ H ⊆ U := by
    intro t ht
    have htV : t ∈ V := hm.trans_le (hclosure ht.1)
    have hclI : t ∈ closure I := closure_mono inter_subset_left ht.1
    have htI : t ∈ I := by
      have hpre : Subtype.val ⁻¹' I = connectedComponent (⟨s, hsV⟩ : V) := by
        rw [show I = connectedComponentIn V s from rfl, connectedComponentIn_eq_image hsV]
        exact Set.preimage_image_eq _ Subtype.val_injective
      have hmem : (⟨t, htV⟩ : V) ∈ closure (Subtype.val ⁻¹' I) := by
        rw [closure_subtype, hpre, ← connectedComponentIn_eq_image hsV]
        exact hclI
      rw [hpre, isClosed_connectedComponent.closure_eq] at hmem
      have hmem' : (⟨t, htV⟩ : V) ∈ Subtype.val ⁻¹' I := hpre.symm ▸ hmem
      exact hmem'
    exact ⟨htI, hlower t ⟨ht.2, htI⟩⟩
  exact (hH.subset_of_closure_inter_subset hU ⟨s, hs, hsI, hks⟩ hsub).trans inter_subset_left

private theorem null_excursion_exp_ratio {S T aS aT B δ : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hST : T / 2 ≤ S)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hSclock : |aS + Real.log S| ≤ B) (hTclock : |aT + Real.log T| ≤ B) :
    Real.exp (-(2 * B + 1)) * Real.exp (-δ * aT) ≤ Real.exp (-δ * aS) := by
  have hlog : Real.log T - Real.log S ≤ 1 := by
    rw [← Real.log_div hT.ne' hS.ne']
    have h₂ : T / S ≤ 2 := (div_le_iff₀ hS).mpr (by linarith only [hST])
    exact (Real.log_le_log (div_pos hT hS) h₂).trans (by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith only [h])
  have hdiff : aS - aT ≤ 2 * B + 1 := by
    linarith only [(abs_le.mp hSclock).2, (abs_le.mp hTclock).1, hlog]
  have h := (mul_le_mul_of_nonneg_left hdiff hδ).trans
    (mul_le_of_le_one_left (show 0 ≤ 2 * B + 1 by linarith only [hB]) hδ₁)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [h]


private theorem lightLine_ne_zero_of_outer_coordinate {x e : Space} {lam K T : ℝ}
    (hlam : 0 < lam) (hsmall : lam * K < 1) (hT : 0 < T)
    (hκ : (nullPlaneCoords lam T ‖lightLine x e T‖).2 ≤ K) :
    lightLine x e T ≠ 0 := by
  intro hx
  rw [hx, norm_zero] at hκ
  change (T - 0) / (lam * (T + 0)) ≤ K at hκ
  rw [add_zero, sub_zero] at hκ
  have h := (div_le_iff₀ (mul_pos hlam hT)).mp hκ
  have hh := mul_lt_mul_of_pos_right hsmall hT
  linarith only [h, hh]

/-- A complete excursion on a physical null line has a numerical magnitude cap
on the outer slab. The pointwise inputs are the outer null-gradient comparison,
the core extremal null-gradient estimate in magnitude units, and the graph
clock. The bound is uniform in the global magnitude bound and in the slab width. -/
theorem null_excursion_cap_of_line
    {k T a : ℝ → ℝ} {x e : Space} {s σ α L A K δ B D N M : ℝ}
    (hk : Continuous k) (hkbd : BddAbove (range k))
    (hσ : σ = 1 ∨ σ = -1) (he : ‖e‖ = 1)
    (hα : 0 < α) (hα₈ : α ≤ 1 / 8) (hL : 0 < L) (hlam : α * L < 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hN : 0 < N) (hM : 0 < M) (hA : 2 ≤ A) (hK : 1 + A < K)
    (hsmall : α * L * K < 1)
    (hslab : (nullPlaneCoords (α * L) (T s) ‖lightLine x e (T s)‖).2 ≤ A)
    (hclock : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      0 < T t ∧ |a t + Real.log (T t)| ≤ B ∧
      a t = a s - σ * (t - s) ∧
      (T t ≤ T s ↔ σ * (t - s) ≤ 0) ∧ (T s ≤ T t ↔ 0 ≤ σ * (t - s)))
    (hwall : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      -(1 / 8) ≤ (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2)
    (houter : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      let κ := (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2
      let z := lightLineZ x e (T t)
      let w := Real.exp (-δ * a t) * N * T t
      κ ≤ K →
      w * (z + L * (1 + max κ 0)) ≤ D * k t ∧
      k t ≤ D * (w * (z + L * (1 + max κ 0))))
    (hcore : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      K < (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2 →
      (Real.exp (-δ * a t) * N * T t) * (L * K) ≤ D * k t) :
    k s ≤ (12 * D ^ 2 * Real.exp (2 * B + 1)) * M := by
  let I := connectedComponentIn {t | M < k t} s
  let κ := fun t ↦ (nullPlaneCoords (α * L) (T t) ‖lightLine x e (T t)‖).2
  let u := fun t ↦ 1 + max (κ t) 0
  let z := fun t ↦ lightLineZ x e (T t)
  let w := fun t ↦ Real.exp (-δ * a t) * N * T t
  let E := Real.exp (2 * B + 1)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith only [hB])
  have hEpos : 0 < E := zero_lt_one.trans_le hE
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hDK : D ≤ D ^ 2 := by nlinarith only [mul_nonneg hDpos.le (sub_nonneg.mpr hD)]
  have hcap : 1 ≤ 12 * D ^ 2 * E := by
    nlinarith only [hDK, hD, mul_le_mul_of_nonneg_left hE (sq_nonneg D)]
  by_contra! hbig
  have hm : M < k s := (le_mul_of_one_le_left hM.le hcap).trans_lt hbig
  have hs : s ∈ I := mem_connectedComponentIn hm
  have hTs := (hclock s hs).1
  have hκK : κ s ≤ K := hslab.trans (by linarith only [hK])
  have hxs := lightLine_ne_zero_of_outer_coordinate (mul_pos hα hL) hsmall hTs hκK
  have hsupper := (houter s hs hκK).2
  have hu (t : ℝ) : 1 ≤ u t := le_add_of_nonneg_right (le_max_right _ _)
  have huK : u s ≤ K := by
    change 1 + max (κ s) 0 ≤ K
    have h : max (κ s) 0 ≤ A := max_le hslab (by linarith only [hA])
    linarith only [h, hK]
  have hw (t : ℝ) (ht : t ∈ I) : 0 < w t :=
    mul_pos (mul_pos (Real.exp_pos _) hN) (hclock t ht).1
  have hbig' : 2 * M < k s := by
    have h12 : 12 ≤ 12 * D ^ 2 * E := by
      nlinarith only [hDK, hD, mul_le_mul_of_nonneg_left hE (sq_nonneg D)]
    exact (show 2 * M ≤ (12 * D ^ 2 * E) * M by nlinarith only [mul_le_mul_of_nonneg_right h12 hM.le, hM]).trans_lt hbig
  by_cases hz : L * u s ≤ z s
  · let H := {t | σ * (t - s) ≤ 0}
    have hH : IsPreconnected H := by
      rcases hσ with rfl | rfl
      · simpa only [H, one_mul, sub_nonpos, Ici, Iic] using (isPreconnected_Iic (a := s))
      · simpa only [H, neg_mul, one_mul, neg_nonpos, sub_nonneg, Ici, Iic] using
          (isPreconnected_Ici (a := s))
    have hback (t : ℝ) (ht : t ∈ H ∩ I) : T s / 2 ≤ T t ∧ 2 * M < k t := by
      obtain ⟨hTt, hct, _, horder, _⟩ := hclock t ht.2
      have hTts := horder.mpr ht.1
      obtain ⟨hκ, hrel⟩ := lightLine_backward_slab_bounds hα hα₈ hL hlam he hTt hTts hxs
        (hwall t ht.2) (hwall s hs) hz
      have hhalf : T s / 2 ≤ T t := by
        nlinarith only [hrel, mul_le_mul_of_nonneg_right hα₈ hTs.le]
      have hxt := lightLine_ne_zero_of_outer_coordinate (mul_pos hα hL) hsmall hTt
        (hκ.trans hκK)
      have hzts : z s ≤ z t := antitoneOn_lightLineZ x e hxt hxs hTts
      have hout := (houter t ht.2 (hκ.trans hκK)).1
      have hratio := null_excursion_exp_ratio hTt hTs hhalf hB hδ hδ₁ hct (hclock s hs).2.1
      have hexp : Real.exp (-(2 * B + 1)) = E⁻¹ := Real.exp_neg _
      rw [hexp] at hratio
      have hscale : w s ≤ (2 * E) * w t := by
        have hh : Real.exp (-δ * a s) ≤ E * Real.exp (-δ * a t) := by
          rw [inv_mul_le_iff₀ hEpos] at hratio
          exact hratio
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hh hN.le)
          (show T s ≤ 2 * T t by linarith only [hhalf]) hTs.le
          (mul_nonneg (mul_nonneg hEpos.le (Real.exp_pos _).le) hN.le)
        dsimp only [w]
        linarith only [hmul]
      have hzpos : 0 ≤ z s := (lightLineZ_mem_Icc he hxs).1
      have hzu : z s ≤ z t + L * u t :=
        hzts.trans (le_add_of_nonneg_right (mul_nonneg hL.le ((by norm_num : (0:ℝ) ≤ 1).trans (hu t))))
      have hcomp : k s ≤ (4 * D ^ 2 * E) * k t := calc
        k s ≤ D * (w s * (z s + L * u s)) := hsupper
        _ ≤ D * (w s * (2 * z s)) := by
          gcongr
          linarith only [hz]
        _ ≤ D * (((2 * E) * w t) * (2 * (z t + L * u t))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hscale (mul_le_mul_of_nonneg_left hzu (by norm_num))
              (mul_nonneg (by norm_num) hzpos)
              (mul_nonneg (mul_nonneg (by norm_num) hEpos.le) (hw t ht.2).le)) hDpos.le
        _ = (4 * D * E) * (w t * (z t + L * u t)) := by ring
        _ ≤ (4 * D * E) * (D * k t) :=
          mul_le_mul_of_nonneg_left hout (by positivity)
        _ = _ := by ring
      refine ⟨hhalf, ?_⟩
      by_contra! hkt
      have := hcomp.trans (mul_le_mul_of_nonneg_left hkt (show 0 ≤ 4 * D ^ 2 * E by positivity))
      nlinarith only [this, hbig, mul_pos (mul_pos (sq_pos_of_pos hDpos) hEpos) hM]
    have hin := null_excursion_halfline hk (by linarith only [hM] : M < 2 * M)
      hH (by simp [H]) hbig' (fun t ht ↦ (hback t ht).2)
    let d := |B - a s - Real.log (T s / 2)| + 1
    let t := s - σ * d
    have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have htval : σ * (t - s) = -d := by
      dsimp only [t]
      linear_combination -d * hsq
    have htH : t ∈ H := by
      change σ * (t - s) ≤ 0
      rw [htval]
      dsimp only [d]
      linarith only [abs_nonneg (B - a s - Real.log (T s / 2))]
    have ht := hin htH
    have hlog := Real.log_le_log (by positivity : 0 < T s / 2) (hback t ⟨htH, ht⟩).1
    have hac := (hclock t ht).2.2.1
    rw [htval] at hac
    have hu := (abs_le.mp (hclock t ht).2.1).2
    dsimp only [d] at hac
    linarith only [hlog, hac, hu, le_abs_self (B - a s - Real.log (T s / 2))]
  · let H := {t | 0 ≤ σ * (t - s)}
    have hH : IsPreconnected H := by
      rcases hσ with rfl | rfl
      · simpa only [H, one_mul, sub_nonneg, Ici, Iic] using (isPreconnected_Ici (a := s))
      · simpa only [H, neg_mul, one_mul, neg_nonneg, sub_nonpos, Ici, Iic] using
          (isPreconnected_Iic (a := s))
    have hfwd (t : ℝ) (ht : t ∈ H ∩ I) :
        2 * M < k t ∧ Real.exp (-δ * a s) * N * L * T t ≤ D * k t := by
      obtain ⟨hTt, _, ha, _, horder⟩ := hclock t ht.2
      have hTst := horder.mpr ht.1
      have heqp : Real.exp (-δ * a s) * N ≤ Real.exp (-δ * a t) * N := by
        apply mul_le_mul_of_nonneg_right _ hN.le
        apply Real.exp_le_exp.mpr
        have hh : 0 ≤ σ * (t - s) := ht.1
        nlinarith only [mul_nonneg hδ hh, congrArg (fun b : ℝ ↦ δ * b) ha]
      have hinit : k s ≤ 2 * D * ((Real.exp (-δ * a s) * N) * (T s * (L * u s))) := by
        have hle : z s + L * u s ≤ 2 * (L * u s) := by linarith only [lt_of_not_ge hz]
        have hh := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hle (hw s hs).le) hDpos.le
        dsimp only [w] at hh hsupper
        linarith only [hsupper, hh]
      have houterScale (Q : ℝ) (hQ : L ≤ Q) (hinitScale : T s * (L * u s) ≤ 3 * (T t * Q))
          (hpoint : w t * Q ≤ D * k t) :
          2 * M < k t ∧ Real.exp (-δ * a s) * N * L * T t ≤ D * k t := by
        have hbase := mul_pos (Real.exp_pos (-δ * a s)) hN
        have hscale := mul_le_mul_of_nonneg_left hinitScale hbase.le
        have htime := mul_le_mul_of_nonneg_right heqp (mul_nonneg hTt.le (hL.le.trans hQ))
        have hsmallTime : Real.exp (-δ * a s) * N * L * T t ≤
            (Real.exp (-δ * a s) * N) * (T t * Q) := by
          have hh := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hQ hTt.le) hbase.le
          linarith only [hh]
        dsimp only [w] at hpoint
        have hmid : (Real.exp (-δ * a s) * N) * (T t * Q) ≤ D * k t := by
          linarith only [htime, hpoint]
        have hcomp : k s ≤ (6 * D ^ 2) * k t := by
          have hmul := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 2 * D by positivity)
          have hmul' := mul_le_mul_of_nonneg_left hmid (show 0 ≤ 6 * D by positivity)
          linarith only [hinit, hmul, hmul']
        refine ⟨?_, hsmallTime.trans hmid⟩
        by_contra! hkt
        have hh := hcomp.trans (mul_le_mul_of_nonneg_left hkt (show 0 ≤ 6 * D ^ 2 by positivity))
        have hh' := mul_le_mul_of_nonneg_left hE (show 0 ≤ 12 * D ^ 2 * M by positivity)
        nlinarith only [hh, hh', hbig]
      by_cases htK : κ t ≤ K
      · have hxt := lightLine_ne_zero_of_outer_coordinate (mul_pos hα hL) hsmall hTt htK
        have hzt : 0 ≤ z t := (lightLineZ_mem_Icc he hxt).1
        have hQ : L * u t ≤ z t + L * u t := le_add_of_nonneg_left hzt
        apply houterScale (z t + L * u t)
          ((le_mul_of_one_le_right hL.le (hu t)).trans hQ) _ (houter t ht.2 htK).1
        have hrad := lightLine_forward_radial_scale (mul_pos hα hL) hlam he hTs hTst (hwall t ht.2)
        change T s * u s ≤ 3 * (T t * u t) at hrad
        have hh := mul_le_mul_of_nonneg_left hrad hL.le
        have hhh := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 3 * T t by positivity)
        linarith only [hh, hhh]
      · apply houterScale (L * K) (le_mul_of_one_le_right hL.le ((hu s).trans huK)) _
          (hcore t ht.2 (lt_of_not_ge htK))
        have hh := mul_le_mul hTst (mul_le_mul_of_nonneg_left huK hL.le)
          (mul_nonneg hL.le ((by norm_num : (0:ℝ) ≤ 1).trans (hu s))) hTt.le
        exact hh.trans (le_mul_of_one_le_left
          (mul_nonneg hTt.le (mul_nonneg hL.le ((by norm_num : (0 : ℝ) ≤ 1).trans ((hu s).trans huK))))
          (by norm_num))
    have hin := null_excursion_halfline hk (by linarith only [hM] : M < 2 * M)
      hH (by simp [H]) hbig' (fun t ht ↦ (hfwd t ht).1)
    obtain ⟨kBound, hkBound⟩ := hkbd
    let TBound := (D * kBound) / (Real.exp (-δ * a s) * N * L)
    have hden : 0 < Real.exp (-δ * a s) * N * L := mul_pos (mul_pos (Real.exp_pos _) hN) hL
    have hTb (t : ℝ) (ht : t ∈ H) : T t ≤ TBound :=
      (le_div_iff₀ hden).mpr (by
        rw [mul_comm]
        exact (hfwd t ⟨ht, hin ht⟩).2.trans
          (mul_le_mul_of_nonneg_left (hkBound ⟨t, rfl⟩) hDpos.le))
    have hsH : s ∈ H := by simp [H]
    have hTbpos := hTs.trans_le (hTb s hsH)
    let d := |B + a s + Real.log TBound| + 1
    let t := s + σ * d
    have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have htval : σ * (t - s) = d := by
      dsimp only [t]
      linear_combination d * hsq
    have htH : t ∈ H := by
      change 0 ≤ σ * (t - s)
      rw [htval]
      dsimp only [d]
      linarith only [abs_nonneg (B + a s + Real.log TBound)]
    have ht := hin htH
    have hlog := Real.log_le_log (hclock t ht).1 (hTb t htH)
    have hac := (hclock t ht).2.2.1
    rw [htval] at hac
    have hl := (abs_le.mp (hclock t ht).2.1).1
    dsimp only [d] at hac
    linarith only [hlog, hac, hl, le_abs_self (B + a s + Real.log TBound)]


/-- A signed graph arc has a single physical light direction and a constant
nonzero physical frequency. Its magnitude formula and affine graph clock hold
also at the endpoints of the compact subarc. -/
theorem HighPhysicalNullArc.line_data
    {l : ℝ → ℝ} {s t σ δ c C : ℝ} (p : HighPhysicalNullArc l s t σ δ c C)
    (hst : s ≠ t) (hc : 0 < c) (hl : ContinuousOn l (uIcc s t)) :
    ∃ x e : Space, ‖e‖ = 1 ∧ 0 < |(p.covector s).1| ∧
      (p.covector s).2 = (p.covector s).1 • e ∧
      ∀ u ∈ uIcc s t,
        0 < -(p.position u).1 ∧
        (p.position u).2 = lightLine x e (-(p.position u).1) ∧
        p.phase u = p.phase s - σ * (u - s) ∧
        ‖p.gradient u‖ < p.timeDerivative u ∧
        l u = highLightMagnitude δ (p.phase u) |(p.covector s).1|
          (p.timeDerivative u) e (p.gradient u) := by
  obtain ⟨e, he, heq, hline⟩ := physical_null_arc_eq_line hst p.position_ac p.covector_ac
    p.timeCovector_ne p.covector_deriv p.covector_null p.position_deriv
  let x := (p.position s).2 + (p.position s).1 • e
  have hT (u : ℝ) (hu : u ∈ uIcc s t) : 0 < -(p.position u).1 :=
    pos_of_mul_pos_left (hc.trans_le (p.phase_bound u hu).1) (Real.exp_pos _).le
  have htl (u : ℝ) (hu : u ∈ uIcc s t) : ‖p.gradient u‖ < p.timeDerivative u :=
    sub_pos.mp (pos_of_mul_pos_right (hc.trans_le (p.timelike_lower u hu)) (hT u hu).le)
  have hmag := eqOn_highLightMagnitude_of_ae_physical_pairing hst heq p.phase_ac.continuousOn
    p.timeDerivative_continuousOn p.gradient_continuousOn hl htl p.magnitude_pairing
  refine ⟨x, e, he, abs_pos.mpr p.timeCovector_ne, congrArg Prod.snd (heq left_mem_uIcc), fun u hu ↦ ⟨hT u hu, ?_, ?_, htl u hu, hmag hu⟩⟩
  · rw [hline s left_mem_uIcc u hu, lightLine, show x = _ from rfl, add_assoc, ← add_smul, sub_eq_add_neg]
  · exact light_time_eq_affine p.phase_ac p.phase_deriv u hu

/-- The outer phase estimate in the normalization of the excursion argument.
The common constant can also be enlarged to cover the core estimate. -/
theorem outer_light_excursion_bounds {α L T c C δ N D : ℝ} {x e : Space}
    {G a : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hT : 0 < T) (hx : x ≠ 0)
    (he : ‖e‖ = 1) (hN : 0 < N) (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 1 ≤ C)
    (hD₁ : 24 * C ≤ D) (hD₂ : 32 / c ≤ D)
    (ha : let y := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (y.1, y.2, (sphereNormalize x : Space)))
    (hG : let y := nullPlaneCoords (α * L) T ‖x‖
      let p := (y.1, y.2, (sphereNormalize x : Space))
      DifferentiableAt ℝ G (a p, p.2))
    (hgraph : let y := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ p in 𝓝 (y.1, y.2, (sphereNormalize x : Space)), a p + α * G (a p, p.2) = p.1)
    (hscale : let κ := (nullPlaneCoords (α * L) T ‖x‖).2
      8 * L * (1 + max κ 0) ≤ c)
    (hcoeff : let y := nullPlaneCoords (α * L) T ‖x‖
      let ang := sphereNormalize x
      let p := (y.1, y.2, (ang : Space))
      let w := phaseGraphSlope α G (a p, p.2)
      let R := phaseGraphRadial G (a p, p.2)
      let u := 1 + max y.2 0
      let J := nullSphereRadius (α * L)
      1 / 2 ≤ w ∧ w ≤ 2 ∧ c ≤ R * u ∧ R * u ≤ C ∧ |α * y.2 * R| ≤ 1 / 2 ∧
        α * nullAngularCoefficient (α * L) y.2 *
          ‖phaseGraphAngularGradient J G (a p) y.2 ang‖ ^ 2 ≤ R / 16) :
    let y := nullPlaneCoords (α * L) T ‖x‖
    let p := (y.1, y.2, (sphereNormalize x : Space))
    let f := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let k := highLightMagnitude δ (a p) N (deriv (f · x) (-T)) e (gradient (f (-T)) x)
    let w := Real.exp (-δ * a p) * N * T
    let Q := 1 - ⟪e, radialDirection x⟫_ℝ + L * (1 + max y.2 0)
    w * Q ≤ D * k ∧ k ≤ D * (w * Q) := by
  intro y p f k w Q
  have hw : 0 < w := mul_pos (mul_pos (Real.exp_pos _) hN) hT
  have hCpos : 0 < 24 * C := mul_pos (by norm_num) (zero_lt_one.trans_le hC)
  have hQ : 0 ≤ Q := by
    have hinner : ⟪e, radialDirection x⟫_ℝ ≤ 1 := by
      simpa only [he, norm_radialDirection hx, one_mul] using real_inner_le_norm e (radialDirection x)
    exact add_nonneg (sub_nonneg.mpr hinner)
      (mul_nonneg hL.le (add_nonneg zero_le_one (le_max_right _ _)))
  obtain ⟨hlo, hhi⟩ := outer_light_graph_magnitude_bounds (δ := δ)
    hα hL hLam₁ hT hx he hN hc hc₁ hC ha hG hgraph hscale hcoeff
  let Q' := 1 - ⟪e, (sphereNormalize x : Space)⟫_ℝ + L * (1 + max y.2 0)
  change Q' / (24 * C) ≤ k / w at hlo
  change k / w ≤ (32 / c) * Q' at hhi
  have hQQ : Q' = Q := by
    dsimp only [Q', Q]
    rw [coe_sphereNormalize_of_ne_zero hx]
    rfl
  rw [hQQ] at hlo hhi
  have hk : 0 ≤ k := (le_div_iff₀ hw).mp ((div_nonneg hQ hCpos.le).trans hlo) |>
    fun h ↦ by simpa only [zero_mul] using h
  constructor
  · have hh := (div_le_div_iff₀ hCpos hw).mp hlo
    rw [mul_comm k] at hh
    rw [mul_comm w Q]
    exact hh.trans (mul_le_mul_of_nonneg_right hD₁ hk)
  · have hh := (div_le_iff₀ hw).mp hhi
    calc
      k ≤ (32 / c * Q) * w := hh
      _ = (32 / c) * (w * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD₂ (mul_nonneg hw.le hQ)


/-- Negative phase derivative along a physical light line determines the
orientation of remaining time on the entire excursion. The derivative is
needed only at physical times attained by the excursion. -/
theorem null_excursion_clock_order {I : Set ℝ} {T a : ℝ → ℝ} {s σ : ℝ}
    (hI : IsPreconnected I) (hs : s ∈ I) (hT : ContinuousOn T I)
    (ha : ∀ t ∈ I, a (T t) = a (T s) - σ * (t - s))
    (hder : ∀ t ∈ T '' I, ∃ d < 0, HasDerivAt a d t) :
    ∀ t ∈ I, (T t ≤ T s ↔ σ * (t - s) ≤ 0) ∧
      (T s ≤ T t ↔ 0 ≤ σ * (t - s)) := by
  have hanti : StrictAntiOn a (T '' I) := by
    apply strictAntiOn_of_deriv_neg (convex_iff_ordConnected.mpr (hI.image T hT).ordConnected)
    · intro t ht
      obtain ⟨d, _, hd⟩ := hder t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d, hd, hderiv⟩ := hder t (interior_subset ht)
      rwa [hderiv.deriv]
  intro t ht
  have hsT : T s ∈ T '' I := mem_image_of_mem T hs
  have htT : T t ∈ T '' I := mem_image_of_mem T ht
  rw [← hanti.le_iff_ge hsT htT, ← hanti.le_iff_ge htT hsT, ha t ht]
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- Timelikeness makes the physical graph clock strictly decreasing along
a future-directed line in remaining-time coordinates. -/
theorem hasDerivAt_phase_on_lightLine {a : ℝ × Space → ℝ} {x e : Space}
    {T b : ℝ} {g : Space} {A : (ℝ × Space) →L[ℝ] ℝ}
    (ha : HasFDerivAt a A (-T, lightLine x e T))
    (hA : A (-1, e) = -b + ⟪g, e⟫_ℝ) (he : ‖e‖ = 1) (hb : ‖g‖ < b) :
    ∃ d < 0, HasDerivAt (fun t ↦ a (-t, lightLine x e t)) d T := by
  have hline : HasDerivAt (lightLine x e) e T := by
    unfold lightLine
    simpa only [one_smul] using
      HasDerivAt.const_add x ((hasDerivAt_id' T).smul_const e)
  have hpath := ((hasDerivAt_id' T).neg).prodMk hline
  have hinner : ⟪g, e⟫_ℝ ≤ ‖g‖ := by
    simpa only [he, mul_one] using real_inner_le_norm g e
  exact ⟨A (-1, e), by rw [hA]; linarith only [hinner, hb],
    ha.comp_hasDerivAt T hpath⟩


/-- The radial slope deficit controls the larger of the two radial null
derivatives in the core. A perturbation bound in physical derivative units
then controls the full extremal null derivative, including angular terms. -/
theorem core_null_derivative_upper_of_radial_deficit
    {T r L K v b₀ β b E : ℝ} {ω g : Space}
    (hT : 0 < T) (hr : 0 ≤ r) (hrT : r < T)
    (hL : 0 < L) (hK : 0 < K) (hLK : L * K ≤ 1)
    (hv : v ≤ 1) (hω : ‖ω‖ = 1)
    (hdeficit : (1 - v) * (T + r) * L / (T - r) ≤ 2 / K)
    (hplus : b₀ + β = (1 - v) / (T - r))
    (hminus : b₀ - β = (1 + v) / (T + r))
    (hperturb : |b - b₀| + ‖g - β • ω‖ ≤ E / (T * L * K)) :
    b + ‖g‖ ≤ (2 + E) / (T * L * K) := by
  have hq : 0 < T + r := add_pos_of_pos_of_nonneg hT hr
  have hd := sub_pos.mpr hrT
  have hden := mul_pos (mul_pos hT hL) hK
  have hu₁ : b₀ + β ≤ 2 / (T * L * K) := by
    rw [hplus]
    apply (div_le_div_iff₀ hd hden).mpr
    have h := (div_le_div_iff₀ hd hK).mp hdeficit
    have hmono := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := T) hr) (sub_nonneg.mpr hv))
      (mul_pos hL hK).le
    linarith only [h, hmono]
  have hu₂ : b₀ - β ≤ 2 / (T * L * K) := by
    rw [hminus]
    have hdenq : T * L * K ≤ T + r := by
      have h := mul_le_mul_of_nonneg_left hLK hT.le
      linarith only [h, hr]
    exact (div_le_div_of_nonneg_right (by linarith only [hv] : 1 + v ≤ 2) hq.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hden hdenq)
  have hu : b₀ + |β| ≤ 2 / (T * L * K) := by
    rcases le_total 0 β with hβ | hβ
    · rwa [abs_of_nonneg hβ]
    · rw [abs_of_nonpos hβ, ← sub_eq_add_neg]
      exact hu₂
  have hg := norm_add_le (g - β • ω) (β • ω)
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, hω, mul_one] at hg
  rw [add_div]
  linarith only [hg, hu, le_abs_self (b - b₀), hperturb]


/-- Compact signed subarcs with the same initial physical covector straighten
to a single line on the whole excursion. The restrictions specify the actual
physical position and phase jet carried by each subarc. -/
theorem null_excursion_component_line
    {I : Set ℝ} {k a b : ℝ → ℝ} {g x : ℝ → Space} {T : ℝ → ℝ}
    {s σ δ c C : ℝ} {ξ : ℝ × Space}
    (hI : IsOpen I) (hs : s ∈ I) (hc : 0 < c) (hk : Continuous k)
    (hArc : ∀ t ∈ I, s ≠ t →
      ∃ p : HighPhysicalNullArc k s t σ δ c C, p.covector s = ξ ∧
        ∀ u ∈ uIcc s t,
          p.position u = (-T u, x u) ∧ p.phase u = a u ∧
          p.timeDerivative u = b u ∧ p.gradient u = g u) :
    ∃ x₀ e : Space, ‖e‖ = 1 ∧ 0 < |ξ.1| ∧
      ∀ t ∈ I, 0 < T t ∧ x t = lightLine x₀ e (T t) ∧
        a t = a s - σ * (t - s) ∧ ‖g t‖ < b t ∧
        k t = highLightMagnitude δ (a t) |ξ.1| (b t) e (g t) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI s hs
  let r := s + ε / 2
  have hsr : s < r := by
    dsimp [r]
    linarith only [hε]
  have hr : r ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsr.le)]
    dsimp [r]
    linarith only [hε])
  obtain ⟨p, hp, _⟩ := hArc r hr hsr.ne
  obtain ⟨_, e', he', hpos, hξ, _⟩ := p.line_data hsr.ne hc hk.continuousOn
  rw [hp] at hpos hξ
  let e := ξ.1⁻¹ • ξ.2
  let x₀ := x s - T s • e
  have hξne := abs_pos.mp hpos
  have heq (d : Space) (hd : ξ.2 = ξ.1 • d) : e = d := by
    rw [show e = ξ.1⁻¹ • ξ.2 from rfl, hd, smul_smul, inv_mul_cancel₀ hξne, one_smul]
  have he : ‖e‖ = 1 := heq e' hξ ▸ he'
  have hlocal (t : ℝ) (ht : t ∈ I) (hst : s ≠ t) :
      ∀ u ∈ uIcc s t, 0 < T u ∧ x u = lightLine x₀ e (T u) ∧
        a u = a s - σ * (u - s) ∧ ‖g u‖ < b u ∧
        k u = highLightMagnitude δ (a u) |ξ.1| (b u) e (g u) := by
    obtain ⟨q, hq, htrace⟩ := hArc t ht hst
    obtain ⟨y, d, _, _, hd, hline⟩ := q.line_data hst hc hk.continuousOn
    rw [hq] at hd
    rw [← heq d hd] at hline
    obtain ⟨hps, has, _, _⟩ := htrace s left_mem_uIcc
    have hy : y = x₀ := by
      have h := (hline s left_mem_uIcc).2.1
      rw [hps] at h
      change x s = y + (- -T s) • e at h
      rw [neg_neg] at h
      change y = x s - T s • e
      rw [h, add_sub_cancel_right]
    intro u hu
    obtain ⟨hpu, hau, hbu, hgu⟩ := htrace u hu
    have h := hline u hu
    rwa [hpu, hau, has, hbu, hgu, hq, hy, Prod.fst, Prod.snd, neg_neg] at h
  refine ⟨x₀, e, he, hpos, fun t ht ↦ ?_⟩
  rcases eq_or_ne s t with rfl | hst
  · exact hlocal r hr hsr.ne s left_mem_uIcc
  · exact hlocal t ht hst t right_mem_uIcc


/-- The outer-slab cap in physical graph coordinates. Compact subarcs of each
signed excursion specify the restrictions of the physical position and phase
jet. The regular timelike graph supplies the direction of the physical clock. -/
theorem graph_null_excursion_cap_of_physical_arcs
    {k T b : ℝ → ℝ} {x g : ℝ → Space} {phase : ℝ × Space → ℝ}
    {s σ α L A K δ B D M c C : ℝ} {ξ : ℝ × Space}
    (hk : Continuous k) (hkbd : BddAbove (range k)) (hT : Continuous T)
    (hσ : σ = 1 ∨ σ = -1)
    (hα : 0 < α) (hα₈ : α ≤ 1 / 8) (hL : 0 < L) (hlam : α * L < 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hM : 0 < M) (hc : 0 < c) (hA : 2 ≤ A) (hK : 1 + A < K)
    (hsmall : α * L * K < 1)
    (hslab : (nullPlaneCoords (α * L) (T s) ‖x s‖).2 ≤ A)
    (hArc : ∀ t ∈ connectedComponentIn {t | M < k t} s, s ≠ t →
      ∃ p : HighPhysicalNullArc k s t σ δ c C, p.covector s = ξ ∧
        ∀ u ∈ uIcc s t,
          p.position u = (-T u, x u) ∧ p.phase u = phase (-T u, x u) ∧
          p.timeDerivative u = b u ∧ p.gradient u = g u)
    (hjet : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      ∃ F : (ℝ × Space) →L[ℝ] ℝ, HasFDerivAt phase F (-T t, x t) ∧
        ∀ e : Space, F (-1, e) = -b t + ⟪g t, e⟫_ℝ)
    (hwall : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      -(1 / 8) ≤ (nullPlaneCoords (α * L) (T t) ‖x t‖).2)
    (hclock : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      |phase (-T t, x t) + Real.log (T t)| ≤ B)
    (houter : ∀ t ∈ connectedComponentIn {t | M < k t} s, ∀ e : Space, ‖e‖ = 1 →
      let κ := (nullPlaneCoords (α * L) (T t) ‖x t‖).2
      let Q := 1 - ⟪e, radialDirection (x t)⟫_ℝ + L * (1 + max κ 0)
      κ ≤ K →
      T t * Q ≤ D * highLightQuotient (b t) e (g t) ∧
      highLightQuotient (b t) e (g t) ≤ D * (T t * Q))
    (hcore : ∀ t ∈ connectedComponentIn {t | M < k t} s,
      K < (nullPlaneCoords (α * L) (T t) ‖x t‖).2 →
      b t + ‖g t‖ ≤ D / (T t * L * K)) :
    k s ≤ (12 * D ^ 2 * Real.exp (2 * B + 1)) * M := by
  let I := connectedComponentIn {t | M < k t} s
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  by_cases hm : M < k s
  · have hs : s ∈ I := mem_connectedComponentIn hm
    have hI : IsOpen I := (isOpen_lt continuous_const hk).connectedComponentIn
    obtain ⟨x₀, e, he, hN, hline⟩ :=
      null_excursion_component_line hI hs hc hk hArc
    let a := fun t ↦ phase (-t, lightLine x₀ e t)
    have hform (t : ℝ) (ht : t ∈ I) : a (T t) = phase (-T t, x t) := by
      dsimp only [a]
      rw [← (hline t ht).2.1]
    have ha (t : ℝ) (ht : t ∈ I) : a (T t) = a (T s) - σ * (t - s) := by
      rw [hform t ht, hform s hs]
      exact (hline t ht).2.2.1
    have hder (r : ℝ) (hr : r ∈ T '' I) : ∃ d < 0, HasDerivAt a d r := by
      obtain ⟨t, ht, rfl⟩ := hr
      obtain ⟨F, hF, hFe⟩ := hjet t ht
      rw [(hline t ht).2.1] at hF
      exact hasDerivAt_phase_on_lightLine hF (hFe e) he (hline t ht).2.2.2.1
    have horder := null_excursion_clock_order isPreconnected_connectedComponentIn hs
      hT.continuousOn ha hder
    apply null_excursion_cap_of_line hk hkbd hσ he hα hα₈ hL hlam hδ hδ₁ hB hD hN hM hA hK
      hsmall (by rwa [← (hline s hs).2.1]) (a := a ∘ T)
    · intro t ht
      refine ⟨(hline t ht).1, ?_, ha t ht, horder t ht⟩
      change |a (T t) + Real.log (T t)| ≤ B
      rw [hform t ht]
      exact hclock t ht
    · intro t ht
      rw [← (hline t ht).2.1]
      exact hwall t ht
    · intro t ht
      simp only [Function.comp_apply, ← (hline t ht).2.1, hform t ht]
      intro hκ
      obtain ⟨hl, hu⟩ := houter t ht e he hκ
      rw [(hline t ht).2.2.2.2, highLightMagnitude]
      have hnonneg := mul_nonneg (Real.exp_pos (-δ * phase (-T t, x t))).le hN.le
      change (Real.exp (-δ * phase (-T t, x t)) * |ξ.1| * T t) * _ ≤ _ ∧ _ ≤ _
      have hlo := mul_le_mul_of_nonneg_left hl hnonneg
      have hhi := mul_le_mul_of_nonneg_left hu hnonneg
      unfold lightLineZ
      rw [← (hline t ht).2.1]
      constructor
      · linarith only [hlo]
      · linarith only [hhi]
    · intro t ht
      simp only [Function.comp_apply, ← (hline t ht).2.1, hform t ht]
      intro hκ
      rw [(hline t ht).2.2.2.2]
      have hKpos : 0 < K := by linarith only [hK, hA]
      have hh := core_light_magnitude_lower (δ := δ) (a := phase (-T t, x t))
        (hline t ht).1 hL hKpos hDpos hN he (hline t ht).2.2.2.1 (hcore t ht hκ)
      have ht := mul_le_mul_of_nonneg_left hh hDpos.le
      have hnum : D * (Real.exp (-δ * phase (-T t, x t)) * |ξ.1| * (T t * L * K / D)) =
          (Real.exp (-δ * phase (-T t, x t)) * |ξ.1| * T t) * (L * K) := by
        rw [← mul_assoc, mul_comm D, mul_assoc, mul_div_cancel₀ _ hDpos.ne']
        ring
      rwa [hnum] at ht
  · apply (le_of_not_gt hm).trans
    apply le_mul_of_one_le_left hM.le
    have hE := Real.one_le_exp (show 0 ≤ 2 * B + 1 by linarith only [hB])
    have hDsq : 1 ≤ D ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (add_nonneg hDpos.le zero_le_one), hD]
    nlinarith only [mul_le_mul_of_nonneg_left hE (sq_nonneg D), hDsq]

/-- In the round packet argument the excursion cap supplies the uniform
magnitude bound once the packet momenta are identified with the physical
magnitude of the complete ray. -/
theorem packet_ray_cosine_gt_of_round_excursion_cap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {ι : Type*}
    {α δ Λ J B Cnear Cgrowth c₁ c₅ n₀ A ε cA d T Bclock D M : ℝ}
    (jet : ℝ → PacketRayJet E) (τ κ v : ℝ → ℝ) (η : ℝ → E)
    (y : ℝ → Metric.sphere (0 : E) J) (center : ι → Metric.sphere (0 : E) J)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΛ : 0 < Λ) (hJ : 0 < J) (hB : 1 ≤ B)
    (hδ : |δ| ≤ 1) (hc₁ : 0 < c₁) (hc₅ : 0 < c₅) (hD : 1 ≤ D) (hM : 0 < M)
    (hcA : 0 < cA) (hd : 0 < d) (hT : 0 ≤ T) (hA : 2 < A)
    (hn₀ : n₀ ≤ 1 / 2) (hκ₀ : κ 0 ≤ 2)
    (hCnear : (jet 0).C ≤ Cnear) (hsize : Cnear * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4)
    (hκ : ContinuousOn κ (Icc 0 T))
    (hτ : AbsolutelyContinuousOnInterval τ 0 T)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hcenters : ∀ ⦃i j⦄, i ≠ j → d ≤ J * packetRoundAngle (center i) (center j))
    (hcoeff : ∀ s ∈ Icc 0 T, κ s ≤ A →
      let j := jet s
      |v s| ≤ 2 ∧ j.b ≤ 3 / 2 ∧ |j.b - 1| ≤ B * α ∧
        1 / B ≤ j.C ∧ j.C ≤ B ∧ ‖j.U‖ ≤ B ∧
        ‖j.Cy‖ ≤ B / Λ ∧ ‖j.byy‖ ≤ B * α ∧ ‖j.Uy‖ ≤ B ∧
        |j.br| ≤ B ∧ ‖j.Ur‖ ≤ B / α)
    (hCgrowth : ∀ s ∈ Icc 0 T, κ s ≤ A →
      Cgrowth * (1 + max (κ s) 0) ≤ (jet s).C)
    (hAforce : ((12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M) ^ 2 < Cgrowth * (1 + A) * c₁ ^ 2)
    (houtside : ∀ s ∈ Icc 0 T, κ s ≤ A →
      (∀ i, d / 4 ≤ J * packetRoundAngle (y s) (center i)) → (jet s).Cr ≤ -(cA * ε ^ 2 / α))
    (k : ℝ → ℝ)
    (hmag : ∀ s ∈ Icc 0 T, (jet s).magnitude α (τ s, η s) = k s)
    (hpositive : ∀ s ∈ Icc 0 T, 1 ≤ k s)
    (hcap : ∀ s ∈ Icc 0 T, κ s ≤ A →
      k s ≤ (12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M)
    (hstart : c₅ ≤ (jet 0).magnitude α (τ 0, η 0))
    (hHamilton : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      let j := jet s
      let p := (τ s, η s)
      ∃ (dy dη : E) (dτ : ℝ),
        HasDerivAt (fun t ↦ (y t : E)) dy s ∧
        HasDerivAt τ dτ s ∧ HasDerivAt η dη s ∧
        (∀ w : E, ⟪dy, w⟫_ℝ =
          fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p (0, (√α)⁻¹ • w)) ∧
        (∀ (r : ℝ) (w : E),
          dτ * r + √α * ⟪dη + (⟪dy, η s⟫_ℝ / J ^ 2) • (y s : E), w⟫_ℝ =
            -deriv (j.baseHamiltonian α (v s) p r w) 0 +
            δ * v s * (τ s * r + √α * ⟪η s, w⟫_ℝ)))
    (hposition : AbsolutelyContinuousOnInterval (fun t ↦ (y t : E)) 0 T) :
    let kMax := (12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M
    let Z := 2 * (1 + B ^ 2)
    let speedMax := B ^ 2 + 3 * B
    let errorBound := (3 * (B * Z + B ^ 2) + 2 * Z) * kMax
    let angularBound := (B ^ 3 / (2 * Λ) + (3 * (B * Z + B ^ 2) + 2 * B) * √α +
        speedMax * B / J) * kMax / √α
    2 * d ≤ c₁ / (2 * B * kMax * √α) * T →
    angularBound * T ≤ c₁ / 100 →
    3 * B ≤ c₁ / (100 * B * kMax * √α) →
    errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) →
    80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d →
    n₀ < |(jet 0).cosine α (τ 0, η 0)| := by
  intro kMax
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hkMax : 0 < kMax := by
    dsimp only [kMax]
    positivity
  have hmagnitude (s : ℝ) (hs : s ∈ Icc 0 T) (hslab : κ s ≤ A) :
      0 < (jet s).magnitude α (τ s, η s) ∧ (jet s).magnitude α (τ s, η s) ≤ kMax := by
    rw [hmag s hs]
    exact ⟨zero_lt_one.trans_le (hpositive s hs), hcap s hs hslab⟩
  exact packet_ray_cosine_gt_of_round_bounded_momentum jet τ κ v η y center
    hα hα₁ hΛ hJ hB hδ hc₁ hc₅ hkMax hcA hd hT hA hn₀ hκ₀ hCnear hsize
    hκ hτ hη hcenters hcoeff hCgrowth hAforce houtside hmagnitude hstart hHamilton hposition

end NLW
