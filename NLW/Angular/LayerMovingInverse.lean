module

public import NLW.Angular.LayerMovingDefect

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial inversion on the corrected moving layer -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem radial_slice_hasDerivAt {X : ℝ × E → ℝ} {p : ℝ × E}
    (hX : DifferentiableAt ℝ X p) :
    HasDerivAt (fun r ↦ X (r, p.2)) (fderiv ℝ X p (1, 0)) p.1 := by
  have hline : HasDerivAt (fun r : ℝ ↦ (r, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hX.hasFDerivAt.comp_hasDerivAt p.1 hline

private noncomputable def radialTriangularEquiv (D : (ℝ × E) →L[ℝ] ℝ)
    (hD : D (1, 0) ≠ 0) : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
  let swap := ContinuousLinearEquiv.prodComm ℝ ℝ E
  let scale := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (1, 0)) hD)
  (swap.trans ((ContinuousLinearEquiv.refl ℝ E).skewProd scale
    (D.comp (ContinuousLinearMap.inr ℝ ℝ E)))).trans swap.symm

private theorem radialTriangularEquiv_apply (D : (ℝ × E) →L[ℝ] ℝ)
    (hD : D (1, 0) ≠ 0) (v : ℝ × E) :
    radialTriangularEquiv D hD v = (D v, v.2) := by
  have he : D (v.1, (0 : E)) = v.1 * D (1, 0) := by
    rw [← smul_eq_mul]
    rw [← map_smul]
    simp
  change (v.1 * D (1, 0) + D (0, v.2), v.2) = _
  rw [← he, ← map_add]
  simp

/-- A decreasing smooth radial graph over a closed slab has a single joint inverse
on its image. At every image point, including both endpoints of each slice, it
agrees locally on the image with a smooth inverse on an ambient neighborhood. -/
theorem exists_radial_slab_inverse [CompleteSpace E] {X : ℝ × E → ℝ}
    (hX : ContDiff ℝ ∞ X) {a b : ℝ}
    (hneg : ∀ p : ℝ × E, p.1 ∈ Icc a b → fderiv ℝ X p (1, 0) < 0) :
    let F := fun p : ℝ × E ↦ (X p, p.2)
    let S := F '' {p | p.1 ∈ Icc a b}
    ∃ ρ : S → ℝ,
      (∀ p (hp : p.1 ∈ Icc a b), ρ ⟨F p, ⟨p, hp, rfl⟩⟩ = p.1) ∧
      ∀ p (hp : p.1 ∈ Icc a b), ∃ H : ℝ × E → ℝ × E,
        ContDiffAt ℝ ∞ H (F p) ∧ H (F p) = p ∧
        F ∘ H =ᶠ[𝓝 (F p)] id ∧
        (fun q : S ↦ (H q).1) =ᶠ[𝓝 (⟨F p, ⟨p, hp, rfl⟩⟩ : S)] ρ := by
  classical
  let F := fun p : ℝ × E ↦ (X p, p.2)
  let S := F '' {p | p.1 ∈ Icc a b}
  have hF : ContDiff ℝ ∞ F := hX.prodMk contDiff_snd
  have hanti (z : E) : StrictAntiOn (fun r ↦ X (r, z)) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
      (hX.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    intro r hr
    change deriv (fun t ↦ X (t, z)) r < 0
    rw [(radial_slice_hasDerivAt (p := (r, z)) (hX.differentiable (by simp) _)).deriv]
    exact hneg (r, z) (interior_subset hr)
  have hu {q : S} {r t : ℝ} (hr : r ∈ Icc a b) (ht : t ∈ Icc a b)
      (he : X (r, q.1.2) = X (t, q.1.2)) : r = t :=
    (hanti q.1.2).injOn hr ht he
  have hex (q : S) : ∃ r : Icc a b, X (r, q.1.2) = q.1.1 := by
    obtain ⟨p, hp, he⟩ := q.2
    have hz := congrArg (fun w : ℝ × E ↦ w.2) he
    change p.2 = q.1.2 at hz
    refine ⟨⟨p.1, hp⟩, ?_⟩
    rw [← hz]
    exact congrArg (fun w : ℝ × E ↦ w.1) he
  let u (q : S) : Icc a b := (hex q).choose
  have hux (q : S) : X (u q, q.1.2) = q.1.1 := (hex q).choose_spec
  have hgraph : u.graph = {w : S × (Icc a b) | X (w.2, w.1.1.2) = w.1.1.1} := by
    ext w
    change u w.1 = w.2 ↔ _
    rw [eq_comm (a := u w.1)]
    constructor
    · intro hw
      change X (w.2, w.1.1.2) = w.1.1.1
      rw [hw]
      exact hux _
    · intro hw
      exact Subtype.ext (hu w.2.2 (u w.1).2 (hw.trans (hux _).symm))
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcu : Continuous u := by
    apply continuous_of_isClosed_graph
    rw [hgraph]
    exact isClosed_eq
      (hX.continuous.comp ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst))))
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))
  refine ⟨fun q ↦ (u q : ℝ), ?_, ?_⟩
  · intro p hp
    exact hu (u _).2 hp (hux _)
  intro p hp
  let q : S := ⟨F p, ⟨p, hp, rfl⟩⟩
  let G (w : S) : ℝ × E := (u w, w.1.2)
  have hG : Continuous G :=
    (continuous_subtypeVal.comp hcu).prodMk (continuous_snd.comp continuous_subtypeVal)
  have hGp : G q = p := Prod.ext (hu (u q).2 hp (hux q)) rfl
  let D := fderiv ℝ X p
  let L := radialTriangularEquiv D (hneg p hp).ne
  have hDF : HasFDerivAt F (L : (ℝ × E) →L[ℝ] ℝ × E) p := by
    have he : (L : (ℝ × E) →L[ℝ] ℝ × E) =
        D.prod (ContinuousLinearMap.snd ℝ ℝ E) :=
      ContinuousLinearMap.ext (radialTriangularEquiv_apply D (hneg p hp).ne)
    rw [he]
    exact (hX.differentiable (by simp) p).hasFDerivAt.prodMk hasFDerivAt_snd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let H := hF.contDiffAt.localInverse hDF hn
  have hstrict := hF.contDiffAt.hasStrictFDerivAt hDF hn
  refine ⟨H, hF.contDiffAt.to_localInverse hDF hn,
    hF.contDiffAt.localInverse_apply_image hDF hn, hstrict.eventually_right_inverse, ?_⟩
  have hleft : ∀ᶠ w in 𝓝 p, H (F w) = w := hstrict.eventually_left_inverse
  have hGq : Tendsto G (𝓝 q) (𝓝 p) := hGp ▸ hG.continuousAt
  filter_upwards [hGq.eventually hleft] with w hw
  have hw' : F (G w) = w.1 := Prod.ext (hux w) rfl
  change H (F (G w)) = G w at hw
  rw [hw'] at hw
  exact congrArg Prod.fst hw

/-- The fourth-order correction preserves the positive radial speed under the
pointwise smallness condition supplied by the correction jet estimate. -/
theorem layerMoving_corrected_speed_pos {ε C : ℝ} (hε : ε ≠ 0)
    {p : ℝ × E} {B g : ℝ × E → ℝ} (hB : ContDiff ℝ ∞ B)
    (hg : ContDiff ℝ ∞ g) (hgj : LayerMovingJetLE 1 p g C)
    (hsmall : ε ^ 2 * C < -inwardTraceDirectional (1, 0) B p / ε ^ 2) :
    0 < -inwardTraceDirectional (1, 0) (fun z ↦ B z - ε ^ 4 * g z) p / ε ^ 2 := by
  have hb := layerMoving_corrected_speed_jets hε hB hg (n := 0) (v := (1, 0)) hgj 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at hb
  simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one,
    Real.norm_eq_abs] at hb
  linarith only [(abs_le.mp hb).1, hsmall]


/-- The physical layer map is jointly inverted on the image of any closed
radial slab on which the corrected-speed smallness condition holds. -/
theorem exists_layerMoving_corrected_inverse [CompleteSpace E]
    {ε : ℝ} (hε : 0 < ε) {a b : ℝ} {B g : ℝ × E → ℝ}
    (hB : ContDiff ℝ ∞ B) (hg : ContDiff ℝ ∞ g) (C : ℝ × E → ℝ)
    (hgj : ∀ p, p.1 ∈ Icc a b → LayerMovingJetLE 1 p g (C p))
    (hsmall : ∀ p : ℝ × E, p.1 ∈ Icc a b →
      ε ^ 2 * C p < -inwardTraceDirectional (1, 0) B p / ε ^ 2) :
    let F := fun p : ℝ × E ↦ ((B p - ε ^ 4 * g p - 1) / ε, p.2)
    let S := F '' {p | p.1 ∈ Icc a b}
    ∃ ρ : S → ℝ,
      (∀ p (hp : p.1 ∈ Icc a b), ρ ⟨F p, ⟨p, hp, rfl⟩⟩ = p.1) ∧
      ∀ p (hp : p.1 ∈ Icc a b), ∃ H : ℝ × E → ℝ × E,
        ContDiffAt ℝ ∞ H (F p) ∧ H (F p) = p ∧
        F ∘ H =ᶠ[𝓝 (F p)] id ∧
        (fun q : S ↦ (H q).1) =ᶠ[𝓝 (⟨F p, ⟨p, hp, rfl⟩⟩ : S)] ρ := by
  let Bc : ℝ × E → ℝ := fun q ↦ B q - ε ^ 4 * g q
  have hBc : ContDiff ℝ ∞ Bc := hB.sub (contDiff_const.mul hg)
  apply exists_radial_slab_inverse ((hBc.sub (contDiff_const (c := (1 : ℝ)))).div_const ε)
  intro p hp
  have hs := layerMoving_corrected_speed_pos hε.ne' hB hg (hgj p hp) (hsmall p hp)
  have h := radial_slice_hasDerivAt (p := p) (hBc.differentiable (by simp) p)
  have hx := radial_slice_hasDerivAt (p := p)
    (((hBc.sub (contDiff_const (c := (1 : ℝ)))).div_const ε).differentiable (by simp) p)
  rw [← hx.deriv, ((h.sub_const 1).div_const ε).deriv]
  exact div_neg_of_neg_of_pos (neg_pos.mp ((div_pos_iff_of_pos_right (sq_pos_of_pos hε)).mp hs)) hε

/-- A local inverse in the normalized physical coordinate gives a local inverse
in the actual height coordinate, with the velocity formula at the base point. -/
theorem layerMoving_velocity_of_radial_inverse
    {B : ℝ × E → ℝ} {p : ℝ × E} {ε : ℝ} (hε : ε ≠ 0)
    (hB : DifferentiableAt ℝ B p) (hd : fderiv ℝ B p (1, 0) ≠ 0)
    {H : ℝ × E → ℝ × E}
    (hH : DifferentiableAt ℝ H ((B p - 1) / ε, p.2))
    (hHp : H ((B p - 1) / ε, p.2) = p)
    (hinv : (fun q ↦ ((B (H q) - 1) / ε, (H q).2)) =ᶠ[𝓝 ((B p - 1) / ε, p.2)] id)
    {G h : ℝ → ℝ} (hG : DifferentiableAt ℝ G (B p))
    (hh : DifferentiableAt ℝ h p.1) :
    2 * deriv (fun k ↦ G k + ε ^ 4 * h (H ((k - 1) / ε, p.2)).1) (B p) =
      2 * deriv G (B p) -
        ε ^ 2 * (2 * deriv h p.1 / (-fderiv ℝ B p (1, 0) / ε ^ 2)) := by
  let L (k : ℝ) : ℝ × E := ((k - 1) / ε, p.2)
  let ρ (k : ℝ) := (H (L k)).1
  have hL : Differentiable ℝ L :=
    ((differentiable_id.sub (differentiable_const (1 : ℝ))).div_const ε).prodMk (differentiable_const p.2)
  have hρ : DifferentiableAt ℝ ρ (B p) := (hH.comp (B p) (hL _)).fst
  have hρp : ρ (B p) = p.1 := congrArg Prod.fst hHp
  have hright : (fun r ↦ B (r, p.2)) ∘ ρ =ᶠ[𝓝 (B p)] id := by
    filter_upwards [(hL (B p)).continuousAt.tendsto.eventually hinv] with k hk
    change ((B (H (L k)) - 1) / ε, (H (L k)).2) = L k at hk
    have hz := congrArg (fun w : ℝ × E ↦ w.2) hk
    change (H (L k)).2 = p.2 at hz
    have hx : (B (H (L k)) - 1) / ε = (k - 1) / ε := congrArg Prod.fst hk
    change B ((H (L k)).1, p.2) = k
    rw [← hz, Prod.eta]
    exact by linarith only [(div_left_inj₀ hε).mp hx]
  have hb := radial_slice_hasDerivAt hB
  rw [← hρp] at hb hh ⊢
  have hd' : -fderiv ℝ B p (1, 0) / ε ^ 2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ hε)
  apply layer_graph_velocity_eq_of_local_inverse hε hd' _ hρ hright hG hh
  convert hb using 1
  field_simp


section InverseJets

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem radial_iteratedFDeriv_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : V → W} {g : W → U} {x : V} {n : ℕ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiff ℝ ∞ g) :
    iteratedFDeriv ℝ n (g ∘ f) x =
      ∑ c : OrderedFinpartition n, c.compAlongOrderedFinpartition
        (iteratedFDeriv ℝ c.length g (f x)) (fun i ↦ iteratedFDeriv ℝ (c.partSize i) f x) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (n : WithTop ℕ∞)) (by simp) (by simp)
  obtain ⟨o, hos, ho, hxo⟩ := mem_nhds_iff.mp hs
  have hft := (hfs.mono hos).ftaylorSeriesWithin ho.uniqueDiffOn
  have hgt := (hg.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn.ftaylorSeriesWithin
    (s := univ) uniqueDiffOn_univ
  have h := (hgt.comp hft (mapsTo_univ f o)).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) le_rfl ho.uniqueDiffOn hxo
  rw [iteratedFDerivWithin_of_isOpen n ho hxo] at h
  rw [← h]
  unfold FormalMultilinearSeries.taylorComp FormalMultilinearSeries.compAlongOrderedFinpartition
  congr 1
  funext c
  unfold ftaylorSeriesWithin
  rw [iteratedFDerivWithin_univ]
  congr 1
  funext i
  exact iteratedFDerivWithin_of_isOpen _ ho hxo

private theorem radial_partSize_lt {n : ℕ} (c : OrderedFinpartition n)
    (hc : 1 < c.length) (i : Fin c.length) : c.partSize i < n := by
  have hsum : ∑ j, c.partSize j = n := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr hc
  obtain ⟨j, hj⟩ := exists_ne i
  have hle : c.partSize j + c.partSize i ≤ n := by
    calc
      _ = ∑ k ∈ {j, i}, c.partSize k := (Finset.sum_pair hj).symm
      _ ≤ ∑ k, c.partSize k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun k _ _ ↦ Nat.zero_le (c.partSize k))
      _ = n := hsum
  have := c.partSize_pos j
  omega

private theorem radial_norm_iteratedFDeriv_linear_eq_zero (D : V →L[ℝ] W) (x : V)
    {m : ℕ} (hm : 2 ≤ m) : ‖iteratedFDeriv ℝ m D x‖ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + k = (k + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv]
  have he : fderiv ℝ (D : V → W) = fun _ ↦ D := funext fun _ ↦ D.fderiv
  rw [he]
  simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

/-- Quantitative implicit differentiation. The bound uses the inverse first
differential and the higher forward differentials at the preimage. The constants
and the exponent depend only on the order. -/
theorem exists_local_inverse_jet_polynomial (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ,
      ∀ {K : ℝ}, 1 ≤ K → ∀ {F : V → W} {H : W → V} {x : V} {y : W}
        {L : V ≃L[ℝ] W},
        ContDiff ℝ ∞ F → HasFDerivAt F (L : V →L[ℝ] W) x →
        ContDiffAt ℝ ∞ H y → H y = x → F ∘ H =ᶠ[𝓝 y] id →
        ‖(L.symm : W →L[ℝ] V)‖ ≤ K →
        (∀ m, 2 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m F x‖ ≤ K) →
        ∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m H y‖ ≤ C * K ^ d := by
  induction n with
  | zero =>
      refine ⟨1, le_rfl, 0, ?_⟩
      intro K hK F H x y L hF hFL hH hHy hinv hL hjet m hm hn
      omega
  | succ n ih =>
      obtain ⟨C, hC, d, ih⟩ := ih
      let A : ℝ := Fintype.card (OrderedFinpartition (n + 1))
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hC0 : 0 ≤ C := zero_le_one.trans hC
      have hpos : 1 ≤ C + 1 + A * C ^ (n + 1) := by
        linarith only [hC, mul_nonneg hA (pow_nonneg hC0 (n + 1))]
      refine ⟨C + 1 + A * C ^ (n + 1), hpos, 2 + d * (n + 1), ?_⟩
      intro K hK F H x y L hF hFL hH hHy hinv hL hjet m hm hmn
      have hK0 : 0 ≤ K := zero_le_one.trans hK

      have hpow : ∀ i j : ℕ, i ≤ j → K ^ i ≤ K ^ j := fun _ _ h ↦ pow_le_pow_right₀ hK h
      by_cases hfirst : m = 1
      · subst m
        have hFL' : HasFDerivAt F (L : V →L[ℝ] W) (H y) := hHy.symm ▸ hFL
        have hchain := (hFL'.comp y (hH.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hinv.symm
        have hcomp : (L : V →L[ℝ] W).comp (fderiv ℝ H y) = ContinuousLinearMap.id ℝ W :=
          hchain.fderiv.symm.trans (hasFDerivAt_id y).fderiv
        have heq : fderiv ℝ H y = (L.symm : W →L[ℝ] V) := by
          ext w
          apply L.injective
          exact (DFunLike.congr_fun hcomp w).trans (L.apply_symm_apply w).symm
        rw [norm_iteratedFDeriv_one, heq]
        exact hL.trans (calc
          K = 1 * K ^ 1 := by ring
          _ ≤ _ := mul_le_mul (by linarith only [hC, mul_nonneg hA (pow_nonneg hC0 (n + 1))])
            (hpow _ _ (by omega)) (by positivity) (by positivity))
      by_cases hlow : m ≤ n
      · refine (ih hK hF hFL hH hHy hinv hL (fun j hj hjn ↦ hjet j hj (by omega)) m hm hlow).trans ?_
        exact mul_le_mul (by linarith only [mul_nonneg hA (pow_nonneg hC0 (n + 1))])
          (hpow _ _ (by nlinarith only [Nat.zero_le (d * n)])) (by positivity) (by positivity)
      have he : m = n + 1 := by omega
      subst m
      have htwo : 2 ≤ n + 1 := by omega
      let D : V →L[ℝ] W := L
      let R : V → W := F - D
      have hR : ContDiff ℝ ∞ R := hF.sub D.contDiff
      have hR1 : fderiv ℝ R x = 0 := by
        rw [(hFL.sub D.hasFDerivAt).fderiv]
        exact sub_self _
      have hRjet (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ n + 1) :
          ‖iteratedFDeriv ℝ j R x‖ ≤ K := by
        have hFj : ContDiffAt ℝ (j : WithTop ℕ∞) F x := hF.contDiffAt.of_le (by simp)
        have hDj : ContDiffAt ℝ (j : WithTop ℕ∞) D x := D.contDiff.contDiffAt
        change ‖iteratedFDeriv ℝ j (F - (D : V → W)) x‖ ≤ K
        rw [iteratedFDeriv_sub_apply hFj hDj]
        have hz := radial_norm_iteratedFDeriv_linear_eq_zero D x hj
        rw [norm_eq_zero.mp hz, sub_zero]
        exact hjet j hj hjn
      have hevent : H =ᶠ[𝓝 y] (L.symm : W →L[ℝ] V) ∘ (id - R ∘ H) := by
        filter_upwards [hinv] with w hw
        apply L.injective
        change F (H w) = w at hw
        change D (H w) = L (L.symm (w - (F (H w) - D (H w))))
        rw [L.apply_symm_apply, hw, sub_sub_cancel]
      have hid (w : W) : ‖iteratedFDeriv ℝ (n + 1) id w‖ = 0 :=
        radial_norm_iteratedFDeriv_linear_eq_zero (ContinuousLinearMap.id ℝ W) w htwo
      have hRHy : ContDiffAt ℝ ∞ (R ∘ H) y := hR.contDiffAt.comp y hH
      rw [(hevent.iteratedFDeriv ℝ (n + 1)).eq_of_nhds]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
        ((contDiff_id.contDiffAt.sub hRHy).of_le (by simp)) le_rfl).trans ?_
      change ‖(L.symm : W →L[ℝ] V)‖ * ‖iteratedFDeriv ℝ (n + 1) (id - R ∘ H) y‖ ≤ _
      rw [iteratedFDeriv_sub_apply contDiff_id.contDiffAt (hRHy.of_le (by simp)),
        norm_eq_zero.mp (hid y), zero_sub, norm_neg, radial_iteratedFDeriv_comp hH hR, hHy]
      have hparts (c : OrderedFinpartition (n + 1)) :
          ‖c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length R x)
            (fun i ↦ iteratedFDeriv ℝ (c.partSize i) H y)‖ ≤ K * (C * K ^ d) ^ (n + 1) := by
        by_cases hc : c.length = 1
        · have hz : ‖iteratedFDeriv ℝ c.length R x‖ = 0 := by rw [hc, norm_iteratedFDeriv_one, hR1, norm_zero]
          exact (c.norm_compAlongOrderedFinpartition_le _ _).trans (by rw [hz, zero_mul]; positivity)
        have hc₂ : 2 ≤ c.length := by have := c.length_pos (Nat.succ_pos n); omega
        refine (c.norm_compAlongOrderedFinpartition_le _ _).trans (mul_le_mul
          (hRjet _ hc₂ c.length_le) ?_ (by positivity) hK0)
        calc
          _ ≤ ∏ _ : Fin c.length, C * K ^ d := by
            apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ ?_)
            exact ih hK hF hFL hH hHy hinv hL (fun j hj hjn ↦ hjet j hj (by omega))
              _ (c.partSize_pos i) (Nat.le_of_lt_succ (radial_partSize_lt c hc₂ i))
          _ = (C * K ^ d) ^ c.length := by simp
          _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK)) c.length_le
      have hsum := (norm_sum_le (Finset.univ : Finset (OrderedFinpartition (n + 1))) _).trans
        (Finset.sum_le_sum (fun (c : OrderedFinpartition (n + 1)) _ ↦ hparts c))
      have hsum' : ‖∑ c : OrderedFinpartition (n + 1),
          c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length R x)
            (fun i ↦ iteratedFDeriv ℝ (c.partSize i) H y)‖ ≤ A * (K * (C * K ^ d) ^ (n + 1)) := by
        simpa [A, nsmul_eq_mul] using hsum
      refine (mul_le_mul hL hsum' (norm_nonneg _) hK0).trans ?_
      rw [mul_pow, ← pow_mul, pow_add K 2 (d * (n + 1))]
      calc
        _ = (A * C ^ (n + 1)) * (K ^ 2 * K ^ (d * (n + 1))) := by ring
        _ ≤ (C + 1 + A * C ^ (n + 1)) * (K ^ 2 * K ^ (d * (n + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)

end InverseJets


private theorem radial_triangular_inv_norm_le {D : (ℝ × E) →L[ℝ] ℝ}
    (hd : D (1, 0) ≠ 0) {K : ℝ} (hK : 1 ≤ K) (hD : ‖D‖ ≤ K)
    (hrec : |(D (1, 0))⁻¹| ≤ K) :
    ‖((radialTriangularEquiv D hd).symm : (ℝ × E) →L[ℝ] (ℝ × E))‖ ≤ 2 * K ^ 2 := by
  let L := radialTriangularEquiv D hd
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := L.symm v
  have he : (D w, w.2) = v := (radialTriangularEquiv_apply D hd w).symm.trans
    (L.apply_symm_apply v)
  have hz := congrArg (fun q : ℝ × E ↦ q.2) he
  change w.2 = v.2 at hz
  have hx : D w = v.1 := congrArg Prod.fst he
  have hdw : D (w.1, (0 : E)) = w.1 * D (1, 0) := by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have hs : w.1 * D (1, 0) + D (0, v.2) = v.1 := by
    rw [← hdw, ← map_add, ← hz]
    simpa using hx
  have hfirst : w.1 = (v.1 - D (0, v.2)) * (D (1, 0))⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ hd).2
    linarith only [hs]
  have ha : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hb : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have hc : ‖D (0, v.2)‖ ≤ K * ‖v‖ := by
    apply (D.le_opNorm _).trans
    exact mul_le_mul hD (by simp [Prod.norm_def]) (norm_nonneg _) hK0
  change ‖w‖ ≤ _
  rw [Prod.norm_def, max_le_iff, hz]
  constructor
  · rw [hfirst, norm_mul, Real.norm_eq_abs ((D (1, 0))⁻¹)]
    refine (mul_le_mul ((norm_sub_le _ _).trans (add_le_add ha hc)) hrec
      (abs_nonneg _) (by positivity)).trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hK0 (norm_nonneg v))]
  · exact hb.trans (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith only [hK, sq_nonneg (K - 1)]))

private noncomputable def radialScale (s : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (s • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

private theorem radialScale_apply (s : ℝ) (v : ℝ × E) :
    radialScale s v = (s * v.1, v.2) := rfl

private theorem radial_iteratedFDeriv_linear_precomp {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (L : V →L[ℝ] V) (x : V) (m : ℕ)
    (hf : ContDiffAt ℝ ∞ f (L x)) :
    iteratedFDeriv ℝ m (f ∘ L) x =
      (iteratedFDeriv ℝ m f (L x)).compContinuousLinearMap (fun _ ↦ L) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : WithTop ℕ∞)) (by simp) (by simp)
  obtain ⟨o, hos, ho, hxo⟩ := mem_nhds_iff.mp hs
  have ho' := ho.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen m ho' (show x ∈ L ⁻¹' o from hxo),
    L.iteratedFDerivWithin_comp_right (hfs.mono hos) ho.uniqueDiffOn ho'.uniqueDiffOn hxo le_rfl,
    iteratedFDerivWithin_of_isOpen m ho hxo]

/-- Each radial input to the derivative of a rescaled profile costs one factor
of the inverse scale. Tangential inputs retain their original norm. -/
theorem norm_layerMoving_scaled_jet_le {f : ℝ × E → ℝ} (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) {x : ℝ × E}
    (hf : ContDiffAt ℝ ∞ f (x.1 / ε, x.2))
    (J : Finset (Fin m)) (v : Fin m → ℝ × E)
    (hr : ∀ i ∈ J, (v i).2 = 0) (hz : ∀ i ∉ J, (v i).1 = 0) :
    ‖iteratedFDeriv ℝ m (fun q ↦ f (q.1 / ε, q.2)) x v‖ ≤
      ‖iteratedFDeriv ℝ m f (x.1 / ε, x.2)‖ * (ε⁻¹ ^ J.card * ∏ i, ‖v i‖) := by
  let L : (ℝ × E) →L[ℝ] (ℝ × E) := radialScale ε⁻¹
  have he (q : ℝ × E) : L q = (q.1 / ε, q.2) := by
    rw [radialScale_apply, div_eq_inv_mul]
  have hfun : (fun q : ℝ × E ↦ f (q.1 / ε, q.2)) = f ∘ L := funext fun q ↦
    congrArg f (he q).symm
  rw [hfun, radial_iteratedFDeriv_linear_precomp L x m (by rwa [he]),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ i, (if i ∈ J then ε⁻¹ else 1) * ‖v i‖ := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro i _
      by_cases hi : i ∈ J
      · simp [radialScale_apply, L, hi, hr i hi, Prod.norm_def, norm_mul,
          abs_of_pos hε, mul_nonneg (inv_nonneg.mpr hε.le) (abs_nonneg _)]
      · simp [radialScale_apply, L, hi, hz i hi, Prod.norm_def]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

/-- The normalized height yields a polynomial bound for the radial inverse
and for pullbacks through it. Forward jets are measured after dividing the
height displacement by `ε²`, so the radial speed has order one. The
profile budget can carry the exponential weight of the interior taper. -/
theorem exists_layerMoving_pullback_jet_polynomial (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ,
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {X : ℝ × E → ℝ} {p : ℝ × E}, ContDiff ℝ ∞ X →
      let F := fun q : ℝ × E ↦ (X q, q.2)
      let D := fderiv ℝ X p
      D (1, 0) ≠ 0 → ‖D‖ ≤ K → |(D (1, 0))⁻¹| ≤ K →
      (∀ j, 2 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j X p‖ ≤ K) →
      ∀ {H : ℝ × E → ℝ × E}, ContDiffAt ℝ ∞ H (F p) → H (F p) = p →
      F ∘ H =ᶠ[𝓝 (F p)] id →
      ∀ {f : ℝ × E → ℝ} {M : ℝ}, ContDiff ℝ ∞ f → 0 ≤ M →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j f p‖ ≤ M) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (f ∘ H) (F p)‖ ≤ C * K ^ d * M := by
  obtain ⟨A, hA, d, h⟩ := exists_local_inverse_jet_polynomial (V := ℝ × E) (W := ℝ × E) n
  let T : ℝ := ∑ m ∈ Finset.range (n + 1), (Fintype.card (OrderedFinpartition m) : ℝ)
  have hT : 0 ≤ T := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  let B := A * (2 : ℝ) ^ d
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))
  refine ⟨1 + T * B ^ n, by linarith only [mul_nonneg hT (pow_nonneg (zero_le_one.trans hB) n)],
    (2 * d) * n, ?_⟩
  intro K hK X p hX F D hd hD hrec hXj H hH hHp hinv f M hf hM hfj m hm
  let L := radialTriangularEquiv D hd
  have hF : ContDiff ℝ ∞ F := hX.prodMk contDiff_snd
  have hFL : HasFDerivAt F (L : (ℝ × E) →L[ℝ] (ℝ × E)) p := by
    have he : (L : (ℝ × E) →L[ℝ] (ℝ × E)) =
        D.prod (ContinuousLinearMap.snd ℝ ℝ E) :=
      ContinuousLinearMap.ext (radialTriangularEquiv_apply D hd)
    rw [he]
    exact (hX.differentiable (by simp) p).hasFDerivAt.prodMk hasFDerivAt_snd
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hK' : K ≤ 2 * K ^ 2 := by nlinarith only [hK, sq_nonneg (K - 1)]
  have hFj (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDeriv ℝ j F p‖ ≤ 2 * K ^ 2 := by
    change ‖iteratedFDeriv ℝ j (fun q ↦ (X q, q.2)) p‖ ≤ _
    rw [iteratedFDeriv_prodMk hX.contDiffAt contDiff_snd.contDiffAt (by simp),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le (hXj j hj hjn |>.trans hK')
      ((radial_norm_iteratedFDeriv_linear_eq_zero (ContinuousLinearMap.snd ℝ ℝ E) p hj) ▸
        (zero_le_two.trans (le_mul_of_one_le_right zero_le_two (one_le_pow₀ hK))))
  have hHj (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDeriv ℝ j H (F p)‖ ≤ B * K ^ (2 * d) := by
    have hb := h (hK.trans hK') hF hFL hH hHp hinv
      (radial_triangular_inv_norm_le hd hK hD hrec) hFj j hj hjn
    simpa only [B, mul_pow, ← pow_mul, mul_assoc] using hb
  rw [radial_iteratedFDeriv_comp hH hf, hHp]
  have hterms (c : OrderedFinpartition m) :
      ‖c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length f p)
        (fun i ↦ iteratedFDeriv ℝ (c.partSize i) H (F p))‖ ≤ M * (B * K ^ (2 * d)) ^ n := by
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans
      (mul_le_mul (hfj _ (c.length_le.trans hm)) ?_ (by positivity) hM)
    calc
      _ ≤ ∏ _ : Fin c.length, B * K ^ (2 * d) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦
          hHj _ (c.partSize_pos i) ((c.partSize_le i).trans hm))
      _ = (B * K ^ (2 * d)) ^ c.length := by simp
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hK))
        (c.length_le.trans hm)
  have hcard : (Fintype.card (OrderedFinpartition m) : ℝ) ≤ T :=
    Finset.single_le_sum (f := fun j ↦ (Fintype.card (OrderedFinpartition j) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ ↦ hterms c))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← pow_mul]
  calc
    _ ≤ T * (M * (B ^ n * K ^ (2 * d * n))) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (T * B ^ n) * K ^ (2 * d * n) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hM


/-- Mixed physical jets of a profile pulled back through the corrected height
inverse. Each slot in `J` costs one inverse power of `ε`. The remaining
factor is a fixed polynomial in the forward jet budget `K`, which can be
taken to be a fixed power of `1 + |p.1|` times a constant. Taking the profile
to be the radial projection gives the inverse jets themselves. -/
theorem exists_layerMoving_corrected_pullback_mixed_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ,
      ∀ {ε K : ℝ}, 0 < ε → 1 ≤ K →
      ∀ {B g : ℝ × E → ℝ} {p : ℝ × E},
      ContDiff ℝ ∞ B → ContDiff ℝ ∞ g →
      let X := fun q : ℝ × E ↦ (B q - ε ^ 4 * g q - 1) / ε ^ 2
      let F := fun q : ℝ × E ↦ ((B q - ε ^ 4 * g q - 1) / ε, q.2)
      let D := fderiv ℝ X p
      D (1, 0) ≠ 0 → ‖D‖ ≤ K → |(D (1, 0))⁻¹| ≤ K →
      (∀ j, 2 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j X p‖ ≤ K) →
      ∀ {H : ℝ × E → ℝ × E}, ContDiffAt ℝ ∞ H (F p) → H (F p) = p →
      F ∘ H =ᶠ[𝓝 (F p)] id →
      ∀ {f : ℝ × E → ℝ} {M : ℝ}, ContDiff ℝ ∞ f → 0 ≤ M →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j f p‖ ≤ M) →
      ∀ m ≤ n, ∀ (J : Finset (Fin m)) (v : Fin m → ℝ × E),
      (∀ i ∈ J, (v i).2 = 0) → (∀ i ∉ J, (v i).1 = 0) →
      ‖iteratedFDeriv ℝ m (f ∘ H) (F p) v‖ ≤
        C * K ^ d * M * (ε⁻¹ ^ J.card * ∏ i, ‖v i‖) := by
  obtain ⟨C, hC, d, h⟩ := exists_layerMoving_pullback_jet_polynomial (E := E) n
  refine ⟨C, hC, d, ?_⟩
  intro ε K hε hK B g p hB hg X F D hd hD hrec hXj H hH hHp hinv f M hf hM hfM m hm J v hr hz
  let Y (q : ℝ × E) : ℝ × E := (X q, q.2)
  let A : (ℝ × E) →L[ℝ] (ℝ × E) := radialScale ε
  let H' := H ∘ A
  have hX : ContDiff ℝ ∞ X :=
    ((hB.sub (contDiff_const.mul hg)).sub contDiff_const).div_const _
  have hA (q : ℝ × E) : A (Y q) = F q := by
    change (ε * X q, q.2) = F q
    congr 1
    dsimp only [X, F]
    field_simp
  have hY (q : ℝ × E) : Y q = ((F q).1 / ε, (F q).2) := by
    have he := congrArg Prod.fst (hA q)
    change ε * X q = (F q).1 at he
    exact Prod.ext ((eq_div_iff hε.ne').2 ((mul_comm _ _).trans he)) rfl
  have hH' : ContDiffAt ℝ ∞ H' (Y p) := by
    apply ContDiffAt.comp (Y p) _ A.contDiff.contDiffAt
    rwa [hA]
  have hH'p : H' (Y p) = p := by
    change H (A (Y p)) = p
    rwa [hA]
  have hright : Y ∘ H' =ᶠ[𝓝 (Y p)] id := by
    have hcont : Tendsto A (𝓝 (Y p)) (𝓝 (F p)) := hA p ▸ A.continuous.continuousAt
    filter_upwards [hcont.eventually hinv] with w hw
    change F (H' w) = A w at hw
    change Y (H' w) = w
    rw [hY, hw, radialScale_apply]
    exact Prod.ext (mul_div_cancel_left₀ w.1 hε.ne') rfl
  have hjet := h hK hX hd hD hrec hXj hH' hH'p hright hf hM hfM m hm
  have hfun : (fun q : ℝ × E ↦ (f ∘ H') (q.1 / ε, q.2)) = f ∘ H := by
    funext q
    change f (H (A (q.1 / ε, q.2))) = f (H q)
    rw [radialScale_apply]
    congr 2
    exact Prod.ext (mul_div_cancel₀ _ hε.ne') rfl
  have hcomp : ContDiffAt ℝ ∞ (f ∘ H') ((F p).1 / ε, (F p).2) := by
    rw [← hY]
    exact hf.contDiffAt.comp (Y p) hH'
  have hscaled := norm_layerMoving_scaled_jet_le m hε hcomp J v hr hz
  rw [hfun, ← hY] at hscaled
  exact hscaled.trans (mul_le_mul_of_nonneg_right hjet (by positivity))

end NLW
