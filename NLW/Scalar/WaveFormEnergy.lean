module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Wave energy on a form domain

The displacement is differentiated in the form domain and the velocity in the
ambient inner product space. The transport of the displacement has a lift at
the time of the identity, and the stiffness is paired only at that displacement.
For a Sobolev application the form domain can be `H¹` and the ambient space
`L²`, with the stiffness computed on a displacement in `H²`.
-/

public section

open Set Filter
open scoped InnerProductSpace Topology

namespace NLW

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem tendsto_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ℝ}
    {f : ℝ → E →L[ℝ] F} {g : ℝ → E} {L : E →L[ℝ] F} {y : E}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun t ↦ f t (g t)) l (𝓝 (L y)) :=
  isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (hf.prodMk_nhds hg)

/-- Differentiate a time-dependent bilinear form on the diagonal of a curve.
The time derivative of the form is taken with the two arguments frozen. -/
theorem hasDerivAt_form_diag {A : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {u : ℝ → V}
    {s d : ℝ} {x : V} (hA : ContinuousAt A s) (hu : HasDerivAt u x s)
    (hd : HasDerivAt (fun t ↦ A t (u s) (u s)) d s) :
    HasDerivAt (fun t ↦ A t (u t) (u t)) (d + A s x (u s) + A s (u s) x) s := by
  have hAu : Tendsto A (𝓝[≠] s) (𝓝 (A s)) := hA.tendsto.mono_left nhdsWithin_le_nhds
  have huc : Tendsto u (𝓝[≠] s) (𝓝 (u s)) :=
    hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft := tendsto_clm_apply (tendsto_clm_apply hAu hu.tendsto_slope) huc
  have hright := tendsto_clm_apply
    (tendsto_clm_apply hAu (tendsto_const_nhds (x := u s))) hu.tendsto_slope
  refine hasDerivAt_iff_tendsto_slope.mpr
    (((hd.tendsto_slope.add hleft).add hright).congr' ?_)
  apply Eventually.of_forall
  intro t
  simp only [slope_def_module, map_smul, map_sub, IsSMulApply.smul_apply,
    IsSubApply.sub_apply, smul_eq_mul]
  ring

/-- The squared wave energy with a zeroth-order displacement term. -/
@[expose] def waveFormSquaredEnergy (i : V →L[ℝ] H)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (x : V) (y : H) : ℝ :=
  ‖i x‖ ^ 2 + A x x + ‖y‖ ^ 2

/-- The first-order equations give a squared-energy derivative. The lift
`Tu` is used only at the current displacement. The stiffness pairing at
that displacement cancels the form term involving the current velocity. -/
theorem hasDerivAt_waveFormSquaredEnergy
    {i : V →L[ℝ] H} {A : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {T : V →ₗ[ℝ] H}
    {u : ℝ → V} {v : ℝ → H} {s d : ℝ} {w Tu r : V} {m g : H}
    (hA : ContinuousAt A s) (hdir : HasDerivAt (fun t ↦ A t (u s) (u s)) d s)
    (hsymm : ∀ x y, A s x y = A s y x)
    (hskew : ∀ x y, ⟪i x, T y⟫_ℝ + ⟪T x, i y⟫_ℝ = 0)
    (hw : v s = i w) (hTu : i Tu = T (u s))
    (hM : ∀ y, ⟪i y, m⟫_ℝ = A s (u s) y)
    (hu : HasDerivAt u (w - Tu + r) s) (hv : HasDerivAt v (-T w - m + g) s) :
    HasDerivAt (fun t ↦ waveFormSquaredEnergy i (A t) (u t) (v t))
      (d - 2 * A s (u s) Tu + 2 * ⟪i (u s), v s⟫_ℝ +
        2 * (⟪i (u s), i r⟫_ℝ + A s (u s) r) + 2 * ⟪v s, g⟫_ℝ) s := by
  have hiu : HasDerivAt (fun t ↦ i (u t)) (i (w - Tu + r)) s := by
    simpa using (hasDerivAt_const s i).clm_apply hu
  have hdiag := hasDerivAt_form_diag hA hu hdir
  have hskew_diag (x : V) : ⟪i x, T x⟫_ℝ = 0 := by
    have h := hskew x x
    have hswap : ⟪T x, i x⟫_ℝ = ⟪i x, T x⟫_ℝ := real_inner_comm _ _
    rw [hswap] at h
    linarith only [h]
  refine ((hiu.norm_sq.add hdiag).add hv.norm_sq).congr_deriv ?_
  simp only [hw, map_add, map_sub, IsAddApply.add_apply, IsSubApply.sub_apply,
    inner_add_right, inner_sub_right, inner_neg_right, hTu, hskew_diag, hM,
    hsymm w (u s), hsymm Tu (u s), hsymm r (u s)]
  ring

/-- A growth constant for the squared energy. The two lower-order terms
share a bound `R`, and `K` bounds the diagonal form pairing with transport. -/
@[expose] noncomputable def waveFormGrowthRate (i : V →L[ℝ] H) (c Λ L K R : ℝ) : ℝ :=
  (L + 2 * K) * c ^ 2 + 2 + 2 * (‖i‖ + Λ * c + 1) * R * (c + 1)

private theorem wave_form_derivative_bound {i : V →L[ℝ] H}
    {A : V →L[ℝ] V →L[ℝ] ℝ} {x Tu r : V} {v g : H} {d c Λ L K R : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hA : 0 ≤ A x x) (hΛ : ‖A‖ ≤ Λ)
    (hEll : ‖x‖ ^ 2 ≤ c ^ 2 * (‖i x‖ ^ 2 + A x x))
    (hd : |d| ≤ L * ‖x‖ ^ 2) (hcomm : |A x Tu| ≤ K * ‖x‖ ^ 2)
    (hr : ‖r‖ ≤ R * (‖x‖ + ‖v‖)) (hg : ‖g‖ ≤ R * (‖x‖ + ‖v‖)) :
    d - 2 * A x Tu + 2 * ⟪i x, v⟫_ℝ +
        2 * (⟪i x, i r⟫_ℝ + A x r) + 2 * ⟪v, g⟫_ℝ ≤
      waveFormGrowthRate i c Λ L K R * waveFormSquaredEnergy i A x v := by
  let e := Real.sqrt (waveFormSquaredEnergy i A x v)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have heq : e ^ 2 = waveFormSquaredEnergy i A x v :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) hA) (sq_nonneg _))
  have hmass_sq : ‖i x‖ ^ 2 ≤ e ^ 2 := by
    rw [heq, waveFormSquaredEnergy]
    exact (le_add_of_nonneg_right hA).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hv_sq : ‖v‖ ^ 2 ≤ e ^ 2 := by
    rw [heq, waveFormSquaredEnergy]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) hA)
  have hx_sq : ‖x‖ ^ 2 ≤ (c * e) ^ 2 := by
    rw [mul_pow, heq, waveFormSquaredEnergy]
    exact hEll.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  have hi := (sq_le_sq₀ (norm_nonneg (i x)) he).mp hmass_sq
  have hv := (sq_le_sq₀ (norm_nonneg v) he).mp hv_sq
  have hx := (sq_le_sq₀ (norm_nonneg x) (mul_nonneg hc he)).mp hx_sq
  have hΛ₀ := A.opNorm_nonneg.trans hΛ
  have hdir := (le_abs_self d).trans (hd.trans (mul_le_mul_of_nonneg_left hx_sq hL))
  have htransport := (neg_le_abs (A x Tu)).trans
    (hcomm.trans (mul_le_mul_of_nonneg_left hx_sq hK))
  have hmass : ⟪i x, v⟫_ℝ ≤ e ^ 2 := by
    rw [pow_two]
    exact (real_inner_le_norm _ _).trans (mul_le_mul hi hv (norm_nonneg _) he)
  have hbound := mul_le_mul_of_nonneg_left (add_le_add hx hv) hR
  have hr' := hr.trans hbound
  have hg' := hg.trans hbound
  have hinner : ⟪i x, i r⟫_ℝ ≤ e * (‖i‖ * (R * (c * e + e))) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul hi ((i.le_opNorm r).trans (mul_le_mul_of_nonneg_left hr' i.opNorm_nonneg))
        (norm_nonneg _) he)
  have hform : A x r ≤ Λ * (c * e) * (R * (c * e + e)) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact A.le_of_opNorm₂_le_of_le hΛ hx hr'
  have hforce : ⟪v, g⟫_ℝ ≤ e * (R * (c * e + e)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hv hg' (norm_nonneg _) he)
  calc
    _ ≤ L * (c * e) ^ 2 + 2 * (K * (c * e) ^ 2) + 2 * e ^ 2 +
        2 * (e * (‖i‖ * (R * (c * e + e))) + Λ * (c * e) * (R * (c * e + e))) +
        2 * (e * (R * (c * e + e))) := by
      rw [sub_eq_add_neg, ← mul_neg]
      exact add_le_add (add_le_add (add_le_add
        (add_le_add hdir (mul_le_mul_of_nonneg_left htransport two_pos.le))
        (mul_le_mul_of_nonneg_left hmass two_pos.le))
        (mul_le_mul_of_nonneg_left (add_le_add hinner hform) two_pos.le))
        (mul_le_mul_of_nonneg_left hforce two_pos.le)
    _ = _ := by rw [← heq, waveFormGrowthRate]; ring

private theorem le_exp_mul_of_energy_deriv_le {E : ℝ → ℝ} {a b C : ℝ}
    (hE : ContinuousOn E (Icc a b))
    (hD : ∀ s ∈ Ioo a b, ∃ d, HasDerivAt E d s ∧ d ≤ C * E s) :
    ∀ t ∈ Icc a b, E t ≤ Real.exp (C * (t - a)) * E a := by
  let f (s : ℝ) := Real.exp (-(C * (s - a)))
  have hf : Continuous f :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg)
  have hf' (s : ℝ) : HasDerivAt f (-(C * f s)) s := by
    simpa only [f, id_eq, mul_one, neg_mul, mul_comm, Pi.neg_apply] using
      ((((hasDerivAt_id s).sub_const a).const_mul C).neg.exp)
  have hprod (s : ℝ) (hs : s ∈ Ioo a b) :
      ∃ d, HasDerivAt (fun t ↦ f t * E t) d s ∧ d ≤ 0 := by
    obtain ⟨d, hd, hle⟩ := hD s hs
    refine ⟨_, (hf' s).mul hd, ?_⟩
    calc
      _ = f s * (d - C * E s) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)
  have hanti : AntitoneOn (fun t ↦ f t * E t) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hf.continuousOn.mul hE)
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_, hd, _⟩ := hprod s hs
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_, hd, hle⟩ := hprod s hs
      change deriv (fun t ↦ f t * E t) s ≤ 0
      rwa [hd.deriv]
  intro t ht
  have hle := hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hdiv : E t / Real.exp (C * (t - a)) ≤ E a := by
    simpa only [f, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul,
      Real.exp_neg, ← div_eq_inv_mul, div_one] using hle
  exact (div_le_iff₀ (Real.exp_pos _)).mp hdiv |>.trans_eq (mul_comm _ _)

section Forward

variable {i : V →L[ℝ] H} {A : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
  {T : ℝ → V →ₗ[ℝ] H} {u w Tu r : ℝ → V} {v m g : ℝ → H} {d : ℝ → ℝ}
  {a b c Λ L K R : ℝ}
  (hc : 0 ≤ c) (hL : 0 ≤ L) (hK : 0 ≤ K) (hR : 0 ≤ R)
  (hA : ContinuousOn A (Icc a b)) (hu : ContinuousOn u (Icc a b))
  (hv : ContinuousOn v (Icc a b))
  (hnonneg : ∀ s ∈ Icc a b, 0 ≤ A s (u s) (u s))
  (hEll : ∀ s ∈ Icc a b, ‖u s‖ ^ 2 ≤ c ^ 2 * (‖i (u s)‖ ^ 2 + A s (u s) (u s)))
  (hΛ : ∀ s ∈ Ioo a b, ‖A s‖ ≤ Λ)
  (hdir : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ A t (u s) (u s)) (d s) s)
  (hd : ∀ s ∈ Ioo a b, |d s| ≤ L * ‖u s‖ ^ 2)
  (hcomm : ∀ s ∈ Ioo a b, |A s (u s) (Tu s)| ≤ K * ‖u s‖ ^ 2)
  (hsymm : ∀ s ∈ Ioo a b, ∀ x y, A s x y = A s y x)
  (hskew : ∀ s ∈ Ioo a b, ∀ x y, ⟪i x, T s y⟫_ℝ + ⟪T s x, i y⟫_ℝ = 0)
  (hw : ∀ s ∈ Ioo a b, v s = i (w s))
  (hTu : ∀ s ∈ Ioo a b, i (Tu s) = T s (u s))
  (hM : ∀ s ∈ Ioo a b, ∀ y, ⟪i y, m s⟫_ℝ = A s (u s) y)
  (hr : ∀ s ∈ Ioo a b, ‖r s‖ ≤ R * (‖u s‖ + ‖v s‖))
  (hg : ∀ s ∈ Ioo a b, ‖g s‖ ≤ R * (‖u s‖ + ‖v s‖))
  (hu' : ∀ s ∈ Ioo a b, HasDerivAt u (w s - Tu s + r s) s)
  (hv' : ∀ s ∈ Ioo a b, HasDerivAt v (-T s (w s) - m s + g s) s)

include hc hL hK hR hA hu hv hnonneg hEll hΛ hdir hd hcomm hsymm hskew hw hTu hM hr hg hu' hv'

/-- The first-order equations and form bounds give forward exponential control
of the squared energy on a closed interval. -/
theorem waveFormSquaredEnergy_le_forward_exp :
    ∀ t ∈ Icc a b, waveFormSquaredEnergy i (A t) (u t) (v t) ≤
      Real.exp (waveFormGrowthRate i c Λ L K R * (t - a)) *
        waveFormSquaredEnergy i (A a) (u a) (v a) := by
  apply le_exp_mul_of_energy_deriv_le
  · have hiu := i.continuous.comp_continuousOn hu
    exact ((hiu.norm.pow 2).add ((hA.clm_apply hu).clm_apply hu)).add (hv.norm.pow 2)
  · intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hAs : ContinuousAt A s := (hA s hs').continuousAt (Icc_mem_nhds hs.1 hs.2)
    exact ⟨_, hasDerivAt_waveFormSquaredEnergy hAs (hdir s hs) (hsymm s hs)
      (hskew s hs) (hw s hs) (hTu s hs) (hM s hs) (hu' s hs) (hv' s hs),
      wave_form_derivative_bound hc hL hK hR (hnonneg s hs') (hΛ s hs) (hEll s hs')
        (hd s hs) (hcomm s hs) (hr s hs) (hg s hs)⟩

/-- Zero initial displacement and velocity imply vanishing on the forward
interval, including both endpoint traces. -/
theorem waveForm_eq_zero_on_of_zero_initial (hua : u a = 0) (hva : v a = 0) :
    ∀ t ∈ Icc a b, u t = 0 ∧ v t = 0 := by
  intro t ht
  have hle := waveFormSquaredEnergy_le_forward_exp hc hL hK hR hA hu hv hnonneg hEll hΛ
    hdir hd hcomm hsymm hskew hw hTu hM hr hg hu' hv' t ht
  have hazero : waveFormSquaredEnergy i (A a) (u a) (v a) = 0 := by
    simp only [hua, hva, waveFormSquaredEnergy, map_zero, norm_zero, zero_pow two_ne_zero, add_zero]
  rw [hazero, mul_zero, waveFormSquaredEnergy] at hle
  have hfirst := (le_add_of_nonneg_right (sq_nonneg ‖v t‖)).trans hle
  have hx : ‖u t‖ ^ 2 ≤ 0 :=
    (hEll t ht).trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hfirst)
  have hy : ‖v t‖ ^ 2 ≤ 0 :=
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg ‖i (u t)‖) (hnonneg t ht))).trans hle
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg _)))⟩

/-- A zero past interval supplies the two zero traces for forward uniqueness. -/
theorem waveForm_eq_zero_on_of_zero_past {p : ℝ} (hpa : p ≤ a)
    (hpast : ∀ t ∈ Icc p a, u t = 0 ∧ v t = 0) :
    ∀ t ∈ Icc p b, u t = 0 ∧ v t = 0 := by
  have ha := hpast a (right_mem_Icc.mpr hpa)
  have hforward := waveForm_eq_zero_on_of_zero_initial hc hL hK hR hA hu hv hnonneg hEll hΛ
    hdir hd hcomm hsymm hskew hw hTu hM hr hg hu' hv' ha.1 ha.2
  intro t ht
  rcases Icc_subset_Icc_union_Icc (b := a) ht with hp | hf
  · exact hpast t hp
  · exact hforward t hf

end Forward

end NLW
