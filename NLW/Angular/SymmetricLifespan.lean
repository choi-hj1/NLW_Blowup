module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Closed-interval lifespan from a coercive moving energy

For each regularized field, bounded velocity supplies the endpoint limit in the Banach space.
A uniform energy estimate gives the strict margin needed to restart the ODE there.
-/

public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of the time-dependent ODE on a closed interval, with one-sided derivatives at the
endpoints. -/
@[expose] def IsIntervalODESolution (F : ℝ → E → E) (u : ℝ → E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt u (F t (u t)) (Icc a b) t

/-- Local Lipschitz continuity in the state, with a common constant on a neighborhood for all
sufficiently close forward times. Both the neighborhood and the constant may vary with the
starting point and the field. -/
@[expose] def IsForwardLocallyLipschitzOn (F : ℝ → E → E) (T : ℝ) (Ω : Set E) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, ∃ r : ℝ≥0, 0 < r ∧ closedBall x r ⊆ Ω ∧
    ∃ L : ℝ≥0, ∀ s ∈ Icc t (min T (t + r)), LipschitzOnWith L (F s) (closedBall x r)

private theorem local_solution [CompleteSpace E]
    {F : ℝ → E → E} {T a : ℝ} {Ω : Set E} {x : E} {M : ℝ≥0}
    (hc : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Ω))
    (hl : IsForwardLocallyLipschitzOn F T Ω)
    (hb : ∀ t ∈ Icc 0 T, ∀ y ∈ Ω, ‖F t y‖ ≤ M)
    (ha : a ∈ Ico 0 T) (hx : x ∈ Ω) :
    ∃ b ∈ Ioc a T, ∃ u : ℝ → E,
      u a = x ∧ MapsTo u (Icc a b) Ω ∧ IsIntervalODESolution F u a b := by
  obtain ⟨r, hr, hrΩ, L, hL⟩ := hl a ha x hx
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let b := min T (a + (r : ℝ) / ((M : ℝ) + 1))
  have hM : 0 ≤ (M : ℝ) := M.coe_nonneg
  have hden : 0 < (M : ℝ) + 1 := by linarith
  have hab : a < b := lt_min ha.2 (by linarith [div_pos hr' hden])
  have hbT : b ≤ T := min_le_left _ _
  have hbr : b ≤ a + (r : ℝ) :=
    (min_le_right _ _).trans (add_le_add_right
      (div_le_self hr'.le (by linarith : 1 ≤ (M : ℝ) + 1)) a)
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hbT
  have hprod : Icc a b ×ˢ closedBall x (r : ℝ) ⊆ Icc 0 T ×ˢ Ω :=
    prod_mono hsub hrΩ
  have hcont := hc.mono hprod
  let a₀ : Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩
  have hp : IsPicardLindelof F a₀ x r 0 M L := by
    refine ⟨fun t ht ↦ hL t ⟨ht.1, le_min (ht.2.trans hbT) (ht.2.trans hbr)⟩,
      fun y hy ↦ hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht ↦ ⟨ht, hy⟩), fun t ht y hy ↦ hb t (hsub ht) y (hrΩ hy), ?_⟩
    change (M : ℝ) * max (b - a) (a - a) ≤ (r : ℝ) - 0
    rw [sub_self, max_eq_left (sub_nonneg.mpr hab.le), sub_zero]
    have hle : b - a ≤ (r : ℝ) / ((M : ℝ) + 1) := by
      linarith [min_le_right T (a + (r : ℝ) / ((M : ℝ) + 1))]
    calc
      (M : ℝ) * (b - a) ≤ ((M : ℝ) + 1) * (b - a) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hab.le)
      _ ≤ r := by linarith [(le_div_iff₀ hden).1 hle]
  have hx₀ : x ∈ closedBall x ((0 : ℝ≥0) : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨u, hu⟩ := ODE.FunSpace.exists_isFixedPt_next hp hx₀
  have heq : ∀ t ∈ Icc a b, u.compProj t = ODE.picard F a x u.compProj t := by
    intro t ht
    nth_rw 1 [← hu]
    rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.next_apply]
  have hum : MapsTo u.compProj (Icc a b) (closedBall x r) :=
    fun _ _ ↦ u.compProj_mem_closedBall hp.mul_max_le
  refine ⟨b, ⟨hab, hbT⟩, u.compProj, ?_, fun t ht ↦ hrΩ (hum ht), ?_⟩
  · rw [heq _ a₀.property, ODE.picard_apply₀]
  · intro t ht
    exact (ODE.hasDerivWithinAt_picard_Icc a₀.property hcont
      u.continuous_compProj.continuousOn hum x ht).congr_of_mem heq ht

private theorem solution_eqOn
    {F : ℝ → E → E} {T b : ℝ} {Ω : Set E} {u v : ℝ → E}
    (hl : IsForwardLocallyLipschitzOn F T Ω) (hb : b ≤ T)
    (hu : IsIntervalODESolution F u 0 b) (hv : IsIntervalODESolution F v 0 b)
    (hum : MapsTo u (Icc 0 b) Ω) (heq : u 0 = v 0) :
    EqOn u v (Icc 0 b) := by
  have huc := HasDerivWithinAt.continuousOn hu
  have hvc := HasDerivWithinAt.continuousOn hv
  let S := {t | u t = v t}
  have hS : IsClosed (S ∩ Icc 0 b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq huc hvc
  apply hS.Icc_subset_of_forall_mem_nhdsWithin heq
  rintro a ⟨haeq, ha⟩
  have haeq' : u a = v a := haeq
  have hap : a ∈ Icc 0 b := Ico_subset_Icc_self ha
  obtain ⟨r, hr, _, L, hL⟩ := hl a ⟨ha.1, ha.2.trans_le hb⟩ (u a) (hum hap)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have huf : ∀ᶠ t in 𝓝[Icc 0 b] a, u t ∈ ball (u a) r :=
    (huc a hap).eventually (ball_mem_nhds _ hr')
  have hvf : ∀ᶠ t in 𝓝[Icc 0 b] a, v t ∈ ball (u a) r :=
    (hvc a hap).eventually (mem_nhds_iff.2 ⟨_, Subset.rfl, isOpen_ball,
      haeq' ▸ mem_ball_self hr'⟩)
  let d := min b (a + (r : ℝ))
  have had : a < d := lt_min ha.2 (by linarith)
  have hd : Icc a d ⊆ Icc 0 b := Icc_subset_Icc ha.1 (min_le_left _ _)
  have hfilter : 𝓝[≥] a ≤ 𝓝[Icc 0 b] a := by
    rw [← nhdsWithin_Icc_eq_nhdsGE had]
    exact nhdsWithin_mono _ hd
  obtain ⟨c, hac, hc⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset had).1
    ((huf.and hvf).filter_mono hfilter)
  obtain ⟨e, hae, hec⟩ := exists_between hac.1
  have he : Icc a e ⊆ Icc 0 b := (Icc_subset_Icc_right (hec.le.trans hac.2)).trans hd
  have hem : ∀ t ∈ Ico a e, u t ∈ closedBall (u a) r ∧ v t ∈ closedBall (u a) r :=
    fun t ht ↦ ⟨ball_subset_closedBall (hc ⟨ht.1, ht.2.trans hec⟩).1,
      ball_subset_closedBall (hc ⟨ht.1, ht.2.trans hec⟩).2⟩
  have hagree : EqOn u v (Icc a e) :=
    ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ closedBall (u a) r)
      (fun t ht ↦ hL t ⟨ht.1, le_min
        (ht.2.le.trans (hec.le.trans (hac.2.trans ((min_le_left _ _).trans hb))))
        (ht.2.le.trans (hec.le.trans (hac.2.trans (min_le_right _ _))))⟩)
      (huc.mono he)
      (fun t ht ↦ ((hu t (he (Ico_subset_Icc_self ht))).mono he).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun t ht ↦ (hem t ht).1)
      (hvc.mono he)
      (fun t ht ↦ ((hv t (he (Ico_subset_Icc_self ht))).mono he).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun t ht ↦ (hem t ht).2) haeq'
  exact mem_of_superset (Ioo_mem_nhdsGT hae) (Ioo_subset_Icc_self.trans hagree)

private theorem join_solutions
    {F : ℝ → E → E} {a b c : ℝ} {Ω : Set E} {u v : ℝ → E}
    (hab : a ≤ b) (hbc : b ≤ c) (heq : u b = v b)
    (hu : IsIntervalODESolution F u a b) (hv : IsIntervalODESolution F v b c)
    (hum : MapsTo u (Icc a b) Ω) (hvm : MapsTo v (Icc b c) Ω) :
    ∃ w : ℝ → E, EqOn w u (Icc a b) ∧ MapsTo w (Icc a c) Ω ∧
      IsIntervalODESolution F w a c := by
  let w (t : ℝ) := if t ≤ b then u t else v t
  have hwu : EqOn w u (Icc a b) := fun _ ht ↦ ite_eq_left ht.2
  have hwv : EqOn w v (Icc b c) := by
    intro t ht
    by_cases h : t ≤ b
    · obtain rfl := le_antisymm h ht.1
      exact (ite_eq_left h).trans heq
    · exact ite_eq_right h
  refine ⟨w, hwu, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hum.congr hwu.symm).union (hvm.congr hwv.symm)
  · intro t ht
    have hl : ∀ s ∈ Icc a b, HasDerivWithinAt w (F s (w s)) (Icc a b) s := by
      intro s hs
      rw [hwu hs]
      exact (hu s hs).congr_of_mem hwu hs
    have hr : ∀ s ∈ Icc b c, HasDerivWithinAt w (F s (w s)) (Icc b c) s := by
      intro s hs
      rw [hwv hs]
      exact (hv s hs).congr_of_mem hwv hs
    rcases lt_trichotomy t b with h | rfl | h
    · apply (hl t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
      have hn : Icc a c ∩ Iic b ∈ 𝓝[Icc a c] t :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h))
      exact mem_of_superset hn fun _ hs ↦ ⟨hs.1.1, hs.2⟩
    · rw [← Icc_union_Icc_eq_Icc hab hbc]
      exact (hl t ⟨hab, le_rfl⟩).union (hr t ⟨le_rfl, hbc⟩)
    · apply (hr t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
      have hn : Icc a c ∩ Ici b ∈ 𝓝[Icc a c] t :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h))
      exact mem_of_superset hn fun _ hs ↦ ⟨hs.2, hs.1.2⟩

omit [NormedSpace ℝ E] in
private theorem tendsto_endpoint_of_lipschitz [CompleteSpace E]
    {u : ℝ → E} {b : ℝ} {M : ℝ≥0} (hb : 0 < b)
    (hu : LipschitzOnWith M u (Ico 0 b)) :
    ∃ x, Tendsto u (𝓝[Ico 0 b] b) (𝓝 x) := by
  have hfilter : NeBot (𝓝[Ico 0 b] b) := by
    rw [nhdsWithin_Ico_eq_nhdsLT hb]
    infer_instance
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, ?_⟩
  intro ε hε
  let d := ε / (2 * ((M : ℝ) + 1))
  have hM : 0 ≤ (M : ℝ) := M.coe_nonneg
  have hden : 0 < 2 * ((M : ℝ) + 1) := by linarith
  have hd : 0 < d := div_pos hε hden
  refine ⟨u '' (Ico 0 b ∩ ball b d), ?_, ?_⟩
  · rw [Filter.mem_map]
    have hn : Ico 0 b ∩ ball b d ∈ 𝓝[Ico 0 b] b :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hd))
    exact mem_of_superset hn fun _ ht ↦ mem_image_of_mem u ht
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hdist : dist s t < 2 * d := by
      have hsb := mem_ball.mp hs.2
      have htb := mem_ball.mp ht.2
      linarith [dist_triangle_right s t b]
    calc
      dist (u s) (u t) ≤ (M : ℝ) * dist s t := hu.dist_le_mul s hs.1 t ht.1
      _ ≤ ((M : ℝ) + 1) * dist s t :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((M : ℝ) + 1) * (2 * d) :=
        mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := by dsimp [d]; field_simp

/-- A closed trapping set strictly inside the local ODE domain allows continuation up to the
prescribed time. Bounded velocity on the domain gives the endpoint limit for the fixed field. -/
theorem exists_interval_ode_of_closed_trapping [CompleteSpace E]
    {F : ℝ → E → E} {T : ℝ} {Ω K : Set E} {x₀ : E} {M : ℝ≥0}
    (hT : 0 < T) (hx₀ : x₀ ∈ Ω) (hK : IsClosed K) (hKΩ : K ⊆ Ω)
    (hc : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Ω))
    (hl : IsForwardLocallyLipschitzOn F T Ω)
    (hb : ∀ t ∈ Icc 0 T, ∀ y ∈ Ω, ‖F t y‖ ≤ M)
    (htrap : ∀ b ∈ Ioc 0 T, ∀ u : ℝ → E, u 0 = x₀ → MapsTo u (Icc 0 b) Ω →
      IsIntervalODESolution F u 0 b → MapsTo u (Icc 0 b) K) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ MapsTo u (Icc 0 T) K ∧ IsIntervalODESolution F u 0 T := by
  classical
  let S := {b ∈ Ioc (0 : ℝ) T | ∃ u : ℝ → E,
    u 0 = x₀ ∧ MapsTo u (Icc 0 b) Ω ∧ IsIntervalODESolution F u 0 b}
  obtain ⟨a, ha, hsol⟩ := local_solution hc hl hb ⟨le_rfl, hT⟩ hx₀
  have haS : a ∈ S := ⟨ha, hsol⟩
  have hne : S.Nonempty := ⟨a, haS⟩
  have hbd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let b := sSup S
  have hbT : b ≤ T := csSup_le hne fun _ ht ↦ ht.1.2
  have hb₀ : 0 < b := ha.1.trans_le (le_csSup hbd haS)
  have hfamily : ∀ t ∈ Ico 0 b, ∃ c > t, c ∈ S ∧ ∃ u : ℝ → E,
      u 0 = x₀ ∧ MapsTo u (Icc 0 c) Ω ∧ IsIntervalODESolution F u 0 c := by
    intro t ht
    obtain ⟨c, hcS, hct⟩ := exists_lt_of_lt_csSup hne ht.2
    exact ⟨c, hct, hcS, hcS.2⟩
  choose c hct hcS v hv₀ hvm hvd using hfamily
  let u (t : ℝ) : E := if ht : t ∈ Ico 0 b then v t ht t else x₀
  have hmatch {c' : ℝ} (hc' : c' ∈ S) {v' : ℝ → E} (hv'₀ : v' 0 = x₀)
      (hv'm : MapsTo v' (Icc 0 c') Ω) (hv'd : IsIntervalODESolution F v' 0 c') :
      EqOn u v' (Ico 0 b ∩ Icc 0 c') := by
    intro t ht
    rw [show u t = v t ht.1 t from dite_eq_left ht.1]
    let d := min (c t ht.1) c'
    have h₁ : Icc 0 d ⊆ Icc 0 (c t ht.1) := Icc_subset_Icc_right (min_le_left _ _)
    have h₂ : Icc 0 d ⊆ Icc 0 c' := Icc_subset_Icc_right (min_le_right _ _)
    exact solution_eqOn hl ((min_le_right _ _).trans hc'.1.2)
      (fun s hs ↦ (hvd t ht.1 s (h₁ hs)).mono h₁)
      (fun s hs ↦ (hv'd s (h₂ hs)).mono h₂)
      ((hvm t ht.1).mono_left h₁) ((hv₀ t ht.1).trans hv'₀.symm)
      ⟨ht.1.1, le_min (hct t ht.1).le ht.2.2⟩
  have huK : MapsTo u (Ico 0 b) K := by
    intro t ht
    rw [show u t = v t ht t from dite_eq_left ht]
    exact htrap _ (hcS t ht).1 _ (hv₀ t ht) (hvm t ht) (hvd t ht) ⟨ht.1, (hct t ht).le⟩
  have hzu : u 0 = x₀ := by
    have hz : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl, hb₀⟩
    exact (dite_eq_left hz).trans (hv₀ 0 hz)
  have huL : LipschitzOnWith M u (Ico 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    suffices hordered : ∀ s ∈ Ico 0 b, ∀ t ∈ Ico 0 b, s ≤ t →
        dist (u s) (u t) ≤ (M : ℝ) * dist s t by
      intro s hs t ht
      rcases le_total s t with h | h
      · exact hordered s hs t ht h
      · simpa only [dist_comm] using hordered t ht s hs h
    intro s hs t ht hst
    have hseg : Icc s t ⊆ Icc 0 (c t ht) := Icc_subset_Icc hs.1 (hct t ht).le
    have hnorm := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr ↦ (hvd t ht r (hseg hr)).mono hseg)
      (fun r hr ↦ hb r ((Icc_subset_Icc_right (hcS t ht).1.2)
        (hseg (Ico_subset_Icc_self hr))) _ (hvm t ht (hseg (Ico_subset_Icc_self hr))))
      t (right_mem_Icc.2 hst)
    have hmatch' := hmatch (hcS t ht) (hv₀ t ht) (hvm t ht) (hvd t ht)
    rw [dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst),
      dist_comm (u s) (u t), dist_eq_norm,
      hmatch' ⟨hs, hseg (left_mem_Icc.2 hst)⟩,
      hmatch' ⟨ht, hseg (right_mem_Icc.2 hst)⟩]
    exact hnorm
  obtain ⟨x, hx⟩ := tendsto_endpoint_of_lipschitz hb₀ huL
  have hfilter : NeBot (𝓝[Ico 0 b] b) := by
    rw [nhdsWithin_Ico_eq_nhdsLT hb₀]
    infer_instance
  have hi : Ico 0 b ∈ 𝓝[Ico 0 b] b := self_mem_nhdsWithin
  have hxK : x ∈ K := hK.mem_of_tendsto hx (mem_of_superset hi fun _ ht ↦ huK ht)
  let w (t : ℝ) := if t = b then x else u t
  have hwu : EqOn w u (Ico 0 b) := fun _ ht ↦ ite_eq_right ht.2.ne
  have hw₀ : w 0 = x₀ := (hwu ⟨le_rfl, hb₀⟩).trans hzu
  have hwK : MapsTo w (Icc 0 b) K := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · simpa only [w, ite_true] using hxK
    · rw [hwu ⟨ht.1, h⟩]
      exact huK ⟨ht.1, h⟩
  have hwc : ContinuousOn w (Icc 0 b) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · rw [← insert_right_Ico hb₀.le, continuousWithinAt_insert_self]
      change Tendsto w (𝓝[Ico 0 b] b) (𝓝 (w b))
      rw [show w b = x from ite_eq_left rfl]
      exact hx.congr' (mem_of_superset hi fun _ hs ↦ (hwu hs).symm)
    · apply ContinuousWithinAt.mono_of_mem_nhdsWithin
        ((huL.continuousOn.congr hwu) t ⟨ht.1, h⟩)
      have hn : Icc 0 b ∩ Iio b ∈ 𝓝[Icc 0 b] t :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))
      exact mem_of_superset hn fun _ hs ↦ ⟨hs.1.1, hs.2⟩
  have hwΩ : MapsTo w (Icc 0 b) Ω := fun _ ht ↦ hKΩ (hwK ht)
  have hcont := hc.mono (prod_mono (Icc_subset_Icc_right hbT) (Subset.rfl : Ω ⊆ Ω))
  have hpic : EqOn w (ODE.picard F 0 x₀ w) (Icc 0 b) := by
    have hsub : EqOn w (ODE.picard F 0 x₀ w) (Ico 0 b) := by
      intro t ht
      have hseg : Icc 0 t ⊆ Icc 0 (c t ht) := Icc_subset_Icc_right (hct t ht).le
      have hwt : EqOn w (v t ht) (Icc 0 t) := fun s hs ↦
        (hwu ⟨hs.1, hs.2.trans_lt ht.2⟩).trans
          (hmatch (hcS t ht) (hv₀ t ht) (hvm t ht) (hvd t ht)
            ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, hseg hs⟩)
      have hderiv : ∀ s ∈ Icc 0 t, HasDerivWithinAt w (F s (w s)) (Icc 0 t) s := by
        intro s hs
        rw [hwt hs]
        exact ((hvd t ht s (hseg hs)).mono hseg).congr_of_mem hwt hs
      have hst : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2.le
      have he := ODE.picard_eq_of_hasDerivAt
        (f := F) (α := w) (t₀ := 0) (t := t) (u := Ω)
      rw [uIcc_of_le ht.1] at he
      rw [← hw₀]
      exact (he (hcont.mono (prod_mono hst (Subset.rfl : Ω ⊆ Ω))) hderiv
        (hwΩ.mono_left hst)).symm
    have hpc : ContinuousOn (ODE.picard F 0 x₀ w) (Icc 0 b) :=
      HasDerivWithinAt.continuousOn (fun _ ht ↦
        ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.2 hb₀.le) hcont hwc hwΩ x₀ ht)
    have hclosed : IsClosed {t ∈ Icc 0 b | w t = ODE.picard F 0 x₀ w t} :=
      isClosed_Icc.isClosed_eq hwc hpc
    have hsubset : closure (Ico 0 b) ⊆ {t ∈ Icc 0 b | w t = ODE.picard F 0 x₀ w t} :=
      closure_minimal (fun t ht ↦ ⟨Ico_subset_Icc_self ht, hsub ht⟩) hclosed
    rw [closure_Ico hb₀.ne] at hsubset
    exact fun _ ht ↦ (hsubset ht).2
  have hwd : IsIntervalODESolution F w 0 b := fun t ht ↦
    (ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.2 hb₀.le) hcont hwc hwΩ x₀ ht).congr_of_mem hpic ht
  rcases hbT.eq_or_lt with h | h
  · rw [← h]
    exact ⟨w, hw₀, hwK, hwd⟩
  · obtain ⟨d, hd, z, hz₀, hzm, hzd⟩ :=
      local_solution hc hl hb ⟨hb₀.le, h⟩ (hwΩ (right_mem_Icc.2 hb₀.le))
    obtain ⟨q, hqw, hqm, hqd⟩ :=
      join_solutions hb₀.le hd.1.le hz₀.symm hwd hzd hwΩ hzm
    have hdS : d ∈ S := ⟨⟨hb₀.trans hd.1, hd.2⟩, q,
      (hqw (left_mem_Icc.2 hb₀.le)).trans hw₀, hqm, hqd⟩
    exact (hd.1.not_ge (le_csSup hbd hdS)).elim

/-- A scalar energy with an affine differential upper bound obeys the Grönwall estimate
on the whole closed interval. -/
theorem energy_le_gronwallBound
    {g g' : ℝ → ℝ} {b δ κ A : ℝ} (h₀ : g 0 ≤ δ)
    (hd : ∀ t ∈ Icc 0 b, HasDerivWithinAt g (g' t) (Icc 0 b) t)
    (hle : ∀ t ∈ Ico 0 b, g' t ≤ κ * g t + A) :
    ∀ t ∈ Icc 0 b, g t ≤ gronwallBound δ κ A t := by
  intro t ht
  simpa only [sub_zero] using
    le_gronwallBound_of_liminf_deriv_right_le (HasDerivWithinAt.continuousOn hd)
      (fun s hs r hr ↦ by
        have hright := (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hs)
        simpa only [slope_def_field, smul_eq_mul, div_eq_mul_inv, mul_comm] using
          hright.liminf_right_slope_le hr)
      h₀ hle t ht

/-- A family of regularized ODEs in a real Banach space has a common positive closed-interval
lifespan when a moving energy controls the squared norm and satisfies a uniform affine
differential bound along trajectories in the ball. The lifespan is chosen using only the time
horizon, the energy constants, and the ball radius. The velocity bounds and local Lipschitz
constants can depend on the regularization parameter. -/
theorem exists_uniform_lifespan_of_coercive_energy
    [CompleteSpace E] {ι : Type*} {F : ι → ℝ → E → E} {energy : ι → ℝ → E → ℝ}
    {x₀ : E} {T₀ R c δ κ A : ℝ}
    (hT₀ : 0 < T₀) (hx₀ : x₀ ∈ ball (0 : E) R) (hc : 0 < c)
    (hmargin : δ < c * R ^ 2)
    (hcont : ∀ τ, ContinuousOn (uncurry (F τ)) (Icc 0 T₀ ×ˢ ball (0 : E) R))
    (hlip : ∀ τ, IsForwardLocallyLipschitzOn (F τ) T₀ (ball (0 : E) R))
    (hbounded : ∀ τ, ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T₀, ∀ x ∈ ball (0 : E) R, ‖F τ t x‖ ≤ M)
    (hinit : ∀ τ, energy τ 0 x₀ ≤ δ)
    (hcoercive : ∀ τ, ∀ t ∈ Icc 0 T₀, ∀ x ∈ ball (0 : E) R,
      c * ‖x‖ ^ 2 ≤ energy τ t x)
    (henergy : ∀ τ, ∀ b ∈ Ioc 0 T₀, ∀ u : ℝ → E,
      u 0 = x₀ → MapsTo u (Icc 0 b) (ball (0 : E) R) → IsIntervalODESolution (F τ) u 0 b →
      ∃ g' : ℝ → ℝ, (∀ t ∈ Icc 0 b,
        HasDerivWithinAt (fun s ↦ energy τ s (u s)) (g' t) (Icc 0 b) t) ∧
        ∀ t ∈ Ico 0 b, g' t ≤ κ * energy τ t (u t) + A) :
    ∃ T ∈ Ioc 0 T₀, (∀ t ∈ Icc 0 T, gronwallBound δ κ A t < c * R ^ 2) ∧
      ∀ τ, ∃ u : ℝ → E, u 0 = x₀ ∧ MapsTo u (Icc 0 T) (ball (0 : E) R) ∧
        IsIntervalODESolution (F τ) u 0 T ∧
        ∀ t ∈ Icc 0 T, energy τ t (u t) ≤ gronwallBound δ κ A t := by
  let B := (δ + c * R ^ 2) / 2
  have hδB : δ < B := by dsimp [B]; linarith
  have hBR : B < c * R ^ 2 := by dsimp [B]; linarith
  have hg : ContinuousAt (gronwallBound δ κ A) 0 :=
    (hasDerivAt_gronwallBound δ κ A 0).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), gronwallBound δ κ A t < B :=
    hg.eventually_lt continuousAt_const (by rwa [gronwallBound_x0])
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let T := min T₀ (r / 2)
  have hT : 0 < T := lt_min hT₀ (by linarith)
  have hTT₀ : T ≤ T₀ := min_le_left _ _
  have hTB : ∀ t ∈ Icc 0 T, gronwallBound δ κ A t < B := by
    intro t ht
    apply hsmall
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_right T₀ (r / 2)).trans_lt (by linarith))
  refine ⟨T, ⟨hT, hTT₀⟩, fun t ht ↦ (hTB t ht).trans hBR, ?_⟩
  intro τ
  let K := {x : E | c * ‖x‖ ^ 2 ≤ B}
  have hclosed : IsClosed K :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2)) continuous_const
  have hK : K ⊆ ball (0 : E) R := by
    intro x hx
    have hx' : c * ‖x‖ ^ 2 ≤ B := hx
    have hR := pos_of_mem_ball hx₀
    rw [mem_ball, dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mp
      ((mul_lt_mul_iff_right₀ hc).mp (hx'.trans_lt hBR))
  have hlipT : IsForwardLocallyLipschitzOn (F τ) T (ball (0 : E) R) := by
    intro s hs x hx
    obtain ⟨a, ha, hsub, L, hL⟩ := hlip τ s ⟨hs.1, hs.2.trans_le hTT₀⟩ x hx
    exact ⟨a, ha, hsub, L, fun t ht ↦ hL t
      ⟨ht.1, ht.2.trans (min_le_min_right _ hTT₀)⟩⟩
  have hest : ∀ b ∈ Ioc 0 T, ∀ u : ℝ → E, u 0 = x₀ →
      MapsTo u (Icc 0 b) (ball (0 : E) R) → IsIntervalODESolution (F τ) u 0 b →
      ∀ t ∈ Icc 0 b, energy τ t (u t) ≤ gronwallBound δ κ A t := by
    intro b hb u hu₀ hum hud
    obtain ⟨g', hgd, hgle⟩ := henergy τ b ⟨hb.1, hb.2.trans hTT₀⟩ u hu₀ hum hud
    exact energy_le_gronwallBound (g := fun s ↦ energy τ s (u s))
      (by simpa only [hu₀] using hinit τ) hgd hgle
  have htrap : ∀ b ∈ Ioc 0 T, ∀ u : ℝ → E, u 0 = x₀ →
      MapsTo u (Icc 0 b) (ball (0 : E) R) → IsIntervalODESolution (F τ) u 0 b →
      MapsTo u (Icc 0 b) K := by
    intro b hb u hu₀ hum hud t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hb.2⟩
    exact (hcoercive τ t ⟨htT.1, htT.2.trans hTT₀⟩ _ (hum ht)).trans
      ((hest b hb u hu₀ hum hud t ht).trans (hTB t htT).le)
  obtain ⟨M, hM⟩ := hbounded τ
  obtain ⟨u, hu₀, huK, hud⟩ := exists_interval_ode_of_closed_trapping hT hx₀ hclosed hK
    ((hcont τ).mono (prod_mono (Icc_subset_Icc_right hTT₀) Subset.rfl)) hlipT
    (fun t ht ↦ hM t ⟨ht.1, ht.2.trans hTT₀⟩) htrap
  have hum : MapsTo u (Icc 0 T) (ball (0 : E) R) := fun _ ht ↦ hK (huK ht)
  exact ⟨u, hu₀, hum, hud, hest T ⟨hT, le_rfl⟩ u hu₀ hum hud⟩

end NLW
