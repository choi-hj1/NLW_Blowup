module

public import NLW.Acoustic.FiniteNonlinearTrace
public import NLW.Acoustic.ShiftedHigherNormalLimits
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Angular.SymmetricCompact
import all NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Acoustic.ShiftedOuterSystemRealization

/-! # Compactness of the state-dependent acoustic Galerkin trajectories -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem compact_closure_range_of_uniform_projection
    {S : Set H} {R : ℝ} (hS : ∀ x ∈ S, ‖x‖ ≤ R)
    (htail : ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ x ∈ S,
      ‖x - (shiftedAcousticTrial M).starProjection x‖ < ε) :
    IsCompact (closure S) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := htail (ε / 2) (half_pos hε)
  let V := shiftedAcousticTrial M
  let K := (Subtype.val : V → H) '' closedBall (0 : V) R
  have hK : IsCompact K := (isCompact_closedBall _ _).image continuous_subtypeVal
  obtain ⟨A, _, hA, hnet⟩ := hK.finite_cover_balls (half_pos hε)
  refine ⟨A, hA, fun x hx => ?_⟩
  let y := V.orthogonalProjectionOnto x
  have hy : (y : H) ∈ K := by
    refine ⟨y, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact (V.norm_starProjection_apply_le x).trans (hS x hx)
  obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.mp (hnet hy)
  refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  rw [mem_ball] at hzy ⊢
  have hxy : dist x (y : H) < ε / 2 := by
    simpa only [dist_eq_norm, Submodule.starProjection_apply, y, V] using hM x hx
  exact (dist_triangle x (y : H) z).trans_lt ((add_lt_add hxy hzy).trans_eq (add_halves ε))

private theorem exists_subseq_tendstoUniformlyOn_of_compact_section_range
    {a b : ℝ} (hab : a ≤ b) (u : ℕ → ℝ → H) {L : ℝ≥0}
    (hL : ∀ n, LipschitzOnWith L (u n) (Icc a b))
    {K : Set H} (hK : IsCompact K)
    (huK : ∀ n t, t ∈ Icc a b → u n t ∈ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ℝ → H,
      TendstoUniformlyOn (fun n t => u (φ n) t) U atTop (Icc a b) := by
  classical
  let I := Icc a b
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (n : ℕ) : I →ᵇ K :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => ⟨u n t, huK n t t.property⟩, (hL n).continuousOn.domRestrict.subtype_mk _⟩
  have hgl (n : ℕ) : LipschitzWith L (g n) :=
    LipschitzWith.of_dist_le_mul fun s t => (hL n).dist_le_mul s s.property t t.property
  have he : UniformEquicontinuous (fun (n : ℕ) (t : I) => g n t) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    let δ := ε / ((L : ℝ) + 1)
    have hc : 0 < (L : ℝ) + 1 := by positivity
    refine ⟨δ, div_pos hε hc, fun s t hst n => ?_⟩
    calc
      _ ≤ (L : ℝ) * dist s t := (hgl n).dist_le_mul s t
      _ ≤ ((L : ℝ) + 1) * dist s t := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((L : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hst hc
      _ = ε := mul_div_cancel₀ _ hc.ne'
  have hcomp : IsCompact (closure (range g)) :=
    isCompact_closure_range_coefficient g isCompact_univ (fun _ _ => mem_univ _) he
  obtain ⟨G, _, φ, hφ, hg⟩ := hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hconv := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg
  let U (t : ℝ) : H := if h : t ∈ I then (G ⟨t, h⟩ : H) else (G ⟨a, le_rfl, hab⟩ : H)
  refine ⟨φ, hφ, U, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hconv ε hε] with n hn t ht
  have ht' : t ∈ I := ht
  rw [show U t = (G ⟨t, ht'⟩ : H) from dite_eq_left ht']
  exact hn (⟨t, ht⟩ : I)

/-- Uniform first-word bounds make the section range precompact. Uniform
time Lipschitz bounds then give a single subsequence converging strongly
and uniformly on the closed evolution interval. -/
theorem exists_subseq_finiteAcoustic_section_limit
    {a b J R : ℝ} {L : ℝ≥0} {m : ℕ} {degree : ℕ → ℕ}
    (hab : a ≤ b) (hm : 1 ≤ m) (hJ : J ≠ 0) (hR : 0 ≤ R)
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    (hu : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hL : ∀ n, LipschitzOnWith L (fun t => (u n t : H)) (Icc a b)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ℝ → H,
      TendstoUniformlyOn (fun n t => (u (φ n) t : H)) U atTop (Icc a b) := by
  let I := Icc a b
  let S := range (fun nt : ℕ × I => (u nt.1 nt.2 : H))
  have hnorm : ∀ x ∈ S, ‖x‖ ≤ R := by
    rintro _ ⟨⟨n, t⟩, rfl⟩
    exact (norm_le_shiftedProjectedWordNorm J m (u n t)).trans (hu n t t.property)
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ x ∈ S,
      ‖x - (shiftedAcousticTrial M).starProjection x‖ < ε := by
    let C := max (2 * Real.pi)⁻¹ |J| * (Real.sqrt (Fintype.card Letter) * R)
    have hC : 0 ≤ C := mul_nonneg ((abs_nonneg J).trans (le_max_right _ _))
      (mul_nonneg (Real.sqrt_nonneg _) hR)
    have hlim : Tendsto (fun M : ℕ => C / (M + 1 : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat (f := fun n : ℕ => C / (n : ℝ)) 1).mpr
          (tendsto_const_div_atTop_nhds_zero_nat C)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨n, t⟩, rfl⟩
    let d (j : Letter) : H := (D (degree n) J j (u n t) : H)
    have hd (j : Letter) : HasShiftedAcousticTangentialDeriv J j (u n t : H) (d j) :=
      hasShiftedAcousticTangentialDeriv_trial (degree n) J j (u n t)
    have hdb (j : Letter) : ‖d j‖ ≤ R := by
      have hh := norm_shifted_projected_word_le_word_norm (J := J) (w := [j])
        (by simpa using hm) (u n t)
      simpa only [d, Submodule.norm_coe, graphTangentialWord, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using hh.trans (hu n t t.property)
    exact (norm_shifted_cutoff_tail_le hJ hR M _ d hd hdb).trans_lt (hM M le_rfl)
  have hK := compact_closure_range_of_uniform_projection hnorm htail
  exact exists_subseq_tendstoUniformlyOn_of_compact_section_range hab
    (fun n t => (u n t : H)) hL hK
    (fun n t ht => subset_closure (mem_range_self ((n, ⟨t, ht⟩) : ℕ × I)))

/-- Strong section convergence along any sequence of cutoffs propagates to
all tangential words with one spare derivative. The resulting functions
are the actual strong tangential derivatives of the section limit. -/
theorem exists_finiteAcoustic_strong_word_limits
    {a b J R : ℝ} {m : ℕ} {degree : ℕ → ℕ} (hJ : J ≠ 0) (hR : 0 ≤ R)
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n)) (U : ℝ → H)
    (hconv : TendstoUniformlyOn (fun n t => (u n t : H)) U atTop (Icc a b))
    (hc : ∀ n, ContinuousOn (u n) (Icc a b))
    (hu : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J m (u n t) ≤ R) :
    ∃ F : List Letter → ℝ → H,
      (∀ w, w.length < m →
        TendstoUniformlyOn (fun n t =>
          (graphTangentialWord (D (degree n) J) w (u n t) : H)) (F w) atTop (Icc a b)) ∧
      (∀ w, w.length < m → ContinuousOn (F w) (Icc a b)) ∧
      (∀ w, w.length < m → ∀ t ∈ Icc a b, ‖F w t‖ ≤ R) ∧
      ∀ w, w.length < m → ∀ t ∈ Icc a b, HasShiftedAcousticTangentialWord J w (U t) (F w t) := by
  classical
  let x (w : List Letter) (n : ℕ) (t : ℝ) : H :=
    (graphTangentialWord (D (degree n) J) w (u n t) : H)
  have hx (i : Letter) (w : List Letter) (n : ℕ) (t : ℝ) :
      HasShiftedAcousticTangentialDeriv J i (x w n t) (x (i :: w) n t) := by
    simpa only [x, graphTangentialWord, ContinuousLinearMap.comp_apply] using
      hasShiftedAcousticTangentialDeriv_trial (degree n) J i
        (graphTangentialWord (D (degree n) J) w (u n t))
  have hxb (w : List Letter) (hw : w.length ≤ m) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖x w n t‖ ≤ R := (norm_shifted_projected_word_le_word_norm hw (u n t)).trans (hu n t ht)
  have h (w : List Letter) (hw : w.length < m) :
      ∃ F : ℝ → H, TendstoUniformlyOn (x w) F atTop (Icc a b) := by
    induction w with
    | nil => exact ⟨U, by simpa only [x, graphTangentialWord, ContinuousLinearMap.id_apply] using hconv⟩
    | cons i w ih =>
      obtain ⟨Z, hZ⟩ := ih (by simp only [List.length_cons] at hw; omega)
      exact exists_tendstoUniformlyOn_shifted_tangential_deriv hJ hR hZ
        (fun n t _ => hx i w n t) (fun n t j => x (j :: i :: w) n t)
        (fun n t _ j => hx j (i :: w) n t)
        (fun n t ht j => hxb _ (by simp only [List.length_cons] at hw ⊢; omega) n t ht)
  choose G hG using h
  let F (w : List Letter) : ℝ → H := if hw : w.length < m then G w hw else 0
  have hF (w : List Letter) (hw : w.length < m) :
      TendstoUniformlyOn (x w) (F w) atTop (Icc a b) := by
    simpa only [F, dite_eq_left hw] using hG w hw
  refine ⟨F, hF, fun w hw => ?_, fun w hw t ht => ?_, fun w hw t ht => ?_⟩
  · apply (hF w hw).continuousOn
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    let S := (shiftedAcousticTrial (degree n)).subtypeL.comp
      (graphTangentialWord (D (degree n) J) w)
    exact S.continuous.comp_continuousOn (hc n)
  · exact le_of_tendsto ((hF w hw).tendsto_at ht).norm
      (Eventually.of_forall fun n => hxb w hw.le n t ht)
  · induction w with
    | nil =>
      have hh : Tendsto (fun n => (u n t : H)) atTop (𝓝 (F [] t)) := by
        simpa only [x, graphTangentialWord, ContinuousLinearMap.id_apply] using (hF [] hw).tendsto_at ht
      exact tendsto_nhds_unique (hconv.tendsto_at ht) hh
    | cons i w ih =>
      have hw' : w.length < m := by simp only [List.length_cons] at hw; omega
      refine ⟨F w t, ih hw', hasShiftedAcousticTangentialDeriv_of_trial_pairing ?_⟩
      exact inner_shifted_tangential_limit_eq_neg ((hF w hw').tendsto_at ht)
        ((hF (i :: w) hw).tendsto_at ht) (fun n => hx i w n t)

/-- The strong acoustic word limit at the initial time equals the
corresponding strong derivative of the unprojected Cauchy trace. -/
theorem finiteAcoustic_strong_word_limit_at_initial
    {a b J : ℝ} {degree : ℕ → ℕ} (hab : a ≤ b)
    (hdeg : Tendsto degree atTop atTop) (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    {u₀ d : H} (hu₀ : ∀ n, u n a = (shiftedAcousticTrial (degree n)).orthogonalProjectionOnto u₀)
    {w : List Letter} (hd : HasShiftedAcousticTangentialWord J w u₀ d)
    {F : ℝ → H} (hF : TendstoUniformlyOn (fun n t =>
      (graphTangentialWord (D (degree n) J) w (u n t) : H)) F atTop (Icc a b)) :
    F a = d := by
  apply tendsto_nhds_unique (hF.tendsto_at ⟨le_rfl, hab⟩)
  have he (n : ℕ) : (graphTangentialWord (D (degree n) J) w (u n a) : H) =
      (shiftedAcousticTrial (degree n)).starProjection d := by
    rw [hu₀ n]
    exact graphTangentialWord_shiftedAcoustic_initialTrace (degree n) hd
  exact ((tendsto_shiftedAcousticTrial_starProjection d).comp hdeg).congr (fun n => (he n).symm)

private theorem graphWord_on_included_trial {N K : ℕ} (hNK : N ≤ K) (J : ℝ)
    (w : List Letter) (x : shiftedAcousticTrial N) :
    (graphTangentialWord (D K J) w
      (⟨(x : H), monotone_shiftedAcousticTrial hNK x.property⟩ : shiftedAcousticTrial K) : H) =
      (graphTangentialWord (D N J) w x : H) :=
  (hasShiftedAcousticTangentialWord_trial K J w _).unique
    (hasShiftedAcousticTangentialWord_trial N J w x)

/-- The supremum difference between two lifted trial words is bounded
by the finite collection of longer L² word differences. Both trials
are placed in the common larger cutoff before the embedding is applied. -/
theorem norm_lifted_acoustic_word_difference_le {N M k : ℕ} {J C : ℝ}
    (hEmbed : ∀ K (x : shiftedAcousticTrial K),
      ‖shiftedAcousticTrialArrayLift K x‖ ≤ C * shiftedProjectedWordNorm J k x)
    (w : List Letter) (u : shiftedAcousticTrial N) (v : shiftedAcousticTrial M) :
    ‖shiftedAcousticTrialArrayLift N (graphTangentialWord (D N J) w u) -
        shiftedAcousticTrialArrayLift M (graphTangentialWord (D M J) w v)‖ ≤
      C * Real.sqrt (∑ p ∈ graphWordsThrough Letter k,
        ‖(graphTangentialWord (D N J) (p ++ w) u : H) -
          (graphTangentialWord (D M J) (p ++ w) v : H)‖ ^ 2) := by
  let K := max N M
  let x := graphTangentialWord (D N J) w u
  let y := graphTangentialWord (D M J) w v
  have hN : N ≤ K := le_max_left _ _
  have hM : M ≤ K := le_max_right _ _
  let x' : shiftedAcousticTrial K := ⟨(x : H), monotone_shiftedAcousticTrial hN x.property⟩
  let y' : shiftedAcousticTrial K := ⟨(y : H), monotone_shiftedAcousticTrial hM y.property⟩
  have hx : shiftedAcousticTrialArrayLift K x' = shiftedAcousticTrialArrayLift N x :=
    shiftedAcousticTrialArrayLift_inclusion hN x
  have hy : shiftedAcousticTrialArrayLift K y' = shiftedAcousticTrialArrayLift M y :=
    shiftedAcousticTrialArrayLift_inclusion hM y
  change ‖shiftedAcousticTrialArrayLift N x - shiftedAcousticTrialArrayLift M y‖ ≤ _
  rw [← hx, ← hy, ← map_sub]
  have he :
      (∑ p ∈ graphWordsThrough Letter k, ‖graphTangentialWord (D K J) p (x' - y')‖ ^ 2) =
        ∑ p ∈ graphWordsThrough Letter k,
          ‖(graphTangentialWord (D N J) (p ++ w) u : H) -
            (graphTangentialWord (D M J) (p ++ w) v : H)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sub, graph_tangentialWord_append_apply, graph_tangentialWord_append_apply]
    change ‖(graphTangentialWord (D K J) p x' : H) -
      (graphTangentialWord (D K J) p y' : H)‖ ^ 2 =
      ‖(graphTangentialWord (D N J) p x : H) -
        (graphTangentialWord (D M J) p y : H)‖ ^ 2
    rw [graphWord_on_included_trial hN J p x, graphWord_on_included_trial hM J p y]
  exact (hEmbed K (x' - y')).trans_eq (congrArg (fun s : ℝ => C * Real.sqrt s) he)

/-- Along the same subsequence, uniform section convergence of the longer
L² words yields uniform convergence of each shorter lifted word in the
continuous section norm. -/
theorem exists_uniform_finiteAcoustic_lifted_word_limit
    {a b J C : ℝ} {m k : ℕ} {degree : ℕ → ℕ} (hC : 0 ≤ C)
    (hEmbed : ∀ N (x : shiftedAcousticTrial N),
      ‖shiftedAcousticTrialArrayLift N x‖ ≤ C * shiftedProjectedWordNorm J k x)
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    (hc : ∀ n, ContinuousOn (u n) (Icc a b)) (F : List Letter → ℝ → H)
    (hF : ∀ w, w.length < m → TendstoUniformlyOn (fun n t =>
      (graphTangentialWord (D (degree n) J) w (u n t) : H)) (F w) atTop (Icc a b))
    (w : List Letter) (hw : w.length + k < m) :
    ∃ G : ℝ → C(X, Fin 6 → ℝ),
      TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n)
        (graphTangentialWord (D (degree n) J) w (u n t))) G atTop (Icc a b) ∧
      ContinuousOn G (Icc a b) ∧
      ∀ t ∈ Icc a b, shiftedAcousticArrayToL2 (G t) = F w t := by
  let x (p : List Letter) (n : ℕ) (t : ℝ) : H :=
    (graphTangentialWord (D (degree n) J) p (u n t) : H)
  let V (n : ℕ) (t : ℝ) := shiftedAcousticTrialArrayLift (degree n)
    (graphTangentialWord (D (degree n) J) w (u n t))
  let W := graphWordsThrough Letter k
  have hQ (ε : ℝ) (hε : 0 < ε) :
      ∃ A : ℕ, ∀ n ≥ A, ∀ l ≥ A, ∀ t ∈ Icc a b, dist (V n t) (V l t) < ε := by
    let q := Real.sqrt (W.card : ℝ)
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    let δ := ε / (4 * ((C + 1) * (q + 1)))
    have hden : 0 < (C + 1) * (q + 1) := by positivity
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hl (p : List Letter) (hp : p ∈ W) : (p ++ w).length < m := by
      have hpk := mem_graphWordsThrough.mp hp
      rw [List.length_append]
      omega
    have hex : ∀ᶠ n : ℕ in atTop, ∀ p ∈ W, ∀ t ∈ Icc a b,
        dist (F (p ++ w) t) (x (p ++ w) n t) < δ :=
      (Filter.eventually_all_finset W).mpr fun p hp =>
        Metric.tendstoUniformlyOn_iff.mp (hF (p ++ w) (hl p hp)) δ hδ
    obtain ⟨A, hA⟩ := eventually_atTop.mp hex
    refine ⟨A, fun n hn l hl t ht => ?_⟩
    have hpair (p : List Letter) (hp : p ∈ W) : ‖x (p ++ w) n t - x (p ++ w) l t‖ ≤ 2 * δ := by
      rw [← dist_eq_norm]
      have hn' := hA n hn p hp t ht
      rw [dist_comm] at hn'
      exact ((dist_triangle _ (F (p ++ w) t) _).trans_lt
        (add_lt_add hn' (hA l hl p hp t ht))).le.trans_eq (by ring)
    have hsum : (∑ p ∈ W, ‖x (p ++ w) n t - x (p ++ w) l t‖ ^ 2) ≤
        (W.card : ℝ) * (2 * δ) ^ 2 := by
      calc
        _ ≤ ∑ _ ∈ W, (2 * δ) ^ 2 :=
          Finset.sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hpair p hp) 2
        _ = _ := by simp
    have hnrm : Real.sqrt (∑ p ∈ W, ‖x (p ++ w) n t - x (p ++ w) l t‖ ^ 2) ≤ q * (2 * δ) := by
      simpa only [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * δ), q]
        using Real.sqrt_le_sqrt hsum
    have hsmall : C * (q * (2 * δ)) < ε := by
      calc
        _ = (C * q) * (2 * δ) := (mul_assoc _ _ _).symm
        _ ≤ ((C + 1) * (q + 1)) * (2 * δ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (by linarith) (by linarith) hq (by positivity)
        _ = ε / 2 := by
          dsimp only [δ]
          field_simp
          ring
        _ < _ := half_lt_self hε
    rw [dist_eq_norm]
    exact (norm_lifted_acoustic_word_difference_le hEmbed w (u n t) (u l t)).trans_lt
      ((mul_le_mul_of_nonneg_left hnrm hC).trans_lt hsmall)
  obtain ⟨G, hG⟩ := exists_tendstoUniformlyOn_of_pairwise_dist V hQ
  refine ⟨G, hG, ?_, fun t ht => ?_⟩
  · apply hG.continuousOn
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    exact ((shiftedAcousticTrialArrayLift (degree n)).continuous.comp
      (graphTangentialWord (D (degree n) J) w).continuous).comp_continuousOn (hc n)
  · have ha := (shiftedAcousticArrayToL2.continuous.tendsto (G t)).comp (hG.tendsto_at ht)
    have hb := (hF w (by omega)).tendsto_at ht
    have he (n : ℕ) : shiftedAcousticArrayToL2 (V n t) = x w n t :=
      shiftedAcousticArrayToL2_trial (degree n) _
    exact tendsto_nhds_unique (ha.congr (fun n => he n)) hb

/-- The four types of coefficient sections evaluated on a reconstructed
continuous point section, including sections of a limit field. -/
noncomputable def finiteAcousticSectionCoefficientsOfPoint (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (p : C(X, FiniteAcousticPoint)) :
    FiniteAcousticSectionCoefficients :=
  let h := contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ
  (sectionSubstitute h.fst.continuousOn p,
    fun j => sectionSubstitute ((contDiffOn_pi.mp h.snd.fst) j).continuousOn p,
    sectionSubstitute h.snd.snd.fst.continuousOn p,
    sectionSubstitute h.snd.snd.snd.continuousOn p)

/-- Evaluating the limit coefficient section gives the same exact point
formulas as for the Galerkin system. -/
theorem finiteAcousticSectionCoefficientsOfPoint_apply (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (p : C(X, FiniteAcousticPoint))
    (hp : ∀ x, p x ∈ finiteAcousticPointDomain mode ε α ℓ γ) (x : X) :
    let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p
    (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x) =
      finiteAcousticPointCoefficients mode ε α ℓ δ γ (p x) := by
  simp only [finiteAcousticSectionCoefficientsOfPoint, sectionSubstitute_apply _ _ hp]

private theorem tendstoUniformlyOn_sectionSubstitute_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) {f : E → F} (hf : ContinuousOn f U)
    {s : Set ℝ} {p : ℕ → ℝ → C(X, E)} {q : ℝ → C(X, E)}
    (hp : TendstoUniformlyOn p q atTop s)
    (hpm : ∀ n t, t ∈ s → ∀ x, p n t x ∈ K)
    (hqm : ∀ t ∈ s, ∀ x, q t x ∈ K) :
    TendstoUniformlyOn (fun n t => sectionSubstitute hf (p n t))
      (fun t => sectionSubstitute hf (q t)) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hf.mono hKU)) (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp δ hδ] with n hn t ht
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).2
  intro x
  have hpoint_le : dist (q t x) (p n t x) ≤ dist (q t) (p n t) := by
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [sub_apply] using (q t - p n t).norm_coe_le_norm x
  have hpoint : dist (q t x) (p n t x) < δ := hpoint_le.trans_lt (hn t ht)
  have hclose := hmod _ (hqm t ht x) _ (hpm n t ht x) hpoint
  simpa only [dist_eq_norm, sub_apply,
    sectionSubstitute_apply hf (q t) (fun x => hKU (hqm t ht x)),
    sectionSubstitute_apply hf (p n t) (fun x => hKU (hpm n t ht x))] using hclose.le

private theorem tendstoUniformlyOn_same_prod
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {I : Set ℝ}
    {x : ℕ → ℝ → E} {X₀ : ℝ → E} {y : ℕ → ℝ → F} {Y₀ : ℝ → F}
    (hx : TendstoUniformlyOn x X₀ atTop I) (hy : TendstoUniformlyOn y Y₀ atTop I) :
    TendstoUniformlyOn (fun n t => (x n t, y n t)) (fun t => (X₀ t, Y₀ t)) atTop I := by
  rw [Metric.tendstoUniformlyOn_iff] at hx hy ⊢
  intro ε hε
  filter_upwards [hx ε hε, hy ε hε] with n hn hm t ht
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hn t ht, hm t ht⟩

/-- Uniform convergence of the lifted state on a compact positive
pointwise range passes through the nonlinear mass, flux, lower coefficient
and source formulas in the section supremum norms. -/
theorem tendstoUniformlyOn_finiteAcousticTrialCoefficients
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) {I : Set ℝ} {degree : ℕ → ℕ}
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n)) (G : ℝ → C(X, Fin 6 → ℝ))
    (hG : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t)) G atTop I)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n t, t ∈ I → ∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K) :
    (∀ t ∈ I, ∀ x, ((B t).prodMk (G t)) x ∈ K) ∧
    TendstoUniformlyOn (fun n t =>
      finiteAcousticTrialCoefficients (degree n) mode hε α ℓ δ γ B (t, u n t))
      (fun t => finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G t))) atTop I := by
  let p (n : ℕ) (t : ℝ) := finiteAcousticTrialPoint (degree n) B (t, u n t)
  let q (t : ℝ) := (B t).prodMk (G t)
  have hdist (n : ℕ) (t : ℝ) : dist (q t) (p n t) ≤
      dist (G t) (shiftedAcousticTrialArrayLift (degree n) (u n t)) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    rw [sub_apply]
    unfold q p
    rw [finiteAcousticTrialPoint_apply]
    change ‖(B t x, G t x) - (B t x, shiftedAcousticTrialArrayLift (degree n) (u n t) x)‖ ≤ _
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    simpa only [sub_apply] using
      (G t - shiftedAcousticTrialArrayLift (degree n) (u n t)).norm_coe_le_norm x
  have hp : TendstoUniformlyOn p q atTop I := by
    rw [Metric.tendstoUniformlyOn_iff] at hG ⊢
    intro r hr
    filter_upwards [hG r hr] with n hn t ht
    exact (hdist n t).trans_lt (hn t ht)
  have hq (t : ℝ) (ht : t ∈ I) (x : X) : q t x ∈ K := by
    let E : C(X, FiniteAcousticPoint) →L[ℝ] FiniteAcousticPoint := ContinuousMap.evalCLM ℝ x
    have hlim : Tendsto (fun n => p n t x) atTop (𝓝 (q t x)) :=
      (E.continuous.tendsto (q t)).comp (hp.tendsto_at ht)
    exact hK.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hPoint n t ht x)
  refine ⟨hq, ?_⟩
  let h := contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ
  have hmass := tendstoUniformlyOn_sectionSubstitute_compact hK hKU h.fst.continuousOn hp hPoint hq
  have hlower := tendstoUniformlyOn_sectionSubstitute_compact hK hKU h.snd.snd.fst.continuousOn hp hPoint hq
  have hsource := tendstoUniformlyOn_sectionSubstitute_compact hK hKU h.snd.snd.snd.continuousOn hp hPoint hq
  have hflux (j : Fin 4) := tendstoUniformlyOn_sectionSubstitute_compact hK hKU
    ((contDiffOn_pi.mp h.snd.fst) j).continuousOn hp hPoint hq
  have hf :
      TendstoUniformlyOn (fun n t j => sectionSubstitute ((contDiffOn_pi.mp h.snd.fst) j).continuousOn
        (p n t)) (fun t j => sectionSubstitute ((contDiffOn_pi.mp h.snd.fst) j).continuousOn (q t))
        atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr
    have he : ∀ᶠ n in atTop, ∀ j : Fin 4, ∀ t ∈ I, dist
        (sectionSubstitute ((contDiffOn_pi.mp h.snd.fst) j).continuousOn (q t))
        (sectionSubstitute ((contDiffOn_pi.mp h.snd.fst) j).continuousOn (p n t)) < r :=
      (Filter.eventually_all).mpr fun j => Metric.tendstoUniformlyOn_iff.mp (hflux j) r hr
    filter_upwards [he] with n hn t ht
    exact (dist_pi_lt_iff hr).mpr fun j => hn j t ht
  exact tendstoUniformlyOn_same_prod hmass
    (tendstoUniformlyOn_same_prod hf (tendstoUniformlyOn_same_prod hlower hsource))

/-- One subsequence of the nonlinear trajectories converges in section L²
through order m−1. With a four-word trial embedding the same subsequence
converges in the section supremum norm through order m−5. Both limits
retain the exact initial word traces. -/
theorem exists_subseq_finiteAcousticNonlinear_word_limits
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground))
    {a b J R C : ℝ} {m : ℕ} (hab : a ≤ b) (hm : 5 ≤ m) (hJ : J ≠ 0)
    (hR : 0 ≤ R) (hC : 0 ≤ C) {L : ℝ≥0} {degree : ℕ → ℕ}
    (hdeg : Tendsto degree atTop atTop)
    (hEmbed : ∀ N (z : shiftedAcousticTrial N),
      ‖shiftedAcousticTrialArrayLift N z‖ ≤ C * shiftedProjectedWordNorm J 4 z)
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    (hsol : ∀ n t, t ∈ Icc a b →
      HasDerivAt (u n) (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t)
    (hu : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hvel : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J (m - 1)
      (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) ≤ L)
    (d : List Letter → C(X, Fin 6 → ℝ))
    (hd : ∀ w, w.length < m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (d []))
        (shiftedAcousticArrayToL2 (d w)))
    (hinit : ∀ n, u n a = (shiftedAcousticTrial (degree n)).orthogonalProjectionOnto
      (shiftedAcousticArrayToL2 (d []))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (U : ℝ → H) (F : List Letter → ℝ → H) (G : List Letter → ℝ → C(X, Fin 6 → ℝ)),
        TendstoUniformlyOn (fun n t => (u (φ n) t : H)) U atTop (Icc a b) ∧
        U a = shiftedAcousticArrayToL2 (d []) ∧
        (∀ w, w.length ≤ m - 1 →
          TendstoUniformlyOn (fun n t =>
            (graphTangentialWord (D (degree (φ n)) J) w (u (φ n) t) : H))
              (F w) atTop (Icc a b) ∧
          ContinuousOn (F w) (Icc a b) ∧ F w a = shiftedAcousticArrayToL2 (d w) ∧
          ∀ t ∈ Icc a b, HasShiftedAcousticTangentialWord J w (U t) (F w t) ∧ ‖F w t‖ ≤ R) ∧
        ∀ w, w.length ≤ m - 5 →
          TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree (φ n))
            (graphTangentialWord (D (degree (φ n)) J) w (u (φ n) t))) (G w) atTop (Icc a b) ∧
          ContinuousOn (G w) (Icc a b) ∧ G w a = d w ∧
          ∀ t ∈ Icc a b, shiftedAcousticArrayToL2 (G w t) = F w t := by
  classical
  have hL (n : ℕ) : LipschitzOnWith L (fun t => (u n t : H)) (Icc a b) := by
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using
      lipschitzOnWith_finiteAcousticTrial_words (hsol n) (hvel n) [] (Nat.zero_le _)
  obtain ⟨φ, hφ, U, hU⟩ := exists_subseq_finiteAcoustic_section_limit
    hab (by omega) hJ hR u hu hL
  let degree' := degree ∘ φ
  let u' (n : ℕ) : ℝ → shiftedAcousticTrial (degree' n) := u (φ n)
  have hdeg' : Tendsto degree' atTop atTop := hdeg.comp hφ.tendsto_atTop
  have hc (n : ℕ) : ContinuousOn (u' n) (Icc a b) :=
    HasDerivAt.continuousOn (hsol (φ n))
  have hinit' (n : ℕ) : u' n a =
      (shiftedAcousticTrial (degree' n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 (d [])) :=
    hinit (φ n)
  obtain ⟨F, hF, hFc, hFb, hFa⟩ := exists_finiteAcoustic_strong_word_limits hJ hR u' U hU hc
    (fun n => hu (φ n))
  have hlimit (w : List Letter) (hw : w.length < m) : F w a = shiftedAcousticArrayToL2 (d w) :=
    finiteAcoustic_strong_word_limit_at_initial hab hdeg' u' hinit' (hd w hw) (hF w hw)
  have hUa : U a = shiftedAcousticArrayToL2 (d []) := by
    have h := hFa [] (by simp; omega) a ⟨le_rfl, hab⟩
    exact h.trans (hlimit [] (by simp; omega))
  have hG (w : List Letter) (hw : w.length ≤ m - 5) :=
    exists_uniform_finiteAcoustic_lifted_word_limit hC hEmbed u' hc F hF w (by omega)
  choose V hV using hG
  let G (w : List Letter) : ℝ → C(X, Fin 6 → ℝ) := if hw : w.length ≤ m - 5 then V w hw else 0
  refine ⟨φ, hφ, U, F, G, hU, hUa, fun w hw => ?_, fun w hw => ?_⟩
  · have hw' : w.length < m := by omega
    exact ⟨hF w hw', hFc w hw', hlimit w hw', fun t ht => ⟨hFa w hw' t ht, hFb w hw' t ht⟩⟩
  · have hG' : G w = V w hw := dite_eq_left hw
    rw [hG']
    obtain ⟨hVu, hVc, hVL⟩ := hV w hw
    exact ⟨hVu, hVc, shiftedAcousticArrayToL2_injective
      ((hVL a ⟨le_rfl, hab⟩).trans (hlimit w (by omega))), hVL⟩

/-- Strong convergence of the section projections is uniform along a
continuous curve on a compact time set. -/
theorem tendstoUniformlyOn_shiftedAcousticProjection_of_continuousOn
    {I : Set ℝ} (hI : IsCompact I) {v : ℝ → H} (hv : ContinuousOn v I)
    {degree : ℕ → ℕ} (hdeg : Tendsto degree atTop atTop) :
    TendstoUniformlyOn (fun n t => v t - (shiftedAcousticTrial (degree n)).starProjection (v t))
      (fun _ => 0) atTop I := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let K := v '' I
  have hK : IsCompact K := hI.image_of_continuousOn hv
  let r := ε / 4
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨A, _, hA, hnet⟩ := hK.finite_cover_balls hr
  have hsmall (y : A) : ∀ᶠ n : ℕ in atTop,
      ‖(y : H) - (shiftedAcousticTrial (degree n)).starProjection (y : H)‖ < r := by
    have hlim := (tendsto_shiftedAcousticTrial_starProjection (y : H)).comp hdeg
    filter_upwards [Metric.tendsto_nhds.mp hlim r hr] with n hn
    rw [← dist_eq_norm, dist_comm]
    exact hn
  have : Fintype A := hA.fintype
  filter_upwards [(Filter.eventually_all).mpr hsmall] with n hn t ht
  obtain ⟨y, hy, hyt⟩ := mem_iUnion₂.mp (hnet (mem_image_of_mem _ ht))
  let P := (shiftedAcousticTrial (degree n)).starProjection
  let w := v t
  have hw : ‖w - y‖ < r := by
    simpa only [w, mem_ball, dist_eq_norm] using hyt
  have hPw : ‖P w - P y‖ < r := by
    rw [← map_sub]
    exact ((shiftedAcousticTrial (degree n)).norm_starProjection_apply_le _).trans_lt hw
  rw [dist_comm, dist_zero_right]
  change ‖w - P w‖ < ε
  rw [show w - P w = (w - y) + (y - P y) - (P w - P y) by abel]
  exact (norm_sub_le _ _).trans_lt (((add_lt_add
    ((norm_add_le _ _).trans_lt (add_lt_add hw (hn ⟨y, hy⟩))) hPw)).trans
    (by dsimp [r]; linarith))

/-- A pointwise coercivity margin on the reconstructed limit range is
the same coercivity margin for the ambient limiting mass multiplier. -/
theorem finiteAcousticSectionCoefficientsOfPoint_coercive
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (p : C(X, FiniteAcousticPoint)) (hp : ∀ x, p x ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      dotProduct z ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p x)).1).mulVec z))
    (z : H) :
    c * ‖z‖ ^ 2 ≤ inner ℝ z
      (continuousMatrixMultiplier (ν := outerTransverseMeasure)
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p).1 z) := by
  change _ ≤ inner ℝ z (continuousMatrixAction _ z)
  unfold continuousMatrixAction
  apply mul_norm_sq_le_inner_l2MatrixMultiplier _ _ _ z
  intro x v
  have he : (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p).1 x =
      (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p x)).1 :=
    congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ p hp x)
  rw [he]
  exact hM x v

end NLW
