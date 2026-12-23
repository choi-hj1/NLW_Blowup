module

public import NLW.Acoustic.OuterExactCutoff
public import NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactCutoff
import all NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteFlowCharts
import NLW.Acoustic.BaseFamilyOuterLeadingResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A partition of unity for the chart disks and the slow region

Section 6.3, the region beyond `s₀`. The sphere of the slow radius `Q = ε J` is covered by pairwise
disjoint disks about the chart centers and by the region outside smaller disks. The cutoff of a disk
is a fixed profile of the squared slow distance to its center divided by the square of the scale
`R`, and the cutoff of the remaining region is one minus their sum. Their words in the rotations
divided by `J` are bounded by constants depending on the order only, not on `J`, `ε`, `R` and the
number of disks, when `ε ≤ R ≤ ε J` and the disks are separated.

The results summarized here hold under the hypotheses of `exists_outerExactPartition_word_le`.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "X" => OuterTorus × UnitSphere
local notation "MixedLetter" => AcousticMixedLetter

local instance instCompactSpaceUnitSphereOuterExactPartition : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The cutoff of the disk about `p` on the sphere of radius `Q`: it equals one at distance at
most `√2 R` and vanishes at distance at least `2 R`. -/
noncomputable def outerExactDisk (Q R : ℝ) (p : UnitSphere) (y : Space) : ℝ :=
  outerExactProfile ((Q / R) ^ 2 * (1 - ⟪y, (p : Space)⟫_ℝ))

/-- The cutoffs of the disks about the centers `c`, and that of the remaining region. -/
noncomputable def outerExactPartition {κ : Type} [Fintype κ] (Q R : ℝ) (c : κ → UnitSphere) :
    Option κ → Space → ℝ
  | some k => outerExactDisk Q R (c k)
  | none => fun y ↦ 1 - ∑ k, outerExactDisk Q R (c k) y

theorem contDiff_outerExactDisk (Q R : ℝ) (p : UnitSphere) :
    ContDiff ℝ ∞ (outerExactDisk Q R p) :=
  contDiff_outerExactProfile.comp (contDiff_const.mul (contDiff_const.sub
    (contDiff_id.inner ℝ contDiff_const)))

variable {κ : Type} [Fintype κ] {Q R : ℝ} {c : κ → UnitSphere}

theorem contDiff_outerExactPartition (k : Option κ) : ContDiff ℝ ∞ (outerExactPartition Q R c k) := by
  cases k with
  | none => exact contDiff_const.sub (ContDiff.sum fun k _ ↦ contDiff_outerExactDisk Q R (c k))
  | some k => exact contDiff_outerExactDisk Q R (c k)

/-- The cutoffs add up to one everywhere. -/
theorem sum_outerExactPartition (y : Space) : ∑ k, outerExactPartition Q R c k y = 1 := by
  rw [Fintype.sum_option]
  exact sub_add_cancel _ _

private theorem disk_argument (hR : 0 < R) (p y : UnitSphere) :
    (Q / R) ^ 2 * (1 - ⟪(y : Space), (p : Space)⟫_ℝ) = (Q * ‖(y : Space) - p‖) ^ 2 / (2 * R ^ 2) := by
  have h := outerExactHeight_eq (Q / R) p ((0, y) : X)
  change (Q / R) ^ 2 * (1 - ⟪(y : Space), (p : Space)⟫_ℝ) = _ at h
  rw [h]
  field_simp

/-- The support of the cutoff of a disk has radius `2 R`. -/
theorem outerExactDisk_support (hR : 0 < R) {p y : UnitSphere}
    (hy : (y : Space) ∈ tsupport (outerExactDisk Q R p)) : Q * ‖(y : Space) - p‖ ≤ 2 * R := by
  have hc : IsClosed {x : Space | (Q / R) ^ 2 * (1 - ⟪x, (p : Space)⟫_ℝ) ≤ 2} :=
    isClosed_le (by fun_prop) continuous_const
  have hs : tsupport (outerExactDisk Q R p) ⊆ {x : Space | (Q / R) ^ 2 * (1 - ⟪x, (p : Space)⟫_ℝ) ≤ 2} := by
    refine closure_minimal (fun x hx ↦ ?_) hc
    by_contra h
    exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (not_le.mp h).le))
  have h := hs hy
  change (Q / R) ^ 2 * (1 - ⟪(y : Space), (p : Space)⟫_ℝ) ≤ 2 at h
  rw [disk_argument hR, div_le_iff₀ (by positivity)] at h
  have h' : (Q * ‖(y : Space) - p‖) ^ 2 ≤ (2 * R) ^ 2 := by linarith only [h]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h' (by positivity))

/-- The cutoff of the remaining region is supported at distance at least `√2 R` from all
centers. -/
theorem outerExactPartition_none_support (hR : 0 < R) {y : UnitSphere}
    (hy : (y : Space) ∈ tsupport (outerExactPartition Q R c none))
    (hdis : Pairwise fun k l ↦ 4 * R < Q * ‖(c k : Space) - c l‖) (hQ : 0 ≤ Q) (k : κ) :
    2 * R ^ 2 ≤ (Q * ‖(y : Space) - c k‖) ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  -- Near the point the cutoff of the disk is one and all others vanish.
  have h₁ : ∀ᶠ x in 𝓝 (y : Space), outerExactDisk Q R (c k) x = 1 := by
    have hc : Continuous fun x : Space ↦ (Q / R) ^ 2 * (1 - ⟪x, (c k : Space)⟫_ℝ) := by fun_prop
    have h : (Q / R) ^ 2 * (1 - ⟪(y : Space), (c k : Space)⟫_ℝ) < 1 := by
      rw [disk_argument hR, div_lt_one (by positivity)]
      exact hlt
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with x hx
    exact Real.smoothTransition.one_of_one_le (by linarith only [hx])
  have h₂ : ∀ᶠ x in 𝓝 (y : Space), ∀ l, l ≠ k → outerExactDisk Q R (c l) x = 0 := by
    refine eventually_all.mpr fun l ↦ ?_
    by_cases hl : l = k
    · exact Eventually.of_forall fun _ h ↦ absurd hl h
    have hn : (y : Space) ∉ tsupport (outerExactDisk Q R (c l)) := fun hl' ↦ by
      have h₃ := outerExactDisk_support hR hl'
      have h₄ := hdis hl
      have h₅ : ‖(c l : Space) - c k‖ ≤ ‖(y : Space) - c l‖ + ‖(y : Space) - c k‖ := by
        rw [← norm_neg ((y : Space) - c l), neg_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h₆ := mul_le_mul_of_nonneg_left h₅ hQ
      have h₇ : Q * ‖(y : Space) - c k‖ < 2 * R :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith only [hlt, sq_nonneg R])
      linarith only [h₃, h₄, h₆, h₇]
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with x hx _
    exact image_eq_zero_of_notMem_tsupport hx
  have h₀ : (outerExactPartition Q R c none) =ᶠ[𝓝 (y : Space)] fun _ ↦ 0 := by
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    change 1 - ∑ l, outerExactDisk Q R (c l) x = 0
    rw [Finset.sum_eq_single k (fun l _ hl ↦ hx₂ l hl) (fun h ↦ absurd (Finset.mem_univ k) h), hx₁,
      sub_self]
  exact (notMem_tsupport_iff_eventuallyEq.mpr h₀) hy

omit [Fintype κ] in
/-- At most one disk meets a point of the sphere. -/
theorem outerExactDisk_unique (hR : 0 < R) (hQ : 0 ≤ Q)
    (hdis : Pairwise fun k l ↦ 4 * R < Q * ‖(c k : Space) - c l‖) {y : UnitSphere} {k l : κ}
    (hk : (y : Space) ∈ tsupport (outerExactDisk Q R (c k)))
    (hl : (y : Space) ∈ tsupport (outerExactDisk Q R (c l))) : k = l := by
  by_contra hkl
  have h₁ := outerExactDisk_support hR hk
  have h₂ := outerExactDisk_support hR hl
  have h₃ := hdis hkl
  have h₅ : ‖(c k : Space) - c l‖ ≤ ‖(y : Space) - c k‖ + ‖(y : Space) - c l‖ := by
    rw [← norm_neg ((y : Space) - c k), neg_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h₆ := mul_le_mul_of_nonneg_left h₅ hQ
  linarith only [h₁, h₂, h₃, h₆]

/-- At most two of the supports meet at a point of the sphere, for separated disks. -/
theorem outerExactPartition_card_le (hR : 0 < R) (hQ : 0 ≤ Q)
    (hdis : Pairwise fun k l ↦ 4 * R < Q * ‖(c k : Space) - c l‖) (y : UnitSphere)
    (s : Finset (Option κ)) (hs : ∀ k ∈ s, (y : Space) ∈ tsupport (outerExactPartition Q R c k)) :
    s.card ≤ 2 := by
  classical
  have h : (s.erase none).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    obtain ⟨ha₀, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hb₀, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.mp ha₀
    obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.mp hb₀
    exact congrArg some (outerExactDisk_unique hR hQ hdis (hs _ ha) (hs _ hb))
  have h' := Finset.pred_card_le_card_erase (s := s) (a := none)
  omega

/-- The words of the unit cutoff in the rotations divided by the radius of the sphere. -/
private theorem exists_cutoffJet_le (n : ℕ) : ∃ K ≥ (0 : ℝ), ∀ {J : ℝ}, 1 ≤ J → ∀ (p : UnitSphere)
    (w : List MixedLetter), w.length ≤ n → ∀ (t : ℝ) (x : X), ‖outerExactCutoffJet J p w t x‖ ≤ K := by
  have hb (i : Fin (n + 1)) := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_outerExactProfile.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  choose D hD using hb
  let A := ∑ i, max (D i) 0
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hDA (i : ℕ) (hi : i ≤ n) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) :
      ‖iteratedFDeriv ℝ i outerExactProfile s‖ ≤ A :=
    (hD ⟨i, by omega⟩ s hs).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun i ↦ max (D i) 0) (fun i _ ↦ le_max_right _ _)
        (Finset.mem_univ (⟨i, by omega⟩ : Fin (n + 1)))))
  let Kt := mixedCompositionCount n * (A * 2 ^ n * 2)
  have hK : 0 ≤ Kt := mul_nonneg (mixedCompositionCount_nonneg n) (by positivity)
  refine ⟨Kt, hK, ?_⟩
  intro J hJ p w hw t x
  by_cases hx : outerExactHeight J p x ≤ 2
  · refine norm_finiteAcousticCompositionJet_le_pow hA one_le_two hw (fun i hi ↦ ?_)
      (fun v _ ↦ norm_outerExactHeightJet_le hJ p v t x hx)
    rw [outerExactHeightJet_nil]
    exact hDA i hi _ ⟨outerExactHeight_nonneg J p x, hx⟩
  · have h : ‖outerExactCutoffJet J p w t x‖ ≤ mixedCompositionCount n *
        (0 * (1 + ∑ v ∈ graphWordsThrough MixedLetter n, ‖outerExactHeightJet J p v t x‖) ^ n *
          (1 + ∑ v ∈ graphWordsThrough MixedLetter n, ‖outerExactHeightJet J p v t x‖)) := by
      refine norm_finiteAcousticCompositionJet_le_pow le_rfl ?_ hw (fun i _ ↦ ?_) (fun v hv ↦ ?_)
      · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      · rw [outerExactHeightJet_nil, iteratedFDeriv_outerExactProfile_zero i (not_le.mp hx),
          norm_zero]
      · have := Finset.single_le_sum (f := fun v ↦ ‖outerExactHeightJet J p v t x‖)
          (fun _ _ ↦ norm_nonneg _) (mem_graphWordsThrough.mpr hv)
        linarith only [this]
    rw [zero_mul, zero_mul, mul_zero] at h
    exact h.trans hK

/-- For a smaller radius all words become larger. -/
private theorem word_radius {J J' : ℝ} (hJ' : 0 < J') (hJ : J' ≤ J) {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ ∞ F) (w : List MixedLetter) : ∃ a ∈ Icc (0 : ℝ) 1,
      dampingAmbientWord J F w = fun z ↦ a * dampingAmbientWord J' F w z := by
  have hJ₀ : 0 < J := hJ'.trans_le hJ
  induction w with
  | nil => exact ⟨1, ⟨zero_le_one, le_rfl⟩, funext fun z ↦ (one_mul _).symm⟩
  | cons j w ih =>
    obtain ⟨a, ha, h⟩ := ih
    have hd (z : ℝ × E) (v : ℝ × E) : fderiv ℝ (fun z ↦ a * dampingAmbientWord J' F w z) z v =
        a * fderiv ℝ (dampingAmbientWord J' F w) z v := by
      rw [fderiv_const_mul ((contDiff_outerExactWord hF w).differentiable (by simp) z)]
      rfl
    have hq : J⁻¹ * J' ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (inv_mul_le_iff₀ hJ₀).mpr (by rwa [mul_one])⟩
    rcases j with _ | j | i
    · exact ⟨a, ha, funext fun z ↦ by simp only [dampingAmbientWord, h, hd]; rfl⟩
    · exact ⟨a, ha, funext fun z ↦ by simp only [dampingAmbientWord, h, hd]; rfl⟩
    · refine ⟨a * (J⁻¹ * J'), ⟨mul_nonneg ha.1 hq.1, (mul_le_of_le_one_left hq.1 ha.2).trans hq.2⟩, funext fun z ↦ ?_⟩
      have hv : dampingVelocity J (some (.inr i)) z =
          (J⁻¹ * J') • dampingVelocity J' (some (.inr i)) z := by
        change ((0, (0, J⁻¹ • acousticOuterRotationVector z.2.2 i)) : ℝ × E) =
          (J⁻¹ * J') • ((0, (0, J'⁻¹ • acousticOuterRotationVector z.2.2 i)) : ℝ × E)
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        change _ = (J⁻¹ * J') • J'⁻¹ • acousticOuterRotationVector z.2.2 i
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hJ'.ne', mul_one]
      simp only [dampingAmbientWord, h, hd]
      rw [hv, map_smul, smul_eq_mul]
      ring

/-- The words of the cutoff of a disk, at fixed height, in the rotations divided by `J`. -/
theorem exists_outerExactDisk_word_le (n : ℕ) : ∃ K ≥ (0 : ℝ), ∀ {J Q R : ℝ}, 0 < R → R ≤ Q →
    Q / R ≤ J → ∀ (p : UnitSphere) (w : List MixedLetter), w.length ≤ n →
      ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        ‖dampingAmbientWord J (fun z : ℝ × E ↦ outerExactDisk Q R p z.2.2) w (t, (θ, (y : Space)))‖ ≤ K := by
  obtain ⟨K, hK, hbound⟩ := exists_cutoffJet_le n
  refine ⟨K, hK, ?_⟩
  intro J Q R hR hRQ hJ p w hw t θ y
  let J' := Q / R
  have hJ' : 1 ≤ J' := (one_le_div hR).mpr hRQ
  let F : ℝ × E → ℝ := fun z ↦ outerExactDisk Q R p z.2.2
  have hF : ContDiff ℝ ∞ F := (contDiff_outerExactDisk Q R p).comp contDiff_snd.snd
  have hp : DampingPeriodic F := fun _ _ _ ↦ ⟨rfl, rfl⟩
  obtain ⟨a, ha, h⟩ := word_radius (zero_lt_one.trans_le hJ') hJ hF w
  have hFn : ContDiff ℝ n F := hF.of_le (by exact_mod_cast le_top)
  have hword : dampingAmbientWord J' F w (t, (θ, (y : Space))) =
      outerExactCutoffJet J' p w t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
    rw [← (hp.word w).descend_eq t θ y]
    refine HasMixedJets.eq_of_nil (hasMixedJets_dampingDescend J' (t - 1) (t + 1) hFn hp)
      (hasMixedJets_outerExactCutoffJet 1 J' (t - 1) (t + 1) n p) (fun s _ x ↦ ?_) w hw t
      ⟨by linarith, by linarith⟩ _
    obtain ⟨⟨x₁, x₂⟩, z⟩ := x
    obtain ⟨r₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
    obtain ⟨r₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
    refine ((hp.word []).descend_eq s (r₁, r₂) z).trans ?_
    rw [outerExactCutoffJet, finiteAcousticCompositionJet_nil, outerExactHeightJet_nil]
    rfl
  change ‖dampingAmbientWord J F w _‖ ≤ K
  rw [h]
  simp only [hword, norm_mul, Real.norm_eq_abs, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (hbound hJ' p w hw t _)

/-- Section 6.3: all words through order `n` of the partition of unity, at fixed height and in the
rotations divided by `J`, are bounded by a constant depending on `n` only, if `R ≤ Q` and `Q ≤ R J`,
for centers separated by more than `4 R` in the slow distance. For `Q = ε J` the last condition is
`ε ≤ R`. -/
theorem exists_outerExactPartition_word_le (n : ℕ) : ∃ K ≥ (1 : ℝ), ∀ {κ : Type} [Fintype κ]
    {J Q R : ℝ} {c : κ → UnitSphere}, 0 < R → R ≤ Q → Q / R ≤ J →
    (Pairwise fun k l ↦ 4 * R < Q * ‖(c k : Space) - c l‖) →
    ∀ (k : Option κ) (w : List MixedLetter), w.length ≤ n → ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      ‖dampingAmbientWord J (fun z : ℝ × E ↦ outerExactPartition Q R c k z.2.2) w
        (t, (θ, (y : Space)))‖ ≤ K := by
  obtain ⟨K, hK, hdisk⟩ := exists_outerExactDisk_word_le n
  refine ⟨1 + K, le_add_of_nonneg_right hK, ?_⟩
  intro κ _ J Q R c hR hRQ hJ hdis k w hw t θ y
  have hQ : 0 ≤ Q := hR.le.trans hRQ
  cases k with
  | some k => exact (hdisk hR hRQ hJ (c k) w hw t θ y).trans (by linarith only)
  | none =>
    let D (l : κ) : ℝ × E → ℝ := fun z ↦ outerExactDisk Q R (c l) z.2.2
    have hD (l : κ) : ContDiff ℝ ∞ (D l) := (contDiff_outerExactDisk Q R (c l)).comp contDiff_snd.snd
    let e : ℝ × E := (t, (θ, (y : Space)))
    have hfun : (fun z : ℝ × E ↦ outerExactPartition Q R c none z.2.2) =
        fun z ↦ (fun _ ↦ (1 : ℝ)) z + ∑ l, (fun z ↦ -D l z) z := by
      funext z
      change 1 - ∑ l, D l z = _
      rw [Finset.sum_neg_distrib, sub_eq_add_neg]
    have hone : ‖dampingAmbientWord J (fun _ : ℝ × E ↦ (1 : ℝ)) w e‖ ≤ 1 := by
      have h (w : List MixedLetter) : dampingAmbientWord J (fun _ : ℝ × E ↦ (1 : ℝ)) w = (fun _ ↦ 1) ∨
          dampingAmbientWord J (fun _ : ℝ × E ↦ (1 : ℝ)) w = fun _ ↦ 0 := by
        induction w with
        | nil => exact Or.inl rfl
        | cons j w ih =>
          refine Or.inr (funext fun z ↦ ?_)
          rcases ih with ih | ih <;> simp only [dampingAmbientWord, ih] <;> simp
      rcases h w with h | h <;> simp [h]
    have hneg (l : κ) : dampingAmbientWord J (fun z ↦ -D l z) w e = -dampingAmbientWord J (D l) w e :=
      congrFun (outerExactWord_clm (J := J) (-ContinuousLinearMap.id ℝ ℝ) (hD l) w) e
    have hzero (l : κ) (hl : (y : Space) ∉ tsupport (outerExactDisk Q R (c l))) :
        dampingAmbientWord J (D l) w e = 0 := by
      have hc : Continuous fun z : ℝ × E ↦ z.2.2 := by fun_prop
      have hn : D l =ᶠ[𝓝 e] fun _ ↦ 0 :=
        (hc.tendsto e).eventually (notMem_tsupport_iff_eventuallyEq.mp hl)
      have h (w : List MixedLetter) : dampingAmbientWord J (fun _ : ℝ × E ↦ (0 : ℝ)) w = fun _ ↦ 0 := by
        induction w with
        | nil => rfl
        | cons j w ih => funext z; simp [dampingAmbientWord, ih]
      rw [(outerExactWord_congr hn w).self_of_nhds, h]
    have hsum : ‖∑ l, dampingAmbientWord J (fun z ↦ -D l z) w e‖ ≤ K := by
      by_cases hex : ∃ k, (y : Space) ∈ tsupport (outerExactDisk Q R (c k))
      · obtain ⟨k, hk⟩ := hex
        rw [Finset.sum_eq_single k (fun l _ hl ↦ by
          rw [hneg, hzero l fun h ↦ hl (outerExactDisk_unique hR hQ hdis h hk), neg_zero])
          (fun h ↦ absurd (Finset.mem_univ k) h), hneg, norm_neg]
        exact hdisk hR hRQ hJ (c k) w hw t θ y
      · rw [Finset.sum_eq_zero fun l _ ↦ by
          rw [hneg, hzero l fun h ↦ hex ⟨l, h⟩, neg_zero], norm_zero]
        exact hK
    change ‖dampingAmbientWord J _ w e‖ ≤ _
    rw [hfun, congrFun (outerExactWord_add contDiff_const (ContDiff.sum fun l _ ↦ (hD l).neg) w) e,
      congrFun (outerExactWord_sum Finset.univ (fun l _ ↦ (hD l).neg) w) e]
    exact (norm_add_le _ _).trans (add_le_add hone hsum)

end NLW
