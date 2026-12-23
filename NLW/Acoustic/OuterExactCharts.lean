module

public import NLW.Acoustic.OuterExactLocalize
public import NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.OuterExactLocalize
import all NLW.Acoustic.OuterExactTwoJet
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One comparison from local comparisons

Section 6.3, the region beyond `s₀`. The outgoing comparison is given by the solutions in the
angular charts and the slow solutions on the slow disks. Each one is defined on its own domain, and
on a common part any two of them differ by an arbitrary power of `ε`. A partition of unity in the
direction joins them to one comparison on the sphere. If the domains overlap boundedly often, the
result satisfies the bounds of (6.9) with twice the constant. The number of local comparisons, which
is of the order of the area of the sphere of radius `J`, does not enter.

All derivatives are those of the finite system: in the evolution parameter, in the two
angles, and along the rotations divided by the radius.

The results summarized here hold under the hypotheses of `outerExactComparison_of_charts`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Ambient" => (ℝ × ℝ) × Space

variable {mode : FiniteGraphNormalization} {ε α L J : ℝ} {Ω : Angles} {height : Phys → ℝ}

section TwoJet

variable {p : UnitSphere} {ρ : Space → UnitSphere} {w w' : Phys → ℝ}

/-- The two-jet at a point depends on the function near the foot of the point. -/
theorem outerExactTwoJet_congr {e : ℝ × Ambient} (h : w =ᶠ[𝓝 (outerExactFoot height ρ e)] w') :
    outerExactTwoJet ε J Ω height p ρ w e = outerExactTwoJet ε J Ω height p ρ w' e := by
  have h₁ := h.fderiv_eq (𝕜 := ℝ)
  have h₂ := (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [outerExactTwoJet, h.self_of_nhds, acousticPhysicalProfileDifferential,
    acousticPhysicalProfileHessian, h₁, h₂]

theorem outerExactTwoJet_add (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (e : ℝ × Ambient) :
    outerExactTwoJet ε J Ω height p ρ (fun z ↦ w z + w' z) e =
      outerExactTwoJet ε J Ω height p ρ w e + outerExactTwoJet ε J Ω height p ρ w' e := by
  have h := outerExactTwoJet_sub (ε := ε) (J := J) (Ω := Ω) (height := height) (p := p) (ρ := ρ)
    (hw.add hw') hw' e
  simp only [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

theorem outerExactTwoJet_zero (e : ℝ × Ambient) :
    outerExactTwoJet ε J Ω height p ρ (fun _ ↦ 0) e = 0 := by
  have h := outerExactTwoJet_sub (ε := ε) (J := J) (Ω := Ω) (height := height) (p := p) (ρ := ρ)
    (w := fun _ ↦ 0) (w' := fun _ ↦ 0) contDiff_const contDiff_const e
  simp only [sub_self] at h
  exact h

theorem outerExactTwoJet_sum {ι : Type*} (s : Finset ι) {f : ι → Phys → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (e : ℝ × Ambient) :
    outerExactTwoJet ε J Ω height p ρ (fun z ↦ ∑ k ∈ s, f k z) e =
      ∑ k ∈ s, outerExactTwoJet ε J Ω height p ρ (f k) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using outerExactTwoJet_zero e
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [outerExactTwoJet_add (hf k) (ContDiff.sum fun k _ ↦ hf k), ih]

end TwoJet

/-- The bounds at a point with weaker constants. -/
theorem OuterExactPointBounds.mono {M : ℕ} {C m Λ Λ' lam tau θ r r' σ σ' s₀ Ctr : ℝ}
    {b : List MixedLetter → FiniteAcousticBackground}
    (h : OuterExactPointBounds mode M C m Λ lam tau θ r σ s₀ Ctr ε α L J Ω b) (hΛ : Λ ≤ Λ')
    (hr : r' ≤ r) (hσ : σ ≤ σ') :
    OuterExactPointBounds mode M C m Λ' lam tau θ r' σ' s₀ Ctr ε α L J Ω b :=
  ⟨fun p hp ↦ (h.background_le p hp).trans hΛ, h.mass, h.flux, h.reaction, h.rotation, h.angular,
    fun p hp ↦ (h.residual p hp).trans hσ, fun v u hv hu ↦ h.domain v u (hv.trans hr) (hu.trans hr),
    fun v u hv hu i hi ↦ (h.derivative_le v u (hv.trans hr) (hu.trans hr) i hi).trans hΛ,
    fun v u hv hu ↦ h.mass_lower v u (hv.trans hr) (hu.trans hr),
    fun v u hv hu ↦ h.principal v u (hv.trans hr) (hu.trans hr)⟩

section Glue

variable {ι : Type*} [Fintype ι] {ref : ι → Phys → ℝ} {χ : ι → Space → ℝ} {N₀ M : ℕ}

/-- The comparison joined by a partition of unity in the direction. -/
@[expose] noncomputable def outerExactJoin (χ : ι → Space → ℝ) (ref : ι → Phys → ℝ) (z : Phys) : ℝ :=
  ∑ k, χ k z.2.2 * ref k z

theorem contDiff_outerExactJoin (hχ : ∀ k, ContDiff ℝ ∞ (χ k)) (href : ∀ k, ContDiff ℝ ∞ (ref k)) :
    ContDiff ℝ ∞ (outerExactJoin χ ref) :=
  ContDiff.sum fun k _ ↦ ((hχ k).comp contDiff_snd.snd).mul (href k)

theorem periodic_outerExactJoin (hrefp : ∀ k, AcousticPhysicalPeriodic (ref k)) :
    AcousticPhysicalPeriodic (outerExactJoin χ ref) := by
  intro i z
  have hy : (z + acousticPhysicalAnglePeriod i).2.2 = z.2.2 := add_zero _
  simp only [outerExactJoin, hy, hrefp _ i z]

/-- The size of the change of a comparison which is caused by the partition of unity, with
`N₀` overlapping supports, words of length `M`, and sizes `Λχ` and `η`. -/
noncomputable def outerExactJoinSize (N₀ M : ℕ) (Λχ η : ℝ) : ℝ :=
  N₀ * (2 ^ M * (‖outerExactLeibniz‖ * (Λχ * η)))

/-- Near a point of the support of `χ j` the joined comparison is the `j`-th one up to the
pairwise differences there, with all words. -/
private theorem norm_join_sub_word_le {pole : UnitSphere} {ρ : Space → UnitSphere} {Λχ η : ℝ}
    (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole (1 / 2))
    (hχ : ∀ k, ContDiff ℝ ∞ (χ k)) (href : ∀ k, ContDiff ℝ ∞ (ref k))
    (hsum : ∀ y : Space, 1 / 2 < ‖y‖ → ∑ k, χ k y = 1) (hΛχ : 0 ≤ Λχ) (hη : 0 ≤ η) (j : ι)
    (e : ℝ × Ambient) [DecidablePred fun k ↦ (ρ e.2.2 : Space) ∈ tsupport (χ k)]
    (hcount : (Finset.univ.filter fun k ↦ (ρ e.2.2 : Space) ∈ tsupport (χ k)).card ≤ N₀)
    (hdiff : ∀ k, (ρ e.2.2 : Space) ∈ tsupport (χ k) → ∀ p : List MixedLetter, p.length ≤ M →
      ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height pole ρ (fun z ↦ ref k z - ref j z)) p e‖ ≤ η)
    (hcut : ∀ k, (ρ e.2.2 : Space) ∈ tsupport (χ k) → ∀ p : List MixedLetter, p.length ≤ M →
      ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height pole ρ (fun z ↦ χ k z.2.2)) p e‖ ≤ Λχ)
    (p : List MixedLetter) (hp : p.length ≤ M) :
    ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height pole ρ
      (fun z ↦ outerExactJoin χ ref z - ref j z)) p e‖ ≤ outerExactJoinSize N₀ M Λχ η := by
  let T (w : Phys → ℝ) := outerExactTwoJet ε J Ω height pole ρ w
  have hχs (k : ι) : ContDiff ℝ ∞ (fun z : Phys ↦ χ k z.2.2) := (hχ k).comp contDiff_snd.snd
  have hds (k : ι) : ContDiff ℝ ∞ (fun z ↦ ref k z - ref j z) := (href k).sub (href j)
  have hTs {w : Phys → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (T w) :=
    contDiff_outerExactTwoJet hε hh hrate hρ hcap hw
  let S (k : ι) (q : ℝ × Ambient) := outerExactLeibniz (T (fun z ↦ χ k z.2.2) q)
    (T (fun z ↦ ref k z - ref j z) q)
  have hSs (k : ι) : ContDiff ℝ ∞ (S k) :=
    (outerExactLeibniz.contDiff.comp (hTs (hχs k))).clm_apply (hTs (hds k))
  -- The two-jet of the difference is the sum of the products.
  have hfun : T (fun z ↦ outerExactJoin χ ref z - ref j z) = fun q ↦ ∑ k, S k q := by
    funext q
    have hev : (fun z ↦ outerExactJoin χ ref z - ref j z) =ᶠ[𝓝 (outerExactFoot height ρ q)]
        fun z ↦ ∑ k, χ k z.2.2 * (ref k z - ref j z) := by
      have hn : (1 / 2 : ℝ) < ‖(outerExactFoot height ρ q).2.2‖ := by
        change (1 / 2 : ℝ) < ‖(ρ q.2.2 : Space)‖
        rw [mem_sphere_zero_iff_norm.mp (ρ q.2.2).property]
        norm_num
      have hc : ContinuousAt (fun z : Phys ↦ ‖z.2.2‖) (outerExactFoot height ρ q) :=
        (continuous_snd.snd.norm).continuousAt
      filter_upwards [hc.eventually_const_lt hn] with z hz
      simp only [outerExactJoin, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum z.2.2 hz,
        one_mul]
    refine (outerExactTwoJet_congr hev).trans ?_
    rw [outerExactTwoJet_sum Finset.univ (fun k ↦ (hχs k).mul (hds k))]
    exact Finset.sum_congr rfl fun k _ ↦ outerExactTwoJet_mul (hχs k) (hds k) q
  change ‖dampingAmbientWord J (T fun z ↦ outerExactJoin χ ref z - ref j z) p e‖ ≤ _
  rw [hfun, outerExactWord_sum Finset.univ (fun k _ ↦ hSs k)]
  change ‖∑ k, dampingAmbientWord J (S k) p e‖ ≤ _
  -- Outside the support the products vanish near the point.
  have hzero (k : ι) (hk : (ρ e.2.2 : Space) ∉ tsupport (χ k)) :
      dampingAmbientWord J (S k) p e = 0 := by
    have hc : Tendsto (fun q : ℝ × Ambient ↦ (ρ q.2.2 : Space)) (𝓝 e) (𝓝 (ρ e.2.2 : Space)) :=
      (hρ.continuous.comp continuous_snd.snd).tendsto e
    have hev : S k =ᶠ[𝓝 e] fun _ ↦ 0 := by
      have hχ₀ : ∀ᶠ q in 𝓝 e, χ k =ᶠ[𝓝 (ρ q.2.2 : Space)] fun _ ↦ 0 :=
        hc.eventually ((notMem_tsupport_iff_eventuallyEq.mp hk).eventually_nhds)
      filter_upwards [hχ₀] with q hq
      have h₁ : (fun z : Phys ↦ χ k z.2.2) =ᶠ[𝓝 (outerExactFoot height ρ q)] fun _ ↦ 0 :=
        (continuous_snd.snd.tendsto (outerExactFoot height ρ q)).eventually hq
      have h₂ : T (fun z ↦ χ k z.2.2) q = 0 :=
        (outerExactTwoJet_congr h₁).trans (outerExactTwoJet_zero q)
      simp only [S, h₂, map_zero, zero_apply]
    rw [(outerExactWord_congr hev p).self_of_nhds]
    have h := outerExactWord_clm (J := J) (0 : ℝ →L[ℝ] OuterExactJetSpace)
      (F := fun _ : ℝ × Ambient ↦ (0 : ℝ)) contDiff_const p
    simp only [zero_apply] at h
    rw [h]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k ↦ (ρ e.2.2 : Space) ∈ tsupport (χ k)),
    Finset.sum_eq_zero (s := Finset.univ.filter fun k ↦ ¬(ρ e.2.2 : Space) ∈ tsupport (χ k))
      (fun k hk ↦ hzero k (Finset.mem_filter.mp hk).2), add_zero]
  refine (norm_sum_le _ _).trans ?_
  have hterm (k : ι) (hk : k ∈ Finset.univ.filter fun k ↦ (ρ e.2.2 : Space) ∈ tsupport (χ k)) :
      ‖dampingAmbientWord J (S k) p e‖ ≤ 2 ^ M * (‖outerExactLeibniz‖ * (Λχ * η)) :=
    norm_outerExactWord_bilin_le outerExactLeibniz (hTs (hχs k)) (hTs (hds k)) hΛχ
      (hcut k (Finset.mem_filter.mp hk).2) (hdiff k (Finset.mem_filter.mp hk).2) p hp
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount)
    (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg outerExactLeibniz) (mul_nonneg hΛχ hη)))

/-- Section 6.3, one comparison from local ones. The local comparisons `ref k` satisfy the bounds of
(6.9) at the points over the support of `χ k`, in the caps of the net. On a common part of two
supports the scaled two-jets of `ref k - ref j` and their words are at most `η`; those of the
functions `χ k` are at most `Λχ`. At most `N₀` supports meet at a point of the sphere. Then the
joined comparison satisfies all the bounds on the sphere, with `2 C` in place of `C` and with the
residual increased by a multiple of `Λχ η`, provided `η` is small compared with the constants, with
no condition on the number of local comparisons or on `J`. -/
theorem outerExactComparison_of_charts {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} {p : ℕ} {C Λ Λχ r σ σ' η lam tau w a b c s₀ Ctr : ℝ}
    {m₀ : ℝ → ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hJ : 1 ≤ J) (hnet : OuterExactNet pole ρ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ)
    (hl : 0 < lam) (hl₁ : lam ≤ 1) (hτ : 0 < tau) (hτ₁ : tau ≤ 1) (hw : 0 < w) (hw₁ : w ≤ 1)
    (hc : ∀ t ∈ Icc a b, c ≤ m₀ t) (hχ : ∀ k, ContDiff ℝ ∞ (χ k))
    (href : ∀ k, ContDiff ℝ ∞ (ref k)) (hrefp : ∀ k, AcousticPhysicalPeriodic (ref k))
    (hsum : ∀ y : Space, 1 / 2 < ‖y‖ → ∑ k, χ k y = 1) (hΛχ : 0 ≤ Λχ) (hη : 0 ≤ η)
    (hcount : ∀ (y : UnitSphere) (s : Finset ι), (∀ k ∈ s, (y : Space) ∈ tsupport (χ k)) → s.card ≤ N₀)
    (hlocal : ∀ i j, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      (ρ i y : Space) ∈ tsupport (χ j) →
      OuterExactPointBounds mode M C (m₀ t) Λ lam tau w r σ s₀ Ctr ε α L J Ω
        (outerExactCapWord mode ε J Ω height (ref j) (pole i) (ρ i) (t, (θ, (y : Space)))))
    (hdiff : ∀ i j k, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      (ρ i y : Space) ∈ tsupport (χ j) → (ρ i y : Space) ∈ tsupport (χ k) →
      ∀ q : List MixedLetter, q.length ≤ M → ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height
        (pole i) (ρ i) (fun z ↦ ref k z - ref j z)) q (t, (θ, (y : Space)))‖ ≤ η)
    (hcut : ∀ i k, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), (ρ i y : Space) ∈ tsupport (χ k) →
      ∀ q : List MixedLetter, q.length ≤ M → ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height
        (pole i) (ρ i) (fun z ↦ χ k z.2.2)) q (t, (θ, (y : Space)))‖ ≤ Λχ)
    (hs₁ : outerExactJoinSize N₀ M Λχ η ≤ 1) (hs₂ : outerExactJoinSize N₀ M Λχ η ≤ r / 2)
    (hs₃ : outerExactPointConstant M Λ * outerExactJoinSize N₀ M Λχ η ≤ C * tau)
    (hs₄ : outerExactPointConstant M Λ * outerExactJoinSize N₀ M Λχ η ≤ C * lam)
    (hs₅ : outerExactPointConstant M Λ * outerExactJoinSize N₀ M Λχ η ≤ C * w)
    (hΛ' : Λ + 1 ≤ (ε ^ p)⁻¹) (hr' : ε ^ p ≤ r / 2)
    (hσ' : σ + outerExactPointConstant M Λ * outerExactJoinSize N₀ M Λχ η ≤ σ') :
    OuterExactComparison mode M (2 * C) m₀ lam tau w p σ' ε α L J Ω height (outerExactJoin χ ref)
      a b c s₀ Ctr pole ρ := by
  classical
  have hjoin := contDiff_outerExactJoin hχ href
  refine outerExactComparison_of_pointBounds hε hnet hh hhp hrate hjoin (periodic_outerExactJoin hrefp)
    hc fun i t ht θ y ↦ ?_
  let e : ℝ × Ambient := (t, (θ, (y : Space)))
  -- One of the functions of the partition does not vanish at the point.
  obtain ⟨j, hj⟩ : ∃ j, (ρ i y : Space) ∈ tsupport (χ j) := by
    by_contra hne
    push Not at hne
    have h₀ : ∑ k, χ k (ρ i y : Space) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ image_eq_zero_of_notMem_tsupport (hne k)
    rw [hsum _ (by rw [mem_sphere_zero_iff_norm.mp (ρ i y).property]; norm_num)] at h₀
    exact one_ne_zero h₀
  let T := outerExactTwoJet ε J Ω height (pole i) (ρ i) (fun z ↦ outerExactJoin χ ref z - ref j z)
  have hTs : ContDiff ℝ ∞ T := contDiff_outerExactTwoJet hε.ne' hh hrate (hnet.smooth i) (hnet.mem i)
    (hjoin.sub (href j))
  have hword := norm_join_sub_word_le (Ω := Ω) (J := J) (M := M)
    (N₀ := N₀) hε.ne' hh hrate (hnet.smooth i) (hnet.mem i) hχ href hsum hΛχ hη j e
    (hcount (ρ i y) _ fun k hk ↦ (Finset.mem_filter.mp hk).2)
    (fun k hk ↦ hdiff i j k t ht θ y hj hk) (fun k hk ↦ hcut i k t ht θ y hk)
  let Q : OuterExactJetSpace →L[ℝ] FiniteAcousticBackground :=
    outerExactShift.comp (ContinuousLinearMap.snd ℝ _ _)
  have hb (q : List MixedLetter) (_ : q.length ≤ M) :
      outerExactCapWord mode ε J Ω height (outerExactJoin χ ref) (pole i) (ρ i) e q =
        outerExactCapWord mode ε J Ω height (ref j) (pole i) (ρ i) e q +
          outerExactShift (dampingAmbientWord J T q e).2 := by
    have hF : outerExactCapBackground mode ε J Ω height (outerExactJoin χ ref) (pole i) (ρ i) =
        fun e ↦ outerExactCapBackground mode ε J Ω height (ref j) (pole i) (ρ i) e + Q (T e) :=
      funext fun e ↦ outerExactCapBackground_eq_add hjoin (href j) e
    have hs := contDiff_outerExactCapBackground (mode := mode) (J := J) (Ω := Ω) hε.ne' hh (href j)
      hrate (hnet.smooth i) (hnet.mem i)
    simp only [outerExactCapWord]
    have hQs : ContDiff ℝ ∞ (fun e ↦ Q (T e)) := Q.contDiff.comp hTs
    rw [hF, outerExactWord_add hs hQs, outerExactWord_clm Q hTs]
    rfl
  exact ((hlocal i j t ht θ y hj).perturb (e := fun q ↦ (dampingAmbientWord J T q e).2) hε hε₁ hJ hC
    hΛ hl hl₁ hτ hτ₁ hw hw₁ hs₁ hs₂ (fun q hq ↦ (norm_snd_le _).trans (hword q hq)) hb hs₃ hs₄
    hs₅).mono hΛ' hr' hσ'

end Glue

end NLW
