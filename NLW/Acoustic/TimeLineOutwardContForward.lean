module

public import NLW.Acoustic.TimeLineOutwardInverse
public import NLW.Acoustic.TimeLineOutwardContJetMul
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import all NLW.Acoustic.AcousticTubeLimit
import all NLW.Acoustic.AcousticTubeRealization
import all NLW.Acoustic.TimeLineOutwardContJetMul
import all NLW.Acoustic.TimeLineOutwardGluing
import all NLW.Acoustic.GraphCarrierPairingAssembly

/-! # The time-line right inverse by interior solve and a forward solve

The continuation in the proof of Theorem 3(ii), which uses Lemma 6.5 on the surfaces (4.8). The
paper does not evolve on spheres: it evolves on tilted graphs `κ = B(s)`, on which the time matrix
of the symmetric system (6.6) is positive. Here the foliation is given by the level sets of a smooth
function `τ` of the slow time and of `y`, and positivity of the time matrix is the statement that
the principal form of the operator is uniformly negative on `dτ`.

The results are a conditional gluing for a general time function `τ`. The paper's foliation near `κ
= 1` is by the tilted graphs `κ = B(s)`, and their spacelikeness is an explicit input here
(`TimeLineOutwardContSpacelike`). Spheres can serve as sections only after the crossing (`κ < 1 /
R`, with `R` as in (2.6)), whereas interior exactness stops at `κ > 1`.

The initial data are removed by a cutoff `χ` of `τ` equal to one for `τ ≤ a`
and zero for `τ ≥ b`: if `U` solves the interior equation on the ball of
radius `r₁`, then `χ U + V` solves the equation on the ball of radius `R` when
`V` solves, on an annulus and with zero data for `τ < a`, the equation with
the source `(1 - χ) F - [L, χ] U`. The commutator `[L, χ]` involves only the
first derivatives of `U`, so this source is bounded in `H⁴⁰` by the norms of
`F` and `U`; no section has to be chosen, no traces have to be matched and no
uniqueness on the overlap is needed.

The remaining analytic step is `TimeLineOutwardForwardSolve`, the forward
Cauchy problem with vanishing data for the symmetric-hyperbolic system with
`τ` as evolution variable. No condition is imposed on the outer sphere.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B
local notation "μ[" B "]" => volume.restrict (Ω[B])

/-- Theorem 3(ii): the coefficients of the time-line operator of every admissible graph have
uniformly bounded derivatives through order 40 on the cylinder over the ball of radius `R`. -/
@[expose] def TimeLineOutwardContCoefficientBounds (α R : ℝ) (profile : ℝ → ST → ℝ) : Prop :=
  ∃ δmax > (0 : ℝ), ∃ γmax > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ M ≥ (0 : ℝ),
    ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ (Ω[Metric.ball (0 : Space) R]) →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[Metric.ball (0 : Space) R],
        ‖iteratedFDerivWithin ℝ j (ψ - profile δ) (Ω[Metric.ball (0 : Space) R]) z‖ ≤ ε) →
      ∀ q : Q,
        ContDiffOn ℝ (41 : ℕ) (graphTrialTimeLineCoefficient α δ γ ψ q)
          (Ω[Metric.ball (0 : Space) R]) ∧
        ∀ j ≤ (40 : ℕ), ∀ z ∈ Ω[Metric.ball (0 : Space) R],
          ‖iteratedFDeriv ℝ j (graphTrialTimeLineCoefficient α δ γ ψ q) z‖ ≤ M

/-- The principal form of the time-line operator on the covector `dτ`. -/
def timeLineOutwardContSymbol (α δ γ : ℝ) (ψ τ : ST → ℝ) (z : ST) : ℝ :=
  ∑ i, ∑ j, graphTrialTimeLineCoefficient α δ γ ψ (some (.inr (i, j))) z *
    spacetimeBasisPartial i τ z * spacetimeBasisPartial j τ z

/-- Theorem 3(ii) with the graph foliation (4.8): for every admissible graph the level sets of `τ`
above the initial level `a` satisfy the symbol inequality `symbol ≤ -μ₀` on the cylinder over the
ball of radius `R`. This is only the stated inequality; it is meaningful as a positivity statement
only when `0 < μ₀`. -/
@[expose] def TimeLineOutwardContSpacelike (α a R μ₀ : ℝ) (τ : ST → ℝ)
    (profile : ℝ → ST → ℝ) : Prop :=
  ∃ δmax > (0 : ℝ), ∃ γmax > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ (Ω[Metric.ball (0 : Space) R]) →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[Metric.ball (0 : Space) R],
        ‖iteratedFDerivWithin ℝ j (ψ - profile δ) (Ω[Metric.ball (0 : Space) R]) z‖ ≤ ε) →
      ∀ z ∈ Ω[Metric.ball (0 : Space) R], a ≤ τ z →
        timeLineOutwardContSymbol α δ γ ψ τ z ≤ -μ₀

/-- Theorem 3(ii), the forward Cauchy problem of the continuation on the graph foliation `τ = const`
(Section 6.2, (6.6)): whenever the time matrix is positive above the initial level `a`, every
compatible order-40 source on the cylinder over the annulus `r₀ < ‖y‖ < R` vanishing for `τ < a` has
an order-41 solution on the annulus vanishing for `τ < a`, with a uniform bound. Nothing is imposed
on the outer sphere. -/
@[expose] def TimeLineOutwardForwardSolve (α r₀ a R μ₀ : ℝ) (τ : ST → ℝ)
    (profile : ℝ → ST → ℝ) : Prop :=
  ∃ δmax > (0 : ℝ), ∃ γmax > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ (Ω[Metric.ball (0 : Space) R]) →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[Metric.ball (0 : Space) R],
        ‖iteratedFDerivWithin ℝ j (ψ - profile δ) (Ω[Metric.ball (0 : Space) R]) z‖ ≤ ε) →
      (∀ z ∈ Ω[Metric.ball (0 : Space) R], a ≤ τ z →
        timeLineOutwardContSymbol α δ γ ψ τ z ≤ -μ₀) →
      ∀ G : AcousticSegmentJet 40 univ (timeLineOutwardAnnulus r₀ R),
        (∀ (b c : AcousticMultiIndex 40) (i : Fin 4), b.IsSuccessor c i →
          AcousticSegmentIBP (Ω[timeLineOutwardAnnulus r₀ R]) i (G b) (G c)) →
        (∀ b, ∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R], τ z < a → G b z = 0) →
        ∃ V : AcousticSegmentJet 41 univ (timeLineOutwardAnnulus r₀ R),
          (∀ (b c : AcousticMultiIndex 41) (i : Fin 4), b.IsSuccessor c i →
            AcousticSegmentIBP (Ω[timeLineOutwardAnnulus r₀ R]) i (V b) (V c)) ∧
          (∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R],
            ∑ q, graphTrialTimeLineCoefficient α δ γ ψ q z *
              V (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
              G (AcousticMultiIndex.zero 40) z) ∧
          (∀ b, ∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R], τ z < a → V b z = 0) ∧
          ‖V‖ ≤ C * ‖G‖

section Jets

variable {I : Set ℝ} {B : Set Space} {Ω : Set ST} {i : Fin 4}

private theorem timeLineOutwardCont_pairing (w : Lp ℝ 2 (volume.restrict (I ×ˢ B)))
    {ψ : ST → ℝ} (hψ : MemLp ψ 2 (volume.restrict (I ×ˢ B))) :
    (∫ z, w z * ψ z ∂volume.restrict (I ×ˢ B)) = inner ℝ (hψ.toLp ψ) w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp] with z hz
  rw [hz]
  rfl

private theorem timeLineOutwardCont_ibp_iff (u v : Lp ℝ 2 (volume.restrict (I ×ˢ B))) :
    AcousticSegmentIBP Ω i u v ↔
      ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∀ (h₁ : MemLp (spacetimeBasisPartial i φ) 2 (volume.restrict (I ×ˢ B)))
          (h₂ : MemLp φ 2 (volume.restrict (I ×ˢ B))),
          inner ℝ (h₁.toLp _) u = -inner ℝ (h₂.toLp _) v := by
  constructor
  · intro h φ hφ hc hs h₁ h₂
    rw [← timeLineOutwardCont_pairing, ← timeLineOutwardCont_pairing]
    exact h φ hφ hc hs
  · intro h φ hφ hc hs
    have h₁ : MemLp (spacetimeBasisPartial i φ) 2 (volume.restrict (I ×ˢ B)) :=
      Continuous.memLp_of_hasCompactSupport
        (show Continuous (spacetimeBasisPartial i φ) from
          (hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hc.fderiv_apply ℝ (spacetimeBasisDirection i))
    have h₂ : MemLp φ 2 (volume.restrict (I ×ˢ B)) :=
      hφ.continuous.memLp_of_hasCompactSupport hc
    rw [timeLineOutwardCont_pairing u h₁, timeLineOutwardCont_pairing v h₂]
    exact h φ hφ hc hs h₁ h₂

/-- The weak-derivative identity is additive in the pair of entries. -/
theorem acousticSegmentIBP_add {u v u' v' : Lp ℝ 2 (volume.restrict (I ×ˢ B))}
    (h : AcousticSegmentIBP Ω i u v) (h' : AcousticSegmentIBP Ω i u' v') :
    AcousticSegmentIBP Ω i (u + u') (v + v') := by
  rw [timeLineOutwardCont_ibp_iff] at h h' ⊢
  intro φ hφ hc hs h₁ h₂
  rw [inner_add_right, inner_add_right, h φ hφ hc hs h₁ h₂, h' φ hφ hc hs h₁ h₂, neg_add]

/-- The weak-derivative identity is compatible with differences. -/
theorem acousticSegmentIBP_sub {u v u' v' : Lp ℝ 2 (volume.restrict (I ×ˢ B))}
    (h : AcousticSegmentIBP Ω i u v) (h' : AcousticSegmentIBP Ω i u' v') :
    AcousticSegmentIBP Ω i (u - u') (v - v') := by
  rw [timeLineOutwardCont_ibp_iff] at h h' ⊢
  intro φ hφ hc hs h₁ h₂
  rw [inner_sub_right, inner_sub_right, h φ hφ hc hs h₁ h₂, h' φ hφ hc hs h₁ h₂]
  ring

theorem acousticSegmentIBP_zero :
    AcousticSegmentIBP (I := I) (B := B) Ω i 0 0 := by
  rw [timeLineOutwardCont_ibp_iff]
  intro φ _ _ _ h₁ h₂
  rw [inner_zero_right, inner_zero_right, neg_zero]

/-- The weak-derivative identity is stable under finite sums. -/
theorem acousticSegmentIBP_sum {ι : Type*} (s : Finset ι)
    {u v : ι → Lp ℝ 2 (volume.restrict (I ×ˢ B))}
    (h : ∀ x ∈ s, AcousticSegmentIBP Ω i (u x) (v x)) :
    AcousticSegmentIBP Ω i (∑ x ∈ s, u x) (∑ x ∈ s, v x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using acousticSegmentIBP_zero
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact acousticSegmentIBP_add (h x (Finset.mem_cons_self _ _))
      (ih fun y hy ↦ h y (Finset.mem_cons_of_mem hy))

end Jets

/-- The order-40 jet of a derivative of order at most one of an order-41 jet. -/
private def timeLineOutwardContShiftJet {B : Set Space} (b : Fin 4 → ℕ)
    (U : AcousticSegmentJet 41 univ B) : AcousticSegmentJet 40 univ B :=
  WithLp.toLp 2 fun a ↦ timeLineOutwardContEntry U ((fun j ↦ (a.val j : ℕ)) + b)

private theorem acousticSegmentIBP_shiftJet {B : Set Space} {b : Fin 4 → ℕ}
    (hb : ∑ j, b j ≤ 1) (U : AcousticSegmentJet 41 univ B)
    (hU : ∀ (a c : AcousticMultiIndex 41) (i : Fin 4), a.IsSuccessor c i →
      AcousticSegmentIBP (Ω[B]) i (U a) (U c))
    (a c : AcousticMultiIndex 40) (i : Fin 4) (h : a.IsSuccessor c i) :
    AcousticSegmentIBP (Ω[B]) i (timeLineOutwardContShiftJet b U a)
      (timeLineOutwardContShiftJet b U c) := by
  set a' : Fin 4 → ℕ := (fun j ↦ (a.val j : ℕ)) + b with ha'
  set c' : Fin 4 → ℕ := (fun j ↦ (c.val j : ℕ)) + b with hc'
  have hac : ∀ j, c' j = a' j + if j = i then 1 else 0 := by
    intro j
    simp only [ha', hc', Pi.add_apply, h j]
    ring
  have hc41 : ∑ j, c' j ≤ 41 := by
    simp only [hc', Pi.add_apply, Finset.sum_add_distrib]
    exact Nat.add_le_add c.property hb
  have ha41 : ∑ j, a' j ≤ 41 :=
    (Finset.sum_le_sum fun j _ ↦ by rw [hac j]; exact Nat.le_add_right _ _).trans hc41
  change AcousticSegmentIBP (Ω[B]) i (timeLineOutwardContEntry U a')
    (timeLineOutwardContEntry U c')
  rw [timeLineOutwardContEntry, timeLineOutwardContEntry, dite_eq_left ha41, dite_eq_left hc41]
  exact hU _ _ i hac

private theorem norm_shiftJet_le {B : Set Space} (b : Fin 4 → ℕ)
    (U : AcousticSegmentJet 41 univ B) :
    ‖timeLineOutwardContShiftJet b U‖ ≤ Fintype.card (AcousticMultiIndex 40) * ‖U‖ := by
  have hsum : ‖timeLineOutwardContShiftJet b U‖ ≤
      ∑ a, ‖timeLineOutwardContShiftJet b U a‖ := by
    rw [PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
  refine hsum.trans ((Finset.sum_le_sum fun a _ ↦
    (show ‖timeLineOutwardContShiftJet b U a‖ ≤ ‖U‖ from
      norm_timeLineOutwardContEntry_le _ _)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section Cutoff

/-- A partial derivative costs one derivative in the iterated bounds. -/
private theorem norm_iteratedFDeriv_partial_le {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4)
    (j : ℕ) (z : ST) :
    ‖iteratedFDeriv ℝ j (spacetimeBasisPartial i f) z‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f z‖ := by
  have htop : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h : spacetimeBasisPartial i f =
      (ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)) ∘ fderiv ℝ f := rfl
  have hn : ‖ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    rw [one_mul]
    refine (L.le_opNorm (spacetimeBasisDirection i)).trans_eq ?_
    have hdir : ‖spacetimeBasisDirection i‖ = 1 := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [spacetimeBasisDirection_zero]
      · rw [spacetimeBasisDirection_succ, Prod.norm_def, norm_zero]
        simp
    rw [hdir, mul_one]
  rw [h, ← norm_iteratedFDeriv_fderiv]
  refine ((ContinuousLinearMap.apply ℝ ℝ
    (spacetimeBasisDirection i)).norm_iteratedFDeriv_comp_left
      ((hd.of_le htop).contDiffAt) le_rfl).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) hn

private theorem contDiff_partial {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (spacetimeBasisPartial i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem contDiff_wordDeriv {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin 4)) :
    ContDiff ℝ ∞ (timeLineOutwardContWordDeriv l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact contDiff_partial ih i

private theorem norm_iteratedFDeriv_wordDeriv_le {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (l : List (Fin 4)) (j : ℕ) (z : ST) :
    ‖iteratedFDeriv ℝ j (timeLineOutwardContWordDeriv l f) z‖ ≤
      ‖iteratedFDeriv ℝ (j + l.length) f z‖ := by
  induction l generalizing j with
  | nil => exact le_rfl
  | cons i l ih =>
    refine (norm_iteratedFDeriv_partial_le (contDiff_wordDeriv hf l) i j z).trans
      ((ih (j + 1)).trans_eq ?_)
    rw [List.length_cons, Nat.add_right_comm, Nat.add_assoc]

/-- The cutoff in the evolution variable: one for `t ≤ a`, zero for `t ≥ b`. -/
private def timeLineOutwardContStep (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((b - t) / (b - a))

private theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (timeLineOutwardContStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private theorem step_eq_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    timeLineOutwardContStep a b t = 1 :=
  Real.smoothTransition.one_of_one_le <| (one_le_div (sub_pos.mpr hab)).mpr (by linarith)

private theorem step_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    timeLineOutwardContStep a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le

private theorem step_bounds {a b : ℝ} (hab : a < b) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ j ≤ N, ∀ t, ‖iteratedFDeriv ℝ j (timeLineOutwardContStep a b) t‖ ≤ C := by
  have htop (j : ℕ) : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hb (j : ℕ) : ∃ C, ∀ t, ‖iteratedFDeriv ℝ j (timeLineOutwardContStep a b) t‖ ≤ C := by
    have hc : Continuous (iteratedFDeriv ℝ j (timeLineOutwardContStep a b)) :=
      (contDiff_step a b).continuous_iteratedFDeriv (htop j)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨1, fun t ↦ ?_⟩
      have h0 : 0 ≤ timeLineOutwardContStep a b t := Real.smoothTransition.nonneg _
      have h1 : timeLineOutwardContStep a b t ≤ 1 := Real.smoothTransition.le_one _
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    · have hs : HasCompactSupport (iteratedFDeriv ℝ j (timeLineOutwardContStep a b)) := by
        refine HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc a b)) fun t ht ↦ ?_
        have hconst : ∃ c : ℝ, timeLineOutwardContStep a b =ᶠ[𝓝 t] fun _ ↦ c := by
          rcases lt_or_ge t a with h | h
          · exact ⟨1, eventually_of_mem (Iio_mem_nhds h) fun s hs ↦
              step_eq_one hab (le_of_lt hs)⟩
          · have h' : b < t := lt_of_not_ge fun hle ↦ ht ⟨h, hle⟩
            exact ⟨0, eventually_of_mem (Ioi_mem_nhds h') fun s hs ↦
              step_eq_zero hab (le_of_lt hs)⟩
        obtain ⟨c, hc⟩ := hconst
        rw [(hc.iteratedFDeriv ℝ j).eq_of_nhds,
          iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj), Pi.zero_apply]
      exact hc.bounded_above_of_compact_support hs
  choose C hC using hb
  have hC0 (j : ℕ) : 0 ≤ C j := (norm_nonneg _).trans (hC j 0)
  exact ⟨∑ j ∈ Finset.range (N + 1), C j, Finset.sum_nonneg fun j _ ↦ hC0 j,
    fun j hj t ↦ (hC j t).trans (Finset.single_le_sum (fun i _ ↦ hC0 i)
      (Finset.mem_range.mpr (by omega)))⟩

/-- The cutoff of the foliation function has bounded derivatives wherever the
foliation function does. -/
private theorem cutoff_bounds {a b : ℝ} (hab : a < b) {τ : ST → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {S : Set ST} {Mτ : ℝ} (N : ℕ)
    (hτb : ∀ j, 1 ≤ j → j ≤ N → ∀ z ∈ S, ‖iteratedFDeriv ℝ j τ z‖ ≤ Mτ) :
    ∃ M ≥ (0 : ℝ), ∀ j ≤ N, ∀ z ∈ S,
      ‖iteratedFDeriv ℝ j (fun z ↦ timeLineOutwardContStep a b (τ z)) z‖ ≤ M := by
  obtain ⟨C, hC, hCb⟩ := step_bounds hab N
  set D : ℝ := max 1 Mτ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨N.factorial * C * D ^ N, by positivity, fun j hj z hz ↦ ?_⟩
  have htop : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := timeLineOutwardContStep a b) (f := τ)
    (n := j) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (contDiff_step a b) hτ htop z (C := C) (D := D)
    (fun i hi ↦ hCb i (hi.trans hj) _) (fun i hi1 hi ↦
      (hτb i hi1 (hi.trans hj) z hz).trans
        ((le_max_right _ _).trans (le_self_pow₀ hD1 (by omega))))
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ hC)
    (pow_le_pow_right₀ hD1 hj) (by positivity) (by positivity))
  exact_mod_cast Nat.factorial_le hj

end Cutoff

/-- The terms of the commutator of the cutoff with a tube derivative: the
multiindex falling on the cutoff and the one remaining on the field. -/
private def timeLineOutwardContTerms : Q → List ((Fin 4 → ℕ) × (Fin 4 → ℕ))
  | none => []
  | some (.inl i) => [(Pi.single i 1, 0)]
  | some (.inr (i, j)) =>
      [(Pi.single i 1 + Pi.single j 1, 0), (Pi.single i 1, Pi.single j 1),
        (Pi.single j 1, Pi.single i 1)]

private theorem terms_spec {q : Q} {t : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (ht : t ∈ timeLineOutwardContTerms q) : ∑ j, t.1 j ≠ 0 ∧ ∑ j, t.2 j ≤ 1 := by
  rcases q with _ | i | ⟨i, j⟩
  · simp [timeLineOutwardContTerms] at ht
  · simp only [timeLineOutwardContTerms, List.mem_singleton] at ht
    subst ht
    simp
  · simp only [timeLineOutwardContTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp [Finset.sum_add_distrib]

private theorem terms_order {q : Q} {t : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (ht : t ∈ timeLineOutwardContTerms q) : ∑ j, t.1 j ≤ 2 := by
  rcases q with _ | i | ⟨i, j⟩
  · simp [timeLineOutwardContTerms] at ht
  · simp only [timeLineOutwardContTerms, List.mem_singleton] at ht
    subst ht
    simp
  · simp only [timeLineOutwardContTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp [Finset.sum_add_distrib]

private theorem count_tube_none :
    (fun j ↦ ((acousticTubeJetMultiIndex (k := 41) (by decide) (none : Q)).val j : ℕ)) =
      fun _ ↦ 0 := rfl

private theorem count_tube_first (i : Fin 4) :
    (fun j ↦ ((acousticTubeJetMultiIndex (k := 41) (by decide) (some (.inl i) : Q)).val j : ℕ)) =
      Pi.single i 1 := by
  funext j
  change [i].count j = _
  rw [List.count_singleton, Pi.single_apply]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

private theorem count_tube_second (i l : Fin 4) :
    (fun j ↦ ((acousticTubeJetMultiIndex (k := 41) (by decide)
      (some (.inr (i, l)) : Q)).val j : ℕ)) = Pi.single i 1 + Pi.single l 1 := by
  funext j
  change [i, l].count j = _
  rw [Pi.add_apply, Pi.single_apply, Pi.single_apply, List.count_cons, List.count_singleton]
  simp only [beq_iff_eq, eq_comm (a := j)]
  exact add_comm _ _

private theorem timeLineOutwardCont_entry_norm_zero {k : ℕ} {B : Set Space}
    (a : AcousticMultiIndex k) :
    ‖(0 : AcousticSegmentJet k univ B) a‖ = 0 := by
  simp

/-- Theorem 3(ii): the time-line right inverse on the cylinder over the ball of radius `R` follows
from the interior solve on the ball of radius `r₁`, the coefficient bounds, positivity of the time
matrix for the graph foliation `τ`, and the forward solve with vanishing data on that foliation. The
levels `a < b` of `τ` lie between the spheres of radii `ρ₀ < ρ₁` inside the interior ball; the
interior solution is cut off between the two levels and the forward solve removes the commutator.
The bound `0 < μ₀` makes the symbol inequality of `TimeLineOutwardContSpacelike` express strict
spacelikeness of the level sets.

This is a conditional gluing for a general time function `τ`. The paper's foliation near `κ = 1` is
by the tilted graphs `κ = B(s)`, and their spacelikeness `hsp` is an explicit input which this
result leaves open. Spheres can serve only after the crossing (`κ < 1 / R`, with `R` as in (2.6));
interior exactness stops at `κ > 1`, so `exists_timeLineOutwardContSpacelike_baseZero`, which
concerns spheres near the cone, does not supply the foliation needed for the actual seed. -/
theorem graphCarrierTimeLineRightInverse_of_interior_and_forward
    {α r₀ ρ₀ ρ₁ r₁ R a b μ₀ Mτ : ℝ} {τ : ST → ℝ} {profile : ℝ → ST → ℝ}
    (h0 : 0 ≤ r₀) (h0a : r₀ < ρ₀) (hρ : ρ₀ < ρ₁) (ha1 : ρ₁ < r₁) (h1R : r₁ ≤ R)
    (hab : a < b) (_hμ₀ : 0 < μ₀) (hτ : ContDiff ℝ ∞ τ)
    (hτb : ∀ j, 1 ≤ j → j ≤ 43 → ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      ‖iteratedFDeriv ℝ j τ z‖ ≤ Mτ)
    (hτin : ∀ z : ST, ‖z.2‖ < ρ₀ → τ z < a)
    (hτout : ∀ z : ST, ρ₁ < ‖z.2‖ → ‖z.2‖ < R → b < τ z)
    (hint : TimeLineOutwardInteriorSolve α r₁ R profile)
    (hcoef : TimeLineOutwardContCoefficientBounds α R profile)
    (hsp : TimeLineOutwardContSpacelike α a R μ₀ τ profile)
    (hfor : TimeLineOutwardForwardSolve α r₀ a R μ₀ τ profile) :
    GraphCarrierTimeLineRightInverse α R profile := by
  obtain ⟨δ₁, hδ₁, γ₁, hγ₁, ε₁, hε₁, C₁, hC₁, hsolve⟩ := hint
  obtain ⟨δ₂, hδ₂, γ₂, hγ₂, ε₂, hε₂, M, hM, hco⟩ := hcoef
  obtain ⟨δ₃, hδ₃, γ₃, hγ₃, ε₃, hε₃, C₃, hC₃, hfwd⟩ := hfor
  obtain ⟨δ₄, hδ₄, γ₄, hγ₄, ε₄, hε₄, hpos⟩ := hsp
  -- the cutoff of the foliation function
  have ha0 : 0 < ρ₀ := h0.trans_lt h0a
  set χ : ST → ℝ := fun z ↦ timeLineOutwardContStep a b (τ z) with hχdef
  have hχs : ContDiff ℝ ∞ χ := (contDiff_step a b).comp hτ
  obtain ⟨Mχ, hMχ, hχb⟩ := cutoff_bounds (S := Ω[Metric.ball (0 : Space) R]) hab hτ 43 hτb
  -- bounds of the derivatives of the cutoff of order at most two
  have hχD : ∀ g : Fin 4 → ℕ, ∑ j, g j ≤ 2 → ∀ j ≤ 40, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      ‖iteratedFDeriv ℝ j (timeLineOutwardContDeriv g χ) z‖ ≤ Mχ := by
    intro g hg j hj z hz
    have hlen := length_timeLineOutwardContWord g
    exact (norm_iteratedFDeriv_wordDeriv_le hχs _ j z).trans (hχb _ (by omega) z hz)
  set Mp : ℝ := ∑ i ∈ Finset.range 41, ((2 : ℝ) ^ 40) * M * Mχ with hMp
  have hMp0 : 0 ≤ Mp := Finset.sum_nonneg fun _ _ ↦ by positivity
  set c41 := timeLineOutwardContMulConstant 41
  set c40 := timeLineOutwardContMulConstant 40
  have hc41 : 0 ≤ c41 := timeLineOutwardContMulConstant_nonneg _
  have hc40 : 0 ≤ c40 := timeLineOutwardContMulConstant_nonneg _
  set cS : ℝ := (Fintype.card (AcousticMultiIndex 40) : ℝ)
  set CU : ℝ := c41 * Mχ with hCU
  set CF : ℝ := c40 * (1 + Mχ) with hCF
  set CK : ℝ := ∑ q : Q, ((timeLineOutwardContTerms q).map fun _ ↦ c40 * Mp * cS).sum with hCK
  have hCK0 : 0 ≤ CK := Finset.sum_nonneg fun q _ ↦ List.sum_nonneg fun x hx ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    positivity
  refine ⟨min (min δ₁ δ₄) (min δ₂ δ₃), lt_min (lt_min hδ₁ hδ₄) (lt_min hδ₂ hδ₃),
    min (min γ₁ γ₄) (min γ₂ γ₃), lt_min (lt_min hγ₁ hγ₄) (lt_min hγ₂ hγ₃),
    min (min ε₁ ε₄) (min ε₂ ε₃), lt_min (lt_min hε₁ hε₄) (lt_min hε₂ hε₃),
    CU * C₁ + C₃ * (CF + CK * C₁), by positivity, ?_⟩
  intro δ hδ γ hγ ψ hψ hclose F hF
  have hδ1 : δ ≤ δ₁ := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ δ₄ := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ2 : δ ≤ δ₂ := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ δ₃ := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ1 : |γ| ≤ γ₁ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ4 : |γ| ≤ γ₄ := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ2 : |γ| ≤ γ₂ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ3 : |γ| ≤ γ₃ := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc1 := fun j hj z hz ↦ (hclose j hj z hz).trans
    ((min_le_left (min ε₁ ε₄) (min ε₂ ε₃)).trans (min_le_left _ _))
  have hc4 := fun j hj z hz ↦ (hclose j hj z hz).trans
    ((min_le_left (min ε₁ ε₄) (min ε₂ ε₃)).trans (min_le_right _ _))
  have hc2 := fun j hj z hz ↦ (hclose j hj z hz).trans
    ((min_le_right (min ε₁ ε₄) (min ε₂ ε₃)).trans (min_le_left _ _))
  have hc3 := fun j hj z hz ↦ (hclose j hj z hz).trans
    ((min_le_right (min ε₁ ε₄) (min ε₂ ε₃)).trans (min_le_right _ _))
  obtain ⟨U, hU, hUeq, hUnorm⟩ := hsolve δ ⟨hδ.1, hδ1⟩ γ hγ1 ψ hψ hc1 F hF
  have hco' := hco δ ⟨hδ.1, hδ2⟩ γ hγ2 ψ hψ hc2
  -- domains
  let B : Set Space := Metric.ball (0 : Space) R
  let B₁ : Set Space := Metric.ball (0 : Space) r₁
  let A : Set Space := timeLineOutwardAnnulus r₀ R
  have hBo : IsOpen B := Metric.isOpen_ball
  have hB₁o : IsOpen B₁ := Metric.isOpen_ball
  have hAo : IsOpen A := isOpen_timeLineOutwardAnnulus r₀ R
  have hB₁B : B₁ ⊆ B := Metric.ball_subset_ball h1R
  have hAB : A ⊆ B := timeLineOutwardAnnulus_subset_ball r₀ R
  have hΩ₁ : Ω[B₁] ⊆ Ω[B] := prod_mono Subset.rfl hB₁B
  have hΩ₁o : IsOpen (Ω[B₁]) := isOpen_univ.prod hB₁o
  have hΩo : IsOpen (Ω[B]) := isOpen_univ.prod hBo
  -- the open sets on which the cutoff is constant
  set Nin : Set ST := {z | τ z < a} with hNin
  set Nout : Set ST := {z | b < τ z} with hNout
  have hNino : IsOpen Nin := isOpen_lt hτ.continuous continuous_const
  have hNouto : IsOpen Nout := isOpen_lt continuous_const hτ.continuous
  have hχin : EqOn χ (fun _ ↦ 1) Nin := fun z hz ↦ step_eq_one hab (le_of_lt hz)
  have hχout : EqOn χ (fun _ ↦ 0) Nout := fun z hz ↦ step_eq_zero hab (le_of_lt hz)
  have htop (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  -- the cut off interior solution
  have hχ41 : ContDiffOn ℝ (41 + 1 : ℕ) χ (Ω[B₁]) :=
    (hχs.of_le (htop _)).contDiffOn
  have hχ41b : ∀ j ≤ 41, ∀ z ∈ Ω[B₁], ‖iteratedFDeriv ℝ j χ z‖ ≤ Mχ :=
    fun j hj z hz ↦ hχb j (by omega) z (hΩ₁ hz)
  set U' := timeLineOutwardContMulJet χ U with hU'def
  have hU' : ∀ (c d : AcousticMultiIndex 41) (i : Fin 4), c.IsSuccessor d i →
      AcousticSegmentIBP (Ω[B₁]) i (U' c) (U' d) := fun c d i h ↦
    acousticSegmentIBP_timeLineOutwardContMulJet hB₁o hχ41 hχ41b U hU c d i h
  have hU'n : ‖U'‖ ≤ CU * ‖U‖ := norm_timeLineOutwardContMulJet_le hB₁o hχ41 hMχ hχ41b U
  -- the cut off source
  set χ' : ST → ℝ := fun z ↦ 1 - χ z with hχ'def
  have hχ' : ContDiffOn ℝ (40 + 1 : ℕ) χ' (Ω[B]) :=
    (contDiff_const.sub (hχs.of_le (htop _))).contDiffOn
  have hχ'b : ∀ j ≤ 40, ∀ z ∈ Ω[B], ‖iteratedFDeriv ℝ j χ' z‖ ≤ 1 + Mχ := by
    intro j hj z hz
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]
      refine (norm_sub_le _ _).trans (add_le_add (by simp) ?_)
      simpa using hχb 0 (by omega) z hz
    · have h : iteratedFDeriv ℝ j χ' z = -iteratedFDeriv ℝ j χ z := by
        have h1 : χ' = (fun _ : ST ↦ (1 : ℝ)) + -χ := by
          funext w
          simp [hχ'def, sub_eq_add_neg]
        have h2 : ContDiffAt ℝ j (-χ) z := (hχs.neg.of_le (htop _)).contDiffAt
        rw [h1, iteratedFDeriv_add_apply contDiffAt_const h2,
          iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj0), iteratedFDeriv_neg_apply,
          Pi.zero_apply, zero_add]
      rw [h, norm_neg]
      exact (hχb j (by omega) z hz).trans (le_add_of_nonneg_left zero_le_one)
  set F' := timeLineOutwardContMulJet χ' F with hF'def
  have hF' : ∀ (c d : AcousticMultiIndex 40) (i : Fin 4), c.IsSuccessor d i →
      AcousticSegmentIBP (Ω[B]) i (F' c) (F' d) := fun c d i h ↦
    acousticSegmentIBP_timeLineOutwardContMulJet hBo hχ' hχ'b F hF c d i h
  have hF'n : ‖F'‖ ≤ CF * ‖F‖ :=
    norm_timeLineOutwardContMulJet_le hBo hχ' (by positivity) hχ'b F
  -- the commutator
  let fc : Q → (Fin 4 → ℕ) × (Fin 4 → ℕ) → ST → ℝ := fun q t z ↦
    graphTrialTimeLineCoefficient α δ γ ψ q z * timeLineOutwardContDeriv t.1 χ z
  have hDs (g : Fin 4 → ℕ) : ContDiff ℝ (41 : ℕ) (timeLineOutwardContDeriv g χ) :=
    (contDiff_wordDeriv hχs _).of_le (htop _)
  have hfc (q t) : ContDiffOn ℝ (40 + 1 : ℕ) (fc q t) (Ω[B₁]) :=
    ((hco' q).1.mono hΩ₁).mul (hDs t.1).contDiffOn
  have hfcb (q) (t) (ht : t ∈ timeLineOutwardContTerms q) :
      ∀ j ≤ 40, ∀ z ∈ Ω[B₁], ‖iteratedFDeriv ℝ j (fc q t) z‖ ≤ Mp := by
    intro j hj z hz
    have hc41' : ContDiffOn ℝ (41 : ℕ) (graphTrialTimeLineCoefficient α δ γ ψ q) (Ω[B₁]) :=
      (hco' q).1.mono hΩ₁
    have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (A := ℝ) (n := j) hc41'
      (hDs t.1).contDiffOn hΩ₁o.uniqueDiffOn hz (by exact_mod_cast (show j ≤ 41 by omega))
    rw [iteratedFDerivWithin_of_isOpen j hΩ₁o hz] at h
    refine h.trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i (graphTrialTimeLineCoefficient α δ γ ψ q) (Ω[B₁]) z‖ *
        ‖iteratedFDerivWithin ℝ (j - i) (timeLineOutwardContDeriv t.1 χ) (Ω[B₁]) z‖ ≤
        (j.choose i : ℝ) * (M * Mχ) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hΩ₁o hz,
        iteratedFDerivWithin_of_isOpen (j - i) hΩ₁o hz, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul ((hco' q).2 i (hij.trans hj) z (hΩ₁ hz))
        (hχD t.1 (terms_order ht) (j - i) (by omega) z (hΩ₁ hz)) (norm_nonneg _) hM
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
      hMp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpow : (2 : ℝ) ^ j ≤ 2 ^ 40 := pow_le_pow_right₀ one_le_two hj
    calc (2 : ℝ) ^ j * (M * Mχ) ≤ 2 ^ 40 * (M * Mχ) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 1 * (2 ^ 40 * M * Mχ) := by ring
      _ ≤ (41 : ℕ) * (2 ^ 40 * M * Mχ) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  let Kt : Q → (Fin 4 → ℕ) × (Fin 4 → ℕ) → AcousticSegmentJet 40 univ B₁ := fun q t ↦
    timeLineOutwardContMulJet (fc q t) (timeLineOutwardContShiftJet t.2 U)
  set K : AcousticSegmentJet 40 univ B₁ :=
    ∑ q : Q, ((timeLineOutwardContTerms q).map (Kt q)).sum with hKdef
  have hlist : ∀ q : Q, ∀ l : List ((Fin 4 → ℕ) × (Fin 4 → ℕ)),
      (∀ t ∈ l, t ∈ timeLineOutwardContTerms q) →
      (∀ (c d : AcousticMultiIndex 40) (i : Fin 4), c.IsSuccessor d i →
        AcousticSegmentIBP (Ω[B₁]) i ((l.map (Kt q)).sum c) ((l.map (Kt q)).sum d)) ∧
      ‖(l.map (Kt q)).sum‖ ≤ (l.map fun _ ↦ c40 * Mp * cS).sum * ‖U‖ ∧
      (∀ d, ∀ᵐ z ∂μ[B₁], z ∈ Nin ∨ z ∈ Nout → (l.map (Kt q)).sum d z = 0) := by
    intro q l
    induction l with
    | nil =>
      intro _
      refine ⟨fun c d i _ ↦ by simpa using acousticSegmentIBP_zero, by simp, fun d ↦ ?_⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 (μ[B₁])] with z hz _
      exact hz
    | cons t l ih =>
      intro hl
      have ht := hl t List.mem_cons_self
      obtain ⟨h1, h2, h3⟩ := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
      have hKIBP := acousticSegmentIBP_timeLineOutwardContMulJet hB₁o (hfc q t) (hfcb q t ht)
        (timeLineOutwardContShiftJet t.2 U)
        (acousticSegmentIBP_shiftJet (terms_spec ht).2 U hU)
      refine ⟨fun c d i h ↦ ?_, ?_, fun d ↦ ?_⟩
      · rw [List.map_cons, List.sum_cons]
        exact acousticSegmentIBP_add (hKIBP c d i h) (h1 c d i h)
      · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ h2)
        refine (norm_timeLineOutwardContMulJet_le hB₁o (hfc q t) hMp0 (hfcb q t ht) _).trans ?_
        rw [mul_assoc (c40 * Mp)]
        exact mul_le_mul_of_nonneg_left (norm_shiftJet_le t.2 U) (by positivity)
      · have hzero : ∀ (O : Set ST), IsOpen O → ∀ e : ℝ, EqOn χ (fun _ ↦ e) O →
            ∀ᵐ z ∂μ[B₁], z ∈ O → Kt q t d z = 0 := by
          intro O hO e he
          refine timeLineOutwardContMulJet_eq_zero_ae hB₁o (hfc q t) (hfcb q t ht) _ hO
            (fun z hz ↦ ?_) d
          have := eqOn_zero_timeLineOutwardContDeriv hO he (terms_spec ht).1 hz
          change graphTrialTimeLineCoefficient α δ γ ψ q z *
            timeLineOutwardContDeriv t.1 χ z = 0
          rw [this, Pi.zero_apply, mul_zero]
        rw [List.map_cons, List.sum_cons]
        filter_upwards [Lp.coeFn_add (Kt q t d) ((l.map (Kt q)).sum d), h3 d,
          hzero Nin hNino 1 hχin, hzero Nout hNouto 0 hχout] with z hz hz3 hin hout hmem
        change (Kt q t d + (l.map (Kt q)).sum d : Lp ℝ 2 (μ[B₁])) z = 0
        rw [hz, Pi.add_apply, hz3 hmem, add_zero]
        exact hmem.elim hin hout
  have hsum : ∀ s : Finset Q,
      (∀ (c d : AcousticMultiIndex 40) (i : Fin 4), c.IsSuccessor d i →
        AcousticSegmentIBP (Ω[B₁]) i
          ((∑ q ∈ s, ((timeLineOutwardContTerms q).map (Kt q)).sum) c)
          ((∑ q ∈ s, ((timeLineOutwardContTerms q).map (Kt q)).sum) d)) ∧
      (∀ d, ∀ᵐ z ∂μ[B₁], z ∈ Nin ∨ z ∈ Nout →
        (∑ q ∈ s, ((timeLineOutwardContTerms q).map (Kt q)).sum) d z = 0) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨fun c d i _ ↦ by simpa using acousticSegmentIBP_zero, fun d ↦ ?_⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 (μ[B₁])] with z hz _
      exact hz
    | cons q s hq ih =>
      obtain ⟨h1, -, h3⟩ := hlist q _ fun _ h ↦ h
      refine ⟨fun c d i h ↦ ?_, fun d ↦ ?_⟩
      · rw [Finset.sum_cons]
        exact acousticSegmentIBP_add (h1 c d i h) (ih.1 c d i h)
      · rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (((timeLineOutwardContTerms q).map (Kt q)).sum d)
          ((∑ q ∈ s, ((timeLineOutwardContTerms q).map (Kt q)).sum) d), h3 d, ih.2 d]
          with z hz hz1 hz2 hmem
        change (((timeLineOutwardContTerms q).map (Kt q)).sum d +
          (∑ q ∈ s, ((timeLineOutwardContTerms q).map (Kt q)).sum) d : Lp ℝ 2 (μ[B₁])) z = 0
        rw [hz, Pi.add_apply, hz1 hmem, hz2 hmem, add_zero]
  have hK : ∀ (c d : AcousticMultiIndex 40) (i : Fin 4), c.IsSuccessor d i →
      AcousticSegmentIBP (Ω[B₁]) i (K c) (K d) := (hsum Finset.univ).1
  have hK0 : ∀ d, ∀ᵐ z ∂μ[B₁], z ∈ Nin ∨ z ∈ Nout → K d z = 0 := (hsum Finset.univ).2
  have hKn : ‖K‖ ≤ CK * ‖U‖ := by
    rw [hKdef, hCK, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ (hlist q _ fun _ h ↦ h).2.1)
  -- extensions by zero from the smaller ball to the ball
  have hext : ∀ {k : ℕ} (V : AcousticSegmentJet k univ B₁),
      (∀ (c d : AcousticMultiIndex k) (i : Fin 4), c.IsSuccessor d i →
        AcousticSegmentIBP (Ω[B₁]) i (V c) (V d)) →
      (∀ d, ∀ᵐ z ∂μ[B₁], z ∈ Nout → V d z = 0) →
      ∃ G : AcousticSegmentJet k univ B,
        (∀ (c d : AcousticMultiIndex k) (i : Fin 4), c.IsSuccessor d i →
          AcousticSegmentIBP (Ω[B]) i (G c) (G d)) ∧
        (∀ c, (G c : ST → ℝ) =ᵐ[μ[B₁]] V c) ∧
        (∀ c, ∀ᵐ z ∂μ[timeLineOutwardAnnulus ρ₁ R], G c z = 0) ∧ ‖G‖ ≤ ‖V‖ := by
    intro k V hV hV0
    have hzero : ∀ (c : AcousticMultiIndex k),
        ((0 : AcousticSegmentJet k univ (timeLineOutwardAnnulus ρ₁ R)) c : ST → ℝ)
          =ᵐ[μ[timeLineOutwardAnnulus ρ₁ R]] 0 := fun c ↦ Lp.coeFn_zero ℝ 2 _
    obtain ⟨G, hG, hGV, hGW, hGn⟩ := exists_timeLineOutward_glued_jet
      (h0.trans (h0a.le.trans hρ.le)) ha1 h1R V
      (0 : AcousticSegmentJet k univ (timeLineOutwardAnnulus ρ₁ R)) hV
      (fun c d i _ ↦ by simpa using acousticSegmentIBP_zero)
      (fun c ↦ by
        have hsub : Ω[B₁ ∩ timeLineOutwardAnnulus ρ₁ R] ⊆ Ω[B₁] :=
          prod_mono Subset.rfl inter_subset_left
        have hsub' : Ω[B₁ ∩ timeLineOutwardAnnulus ρ₁ R] ⊆ Ω[timeLineOutwardAnnulus ρ₁ R] :=
          prod_mono Subset.rfl inter_subset_right
        filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) (hV0 c),
          ae_mono (Measure.restrict_mono_set _ hsub') (hzero c),
          ae_restrict_mem (MeasurableSet.univ.prod
            (hB₁o.measurableSet.inter (isOpen_timeLineOutwardAnnulus ρ₁ R).measurableSet))]
          with z hz hz' hmem
        have hy := mem_timeLineOutwardAnnulus.mp hmem.2.2
        rw [hz', hz (hτout z hy.1 hy.2), Pi.zero_apply])
    refine ⟨G, hG, hGV, fun c ↦ ?_, ?_⟩
    · filter_upwards [hGW c, hzero c] with z hz hz'
      rw [hz, hz', Pi.zero_apply]
    · simpa using hGn
  obtain ⟨G₁, hG₁, hG₁U, hG₁0, hG₁n⟩ := hext U' hU' fun d ↦
    timeLineOutwardContMulJet_eq_zero_ae hB₁o hχ41 hχ41b U hNouto hχout d
  obtain ⟨E, hE, hEK, hE0, hEn⟩ := hext K hK fun d ↦ by
    filter_upwards [hK0 d] with z hz hmem
    exact hz (Or.inr hmem)
  -- the source of the forward problem
  set H : AcousticSegmentJet 40 univ B := F' - E with hHdef
  have hH : ∀ (c d : AcousticMultiIndex 40) (i : Fin 4), c.IsSuccessor d i →
      AcousticSegmentIBP (Ω[B]) i (H c) (H d) := fun c d i h ↦
    acousticSegmentIBP_sub (hF' c d i h) (hE c d i h)
  set G := timeLineOutwardRestrictJet hAB H with hGdef
  have hG : ∀ (c d : AcousticMultiIndex 40) (i : Fin 4), c.IsSuccessor d i →
      AcousticSegmentIBP (Ω[A]) i (G c) (G d) := fun c d i h ↦
    acousticSegmentIBP_timeLineOutwardRestrictJet hAo.measurableSet hAB H (hH c d i h)
  -- almost-everywhere values of the source
  have hHae (c : AcousticMultiIndex 40) : (H c : ST → ℝ) =ᵐ[μ[B]] fun z ↦ F' c z - E c z :=
    Lp.coeFn_sub (F' c) (E c)
  have hGae (c : AcousticMultiIndex 40) : (G c : ST → ℝ) =ᵐ[μ[A]] fun z ↦ F' c z - E c z :=
    (timeLineOutwardRestrictJet_apply_ae hAB H c).trans
      (ae_mono (Measure.restrict_mono_set _ (prod_mono Subset.rfl hAB)) (hHae c))
  have hF'0 (c : AcousticMultiIndex 40) : ∀ᵐ z ∂μ[B], z ∈ Nin → F' c z = 0 := by
    refine timeLineOutwardContMulJet_eq_zero_ae hBo hχ' hχ'b F hNino (fun z hz ↦ ?_) c
    simp [hχ'def, hχin hz]
  have hEin (c : AcousticMultiIndex 40) : ∀ᵐ z ∂μ[B₁], z ∈ Nin → E c z = 0 := by
    filter_upwards [hEK c, hK0 c] with z hz hz' hmem
    rw [hz, hz' (Or.inl hmem)]
  have hle₁ : μ[B₁] ≤ μ[B] := Measure.restrict_mono_set _ hΩ₁
  have hleA : μ[A] ≤ μ[B] := Measure.restrict_mono_set _ (prod_mono Subset.rfl hAB)
  have hNinB : ∀ z : ST, z ∈ Ω[B] → z ∈ Nin → z ∈ Ω[B₁] := by
    intro z hz hmem
    refine ⟨mem_univ _, mem_ball_zero_iff.mpr (lt_of_not_ge fun hle ↦ ?_)⟩
    have h := hτout z (ha1.trans_le hle) (mem_ball_zero_iff.mp hz.2)
    exact absurd ((show τ z < a from hmem).trans hab) (not_lt.mpr h.le)
  have hG0 : ∀ c, ∀ᵐ z ∂μ[A], τ z < a → G c z = 0 := by
    intro c
    have hEB : ∀ᵐ z ∂μ[B], z ∈ Nin → E c z = 0 := by
      have h := hEin c
      rw [ae_restrict_iff' hΩ₁o.measurableSet] at h
      rw [ae_restrict_iff' hΩo.measurableSet]
      filter_upwards [h] with z hz hzB hmem
      exact hz (hNinB z hzB hmem) hmem
    filter_upwards [hGae c, ae_mono hleA (hF'0 c), ae_mono hleA hEB] with z hz h1 h2 hmem
    rw [hz, h1 hmem, h2 hmem, sub_zero]
  obtain ⟨V, hV, hVeq, hV0, hVn⟩ := hfwd δ ⟨hδ.1, hδ3⟩ γ hγ3 ψ hψ hc3
    (hpos δ ⟨hδ.1, hδ4⟩ γ hγ4 ψ hψ hc4) G hG hG0
  -- extension by zero of the forward solution to the ball
  have haR : ρ₀ ≤ R := (hρ.trans ha1).le.trans h1R
  have hzeroa : ∀ (c : AcousticMultiIndex 41),
      ((0 : AcousticSegmentJet 41 univ (Metric.ball (0 : Space) ρ₀)) c : ST → ℝ)
        =ᵐ[μ[Metric.ball (0 : Space) ρ₀]] 0 := fun c ↦ Lp.coeFn_zero ℝ 2 _
  obtain ⟨G₂, hG₂, hG₂0, hG₂V, hG₂n⟩ := exists_timeLineOutward_glued_jet h0 h0a haR
    (0 : AcousticSegmentJet 41 univ (Metric.ball (0 : Space) ρ₀)) V
    (fun c d i _ ↦ by simpa using acousticSegmentIBP_zero) hV
    (fun c ↦ by
      have hsub : Ω[Metric.ball (0 : Space) ρ₀ ∩ A] ⊆ Ω[Metric.ball (0 : Space) ρ₀] :=
        prod_mono Subset.rfl inter_subset_left
      have hsub' : Ω[Metric.ball (0 : Space) ρ₀ ∩ A] ⊆ Ω[A] :=
        prod_mono Subset.rfl inter_subset_right
      filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub') (hV0 c),
        ae_mono (Measure.restrict_mono_set _ hsub) (hzeroa c),
        ae_restrict_mem (MeasurableSet.univ.prod
          (Metric.isOpen_ball.measurableSet.inter hAo.measurableSet))] with z hz hz' hmem
      rw [hz', hz (hτin z (mem_ball_zero_iff.mp hmem.2.1)), Pi.zero_apply])
  -- assembly
  refine ⟨G₁ + G₂, fun c d i h ↦ acousticSegmentIBP_add (hG₁ c d i h) (hG₂ c d i h), ?_, ?_⟩
  swap
  · have h1 : ‖G₁‖ ≤ CU * (C₁ * ‖F‖) :=
      (hG₁n.trans hU'n).trans (mul_le_mul_of_nonneg_left hUnorm (by positivity))
    have h2 : ‖G‖ ≤ (CF + CK * C₁) * ‖F‖ := by
      refine (norm_timeLineOutwardRestrictJet_le hAB H).trans ((norm_sub_le _ _).trans ?_)
      rw [add_mul, mul_assoc CK]
      exact add_le_add hF'n ((hEn.trans hKn).trans (mul_le_mul_of_nonneg_left hUnorm hCK0))
    have h3 : ‖G₂‖ ≤ C₃ * ((CF + CK * C₁) * ‖F‖) := by
      refine hG₂n.trans ?_
      rw [norm_zero, zero_add]
      exact hVn.trans (mul_le_mul_of_nonneg_left h2 hC₃)
    calc ‖G₁ + G₂‖ ≤ ‖G₁‖ + ‖G₂‖ := norm_add_le _ _
      _ ≤ CU * (C₁ * ‖F‖) + C₃ * ((CF + CK * C₁) * ‖F‖) := add_le_add h1 h3
      _ = (CU * C₁ + C₃ * (CF + CK * C₁)) * ‖F‖ := by ring
  -- the equation
  set c : Q → ST → ℝ := graphTrialTimeLineCoefficient α δ γ ψ with hcdef
  let ix : Q → AcousticMultiIndex 41 := acousticTubeJetMultiIndex (k := 41) (by decide)
  have hsplit (ν : Measure ST) :
      (∀ d, ∀ᵐ z ∂ν, (G₁ + G₂) d z = G₁ d z + G₂ d z) →
      ∀ᵐ z ∂ν, ∑ q, c q z * (G₁ + G₂) (ix q) z =
        (∑ q, c q z * G₁ (ix q) z) + ∑ q, c q z * G₂ (ix q) z := by
    intro h
    filter_upwards [ae_all_iff.mpr fun q ↦ h (ix q)] with z hz
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hz q, mul_add]
  have hadd (d : AcousticMultiIndex 41) : ∀ᵐ z ∂μ[B], (G₁ + G₂) d z = G₁ d z + G₂ d z :=
    Lp.coeFn_add (G₁ d) (G₂ d)
  have htot := hsplit (μ[B]) hadd
  -- the commutator identity on the smaller ball
  have hL₁ : ∀ᵐ z ∂μ[B₁], ∑ q, c q z * G₁ (ix q) z =
      χ z * F (AcousticMultiIndex.zero 40) z + E (AcousticMultiIndex.zero 40) z := by
    have hfirst (q : Q) : ∀ᵐ z ∂μ[B₁], U' (ix q) z = χ z * U (ix q) z +
        ((timeLineOutwardContTerms q).map fun t ↦ timeLineOutwardContDeriv t.1 χ z *
          timeLineOutwardContEntry U t.2 z).sum := by
      rcases q with _ | i | ⟨i, j⟩
      · have h := timeLineOutwardContMulJet_zero_ae hB₁o hχ41 hχ41b U
        have hix : ix none = AcousticMultiIndex.zero 41 := rfl
        rw [hix]
        filter_upwards [h] with z hz
        rw [hU'def, hz]
        simp [timeLineOutwardContTerms]
      · have h := timeLineOutwardContMulJet_first_ae hB₁o (by norm_num) hχ41 hχ41b U
          (ix (some (.inl i))) i (count_tube_first i)
        have hZ : timeLineOutwardContEntry U 0 = U (AcousticMultiIndex.zero 41) :=
          timeLineOutwardContEntry_coe U (AcousticMultiIndex.zero 41)
        filter_upwards [h] with z hz
        rw [hU'def, hz]
        simp [timeLineOutwardContTerms, hZ]
      · have h := timeLineOutwardContMulJet_second_ae hB₁o (by norm_num) hχ41 hχ41b U
          (ix (some (.inr (i, j)))) i j (count_tube_second i j)
        have hZ : timeLineOutwardContEntry U 0 = U (AcousticMultiIndex.zero 41) :=
          timeLineOutwardContEntry_coe U (AcousticMultiIndex.zero 41)
        filter_upwards [h] with z hz
        rw [hU'def, hz]
        simp only [timeLineOutwardContTerms, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, hZ]
        ring
    have hKt (q : Q) (l : List ((Fin 4 → ℕ) × (Fin 4 → ℕ)))
        (hl : ∀ t ∈ l, t ∈ timeLineOutwardContTerms q) :
        ∀ᵐ z ∂μ[B₁], (l.map (Kt q)).sum (AcousticMultiIndex.zero 40) z =
          c q z * (l.map fun t ↦ timeLineOutwardContDeriv t.1 χ z *
            timeLineOutwardContEntry U t.2 z).sum := by
      induction l with
      | nil =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (μ[B₁])] with z hz
        simpa using hz
      | cons t l ih =>
        have ht := hl t List.mem_cons_self
        have h1 := timeLineOutwardContMulJet_zero_ae hB₁o (hfc q t) (hfcb q t ht)
          (timeLineOutwardContShiftJet t.2 U)
        have h2 : timeLineOutwardContShiftJet t.2 U (AcousticMultiIndex.zero 40) =
            timeLineOutwardContEntry U t.2 := by
          change timeLineOutwardContEntry U
            ((fun j ↦ ((AcousticMultiIndex.zero 40).val j : ℕ)) + t.2) = _
          congr 1
          funext j
          simp [AcousticMultiIndex.zero]
        rw [List.map_cons, List.sum_cons]
        filter_upwards [Lp.coeFn_add (Kt q t (AcousticMultiIndex.zero 40))
          ((l.map (Kt q)).sum (AcousticMultiIndex.zero 40)), h1,
          ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)] with z hz hz1 hz2
        change (Kt q t (AcousticMultiIndex.zero 40) +
          (l.map (Kt q)).sum (AcousticMultiIndex.zero 40) : Lp ℝ 2 (μ[B₁])) z = _
        rw [hz, Pi.add_apply, hz2, show Kt q t (AcousticMultiIndex.zero 40) z =
          fc q t z * timeLineOutwardContEntry U t.2 z by rw [← h2]; exact hz1,
          List.map_cons, List.sum_cons, mul_add, mul_assoc]
    have hKsum : ∀ᵐ z ∂μ[B₁], K (AcousticMultiIndex.zero 40) z =
        ∑ q, c q z * ((timeLineOutwardContTerms q).map fun t ↦
          timeLineOutwardContDeriv t.1 χ z * timeLineOutwardContEntry U t.2 z).sum := by
      have h (s : Finset Q) : ∀ᵐ z ∂μ[B₁],
          (∑ q ∈ s, ((timeLineOutwardContTerms q).map (Kt q)).sum) (AcousticMultiIndex.zero 40) z =
          ∑ q ∈ s, c q z * ((timeLineOutwardContTerms q).map fun t ↦
            timeLineOutwardContDeriv t.1 χ z * timeLineOutwardContEntry U t.2 z).sum := by
        induction s using Finset.cons_induction with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 (μ[B₁])] with z hz
          simpa using hz
        | cons q s hq ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add
            (((timeLineOutwardContTerms q).map (Kt q)).sum (AcousticMultiIndex.zero 40))
            ((∑ q ∈ s, ((timeLineOutwardContTerms q).map (Kt q)).sum)
              (AcousticMultiIndex.zero 40)), hKt q _ (fun _ h ↦ h), ih] with z hz hz1 hz2
          change (((timeLineOutwardContTerms q).map (Kt q)).sum (AcousticMultiIndex.zero 40) +
            (∑ q ∈ s, ((timeLineOutwardContTerms q).map (Kt q)).sum)
              (AcousticMultiIndex.zero 40) : Lp ℝ 2 (μ[B₁])) z = _
          rw [hz, Pi.add_apply, hz1, hz2, Finset.sum_cons]
      exact h Finset.univ
    filter_upwards [ae_all_iff.mpr fun q ↦ hfirst q, ae_all_iff.mpr fun q ↦ hG₁U (ix q),
      hUeq, hKsum, hEK (AcousticMultiIndex.zero 40)] with z h1 h2 h3 h4 h5
    rw [h5, h4, ← h3, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [h2 q, h1 q]
    ring
  -- the forward part
  have hL₂A : ∀ᵐ z ∂μ[A], ∑ q, c q z * G₂ (ix q) z =
      F' (AcousticMultiIndex.zero 40) z - E (AcousticMultiIndex.zero 40) z := by
    filter_upwards [ae_all_iff.mpr fun q ↦ hG₂V (ix q), hVeq,
      hGae (AcousticMultiIndex.zero 40)] with z h1 h2 h3
    rw [← h3, ← h2]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [h1 q]
  have hF'ae : ∀ᵐ z ∂μ[B], F' (AcousticMultiIndex.zero 40) z =
      (1 - χ z) * F (AcousticMultiIndex.zero 40) z :=
    timeLineOutwardContMulJet_zero_ae hBo hχ' hχ'b F
  have hball : ∀ᵐ z ∂μ[B₁], ∑ q, c q z * (G₁ + G₂) (ix q) z =
      F (AcousticMultiIndex.zero 40) z := by
    refine ae_timeLineOutward_glue (r₀ := r₀) (r₁ := ρ₀) h0a ?_ ?_
    · have hsub : Metric.ball (0 : Space) ρ₀ ⊆ B₁ := Metric.ball_subset_ball (hρ.trans ha1).le
      have hle : μ[Metric.ball (0 : Space) ρ₀] ≤ μ[B₁] :=
        Measure.restrict_mono_set _ (prod_mono Subset.rfl hsub)
      have hm : ∀ᵐ z ∂μ[Metric.ball (0 : Space) ρ₀], z ∈ Nin := by
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod
          Metric.isOpen_ball.measurableSet)] with z hz
        exact hτin z (mem_ball_zero_iff.mp hz.2)
      have h2 : ∀ᵐ z ∂μ[Metric.ball (0 : Space) ρ₀], ∀ q, G₂ (ix q) z = 0 :=
        ae_all_iff.mpr fun q ↦ by
          filter_upwards [hG₂0 (ix q), hzeroa (ix q)] with z hz hz'
          rw [hz, hz', Pi.zero_apply]
      filter_upwards [ae_mono (hle.trans hle₁) htot, ae_mono hle hL₁, h2, hm,
        ae_mono hle (hEin (AcousticMultiIndex.zero 40))] with z h3 h4 h5 h6 h7
      have hχ1 : χ z = 1 := hχin h6
      rw [h3, h4, h7 h6, hχ1]
      simp [h5]
    · have hsub₁ : timeLineOutwardAnnulus r₀ r₁ ⊆ B₁ := timeLineOutwardAnnulus_subset_ball _ _
      have hsubA : timeLineOutwardAnnulus r₀ r₁ ⊆ A := fun y hy ↦
        mem_timeLineOutwardAnnulus.mpr ⟨(mem_timeLineOutwardAnnulus.mp hy).1,
          (mem_timeLineOutwardAnnulus.mp hy).2.trans_le h1R⟩
      have hle₁' : μ[timeLineOutwardAnnulus r₀ r₁] ≤ μ[B₁] :=
        Measure.restrict_mono_set _ (prod_mono Subset.rfl hsub₁)
      have hleA' : μ[timeLineOutwardAnnulus r₀ r₁] ≤ μ[A] :=
        Measure.restrict_mono_set _ (prod_mono Subset.rfl hsubA)
      filter_upwards [ae_mono (hle₁'.trans hle₁) htot, ae_mono hle₁' hL₁, ae_mono hleA' hL₂A,
        ae_mono (hle₁'.trans hle₁) hF'ae] with z h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      ring
  refine ae_timeLineOutward_glue (r₀ := ρ₁) (r₁ := r₁) ha1 hball ?_
  have hsubA : timeLineOutwardAnnulus ρ₁ R ⊆ A := fun y hy ↦
    mem_timeLineOutwardAnnulus.mpr ⟨(h0a.trans hρ).trans (mem_timeLineOutwardAnnulus.mp hy).1,
      (mem_timeLineOutwardAnnulus.mp hy).2⟩
  have hleA' : μ[timeLineOutwardAnnulus ρ₁ R] ≤ μ[A] :=
    Measure.restrict_mono_set _ (prod_mono Subset.rfl hsubA)
  have hm : ∀ᵐ z ∂μ[timeLineOutwardAnnulus ρ₁ R], z ∈ Nout := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod
      (isOpen_timeLineOutwardAnnulus ρ₁ R).measurableSet)] with z hz
    have hy := mem_timeLineOutwardAnnulus.mp hz.2
    exact hτout z hy.1 hy.2
  filter_upwards [ae_mono (hleA'.trans hleA) htot, ae_mono hleA' hL₂A,
    ae_mono (hleA'.trans hleA) hF'ae, ae_all_iff.mpr fun q ↦ hG₁0 (ix q),
    hE0 (AcousticMultiIndex.zero 40), hm] with z h1 h2 h3 h4 h5 h6
  have hχ0 : χ z = 0 := hχout h6
  rw [h1, h2, h3, h5, hχ0]
  simp [h4]

end NLW
