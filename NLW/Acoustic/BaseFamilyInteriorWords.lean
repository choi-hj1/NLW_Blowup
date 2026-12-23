module

public import NLW.Acoustic.BaseFamilyInteriorStability
public import NLW.Acoustic.FinitePhysicalParameterLimit
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearCompactness
import all NLW.Acoustic.BaseFamilyInteriorStability
import NLW.Acoustic.FinitePhysicalWordEmbedding
import NLW.Acoustic.BaseFamilyOuterPrincipal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limit of the tangential words in the damping

Section 6.3 and the limit `δ → 0` in Corollary 6.4. For a damping family of cap evolutions with
common backgrounds, the words converge as `δ → 0⁺`, uniformly in the slab time and on the sphere
(`exists_damping_words_limit`). The velocity bound comes from the equation and the first word bound
from the Sobolev embedding, so the inputs are a compact range in the admissible domain, one word
bound in `L²`, and convergence of the initial arrays.
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2

private theorem norm_le_of_mass {c N : ℝ} (hc : 0 < c) {v r : Vec}
    (h : c * (∑ i, v i ^ 2) ≤ v ⬝ᵥ r) (hr : ‖r‖ ≤ N) : ‖v‖ ≤ 6 * N / c := by
  have hN : 0 ≤ N := (norm_nonneg _).trans hr
  rcases eq_or_lt_of_le (norm_nonneg v) with hv | hv
  · rw [← hv]
    positivity
  have hdot : v ⬝ᵥ r ≤ 6 * (‖v‖ * N) := by
    calc
      v ⬝ᵥ r ≤ ∑ _i : Fin 6, ‖v‖ * N := Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (norm_le_pi_norm v i)
          ((norm_le_pi_norm r i).trans hr) (abs_nonneg _) (norm_nonneg _)))
      _ = 6 * (‖v‖ * N) := by simp
  have hs : ∀ i, v i ^ 2 ≤ ∑ j, v j ^ 2 := fun i ↦
    Finset.single_le_sum (f := fun j ↦ v j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hnorm : ‖v‖ ≤ Real.sqrt (∑ j, v j ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ Real.abs_le_sqrt (hs i)
  have hsq : ‖v‖ ^ 2 ≤ ∑ j, v j ^ 2 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at h₁
  have h₂ : c * ‖v‖ ^ 2 ≤ 6 * (‖v‖ * N) :=
    (mul_le_mul_of_nonneg_left hsq hc.le).trans (h.trans hdot)
  rw [le_div_iff₀ hc]
  nlinarith only [h₂, hv]

/-- The velocity of a damping family is bounded uniformly in the damping, by
the equation, the common mass and the first tangential words. -/
theorem exists_finiteAcoustic_damping_velocity_bound
    {mode : FiniteGraphNormalization} {ε : ℝ} (hε : ε ≠ 0)
    {α ℓ γ J a b c cap : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hc : 0 < c)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    {g : ℝ → C(X, Vec)} {G : ℝ → List Letter → ℝ → C(X, Vec)} {V : ℝ → ℝ → C(X, Vec)}
    (hev : ∀ δ ∈ Icc 0 cap,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k (g δ) (G δ) (V δ))
    {Q : Set FiniteAcousticPoint} (hQ : IsCompact Q)
    (hQd : Q ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hmem : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ∀ x, (B t x, G δ [] t x) ∈ Q)
    {M : ℝ} (hW : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ∀ j, ‖G δ [j] t‖ ≤ M) :
    ∃ M' : ℝ, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ‖V δ t‖ ≤ M' := by
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  -- The right side of the velocity equation, on the common compact set.
  let R (z : ℝ × FiniteAcousticPoint × (Letter → Vec)) : Vec :=
    lowerPart mode ε α ℓ 0 γ z.2.1 +
      z.1 • (lowerPart mode ε α ℓ 1 γ z.2.1 - lowerPart mode ε α ℓ 0 γ z.2.1) -
        ∑ j, Matrix.of ((finiteAcousticPointCoefficients mode ε α ℓ 0 γ z.2.1).2.1 j) *ᵥ
          finiteAcousticClockDirections Ω z.2.2 j
  let S : Set (ℝ × FiniteAcousticPoint × (Letter → Vec)) :=
    Icc 0 cap ×ˢ (Q ×ˢ closedBall 0 M₀)
  have hS : IsCompact S := isCompact_Icc.prod (hQ.prod (isCompact_closedBall _ _))
  have hdirc : Continuous (fun W : Letter → Vec ↦ finiteAcousticClockDirections Ω W) := by
    refine continuous_pi fun j ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [finiteAcousticClockDirections_zero]
      fun_prop
    · simp only [finiteAcousticClockDirections_succ]
      fun_prop
  have hRc : ContinuousOn R S := by
    have hp : ContinuousOn (fun z : ℝ × FiniteAcousticPoint × (Letter → Vec) ↦ z.2.1) S :=
      continuous_snd.fst.continuousOn
    have hmaps : MapsTo (fun z : ℝ × FiniteAcousticPoint × (Letter → Vec) ↦ z.2.1) S
        (finiteAcousticPointDomain mode ε α ℓ γ) := fun z hz ↦ hQd hz.2.1
    have hl (η : ℝ) := (lowerPart_continuousOn mode hε α ℓ η γ).comp hp hmaps
    have hf := ((contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ 0 γ).continuousOn.comp
      hp hmaps).snd.fst
    refine ((hl 0).add (continuous_fst.continuousOn.smul ((hl 1).sub (hl 0)))).sub ?_
    refine continuousOn_finsetSum _ fun j _ ↦ continuousOn_pi.mpr fun i ↦ ?_
    change ContinuousOn (fun z : ℝ × FiniteAcousticPoint × (Letter → Vec) ↦
      ∑ l, (finiteAcousticPointCoefficients mode ε α ℓ 0 γ z.2.1).2.1 j i l *
        finiteAcousticClockDirections Ω z.2.2 j l) S
    exact continuousOn_finsetSum _ fun l _ ↦
      (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hf j) i) l).mul
        ((continuous_apply l).comp ((continuous_apply j).comp
          (hdirc.comp continuous_snd.snd))).continuousOn
  obtain ⟨N, hN⟩ := hS.bddAbove_image hRc.norm
  refine ⟨6 * N / c, fun δ hδ t ht ↦ ?_⟩
  have hne : Nonempty X := ⟨((0, 0), ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩)⟩
  refine (ContinuousMap.norm_le_of_nonempty _).mpr fun x ↦ ?_
  let p : FiniteAcousticPoint := (B t x, G δ [] t x)
  have hpQ : p ∈ Q := hmem δ hδ t ht x
  have hd : (fun j ↦ G δ [j] t x) ∈ closedBall (0 : Letter → Vec) M₀ := by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg hM₀).mpr fun j ↦
      ((G δ [j] t).norm_coe_le_norm x).trans ((hW δ hδ t ht j).trans (le_max_left _ _))
  refine norm_le_of_mass hc (r := R (δ, p, fun j ↦ G δ [j] t x)) ?_
    (hN (mem_image_of_mem _ ⟨hδ, hpQ, hd⟩))
  obtain ⟨-, -, heq⟩ := ((hev δ hδ).2.2.2.2 t ht).2 x
  have hmass := (hev δ hδ).pointMass ht x (V δ t x)
  have hdom : ∀ y, ((B t).prodMk (G δ [] t)) y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    fun y ↦ hQd (hmem δ hδ t ht y)
  have hr := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
    ((B t).prodMk (G δ [] t)) hdom x
  obtain ⟨-, hfl, -, -⟩ := finiteAcousticPointCoefficients_damping mode δ (hQd hpQ)
  let C := finiteAcousticPointCoefficients mode ε α ℓ δ γ p
  have h₁ := congrArg Prod.fst hr
  have h₂ := congrArg (fun q : (Fin 6 → Fin 6 → ℝ) × (Fin 4 → Fin 6 → Fin 6 → ℝ) ×
    (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ) ↦ q.2.1) hr
  have h₃ := congrArg (fun q : (Fin 6 → Fin 6 → ℝ) × (Fin 4 → Fin 6 → Fin 6 → ℝ) ×
    (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ) ↦ q.2.2.1) hr
  have h₄ := congrArg (fun q : (Fin 6 → Fin 6 → ℝ) × (Fin 4 → Fin 6 → Fin 6 → ℝ) ×
    (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ) ↦ q.2.2.2) hr
  dsimp only at h₁ h₂ h₃ h₄
  have h₂' (j : Fin 4) := congrFun h₂ j
  simp only [h₁, h₂', h₃, h₄] at heq
  change Matrix.of C.1 *ᵥ V δ t x + (∑ j, Matrix.of (C.2.1 j) *ᵥ
    finiteAcousticClockDirections Ω (fun i ↦ G δ [i] t x) j) = lowerPart mode ε α ℓ δ γ p at heq
  have hRx : R (δ, p, fun j ↦ G δ [j] t x) = Matrix.of C.1 *ᵥ V δ t x := by
    have hlow : lowerPart mode ε α ℓ 0 γ p + δ •
        (lowerPart mode ε α ℓ 1 γ p - lowerPart mode ε α ℓ 0 γ p) = lowerPart mode ε α ℓ δ γ p := by
      rw [← lowerPart_damping mode δ (hQd hpQ), add_sub_cancel]
    change lowerPart mode ε α ℓ 0 γ p + δ •
      (lowerPart mode ε α ℓ 1 γ p - lowerPart mode ε α ℓ 0 γ p) -
        ∑ j, Matrix.of ((finiteAcousticPointCoefficients mode ε α ℓ 0 γ p).2.1 j) *ᵥ
          finiteAcousticClockDirections Ω (fun i ↦ G δ [i] t x) j = _
    rw [hlow, ← heq, ← show C.2.1 = (finiteAcousticPointCoefficients mode ε α ℓ 0 γ p).2.1
      from hfl, add_sub_cancel_right]
  rw [hRx]
  exact hmass

private theorem finiteAcousticWordBound_sub {J R R' : ℝ} {m : ℕ} {u v : H}
    (hu : FiniteAcousticWordBound J m u R) (hv : FiniteAcousticWordBound J m v R') :
    FiniteAcousticWordBound J m (u - v)
      (√((graphWordsThrough Letter m).card : ℝ) * (R + R')) := by
  obtain ⟨d, hd, hR⟩ := hu
  obtain ⟨e, he, hR'⟩ := hv
  have hword (w : List Letter) (hw : w.length ≤ m) :
      HasShiftedAcousticTangentialWord J w (u - v) (d w - e w) := by
    induction w with
    | nil =>
      have h₁ : u = d [] := hd [] hw
      have h₂ : v = e [] := he [] hw
      change u - v = d [] - e []
      rw [← h₁, ← h₂]
    | cons j w ih =>
      have hw' : w.length ≤ m := (Nat.le_succ _).trans hw
      obtain ⟨x, hx, hxd⟩ := hd (j :: w) hw
      obtain ⟨y, hy, hyd⟩ := he (j :: w) hw
      rw [hx.unique (hd w hw')] at hxd
      rw [hy.unique (he w hw')] at hyd
      refine ⟨d w - e w, ih hw', ?_⟩
      refine (hxd.fun_sub hyd).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      exact PiLp.ext fun i ↦ map_sub (torusSpherePullback _ _) (d w i) (e w i)
  have hRR : 0 ≤ R + R' := add_nonneg ((Real.sqrt_nonneg _).trans hR)
    ((Real.sqrt_nonneg _).trans hR')
  refine ⟨fun w ↦ d w - e w, hword, ?_⟩
  have hsum : ∑ w ∈ graphWordsThrough Letter m, ‖d w - e w‖ ^ 2 ≤
      ((graphWordsThrough Letter m).card : ℝ) * (R + R') ^ 2 := by
    calc
      _ ≤ ∑ _w ∈ graphWordsThrough Letter m, (R + R') ^ 2 :=
        Finset.sum_le_sum fun w hw ↦ pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add
            (norm_word_le_of_finiteAcousticWordBound_data hR (mem_graphWordsThrough.mp hw))
            (norm_word_le_of_finiteAcousticWordBound_data hR' (mem_graphWordsThrough.mp hw)))) 2
      _ = _ := by simp
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hRR]

/-- The limit `δ → 0` in Corollary 6.4: for finitely many damping families of cap evolutions with
backgrounds independent of the damping, all tangential words of order at most `min k (m - 1) - 4`
converge as `δ → 0⁺`, uniformly in the slab time and on the section. The inputs are a common compact
range, one word bound in `L²`, and convergence of the initial arrays. -/
theorem exists_damping_words_limit {ι : Type*} [Finite ι]
    {mode : FiniteGraphNormalization} {ε : ℝ} (hε : ε ≠ 0)
    {α ℓ γ J a b c cap R : ℝ} {Ω : ℝ × ℝ} {k m : ℕ} (hk : 5 ≤ k) (hm : 5 ≤ m) (hJ : 4 ≤ J)
    (hab : a ≤ b) (hc : 0 < c) (hcap : 0 < cap)
    {B : ι → ℝ → C(X, FiniteAcousticBackground)}
    (F : ι → ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
    (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hB : ∀ i (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B i t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F i (t, (θ, z)))
    {g : ι → ℝ → C(X, Vec)} {G : ι → ℝ → List Letter → ℝ → C(X, Vec)}
    {V : ι → ℝ → ℝ → C(X, Vec)}
    (hev : ∀ i, ∀ δ ∈ Icc 0 cap, FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω (B i)
      a b c k (g i δ) (G i δ) (V i δ))
    {Q : ι → Set FiniteAcousticPoint} (hQ : ∀ i, IsCompact (Q i))
    (hQd : ∀ i, Q i ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hmem : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ∀ x, (B i t x, G i δ [] t x) ∈ Q i)
    (hword : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b,
      FiniteAcousticWordBound J m (lift (G i δ [] t)) R)
    (hinit : ∀ i, Tendsto (fun δ ↦ ‖lift (g i δ - g i 0)‖) (𝓝[>] 0) (𝓝 0)) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ i, ∀ t ∈ Icc a b,
      ∀ w : List Letter, w.length + 4 ≤ k → w.length + 4 ≤ m - 1 →
        ‖G i δ w t - G i 0 w t‖ ≤ τ := by
  intro τ hτ
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap.le⟩
  have hone (i : ι) : ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ t ∈ Icc a b,
      ∀ w : List Letter, w.length + 4 ≤ k → w.length + 4 ≤ m - 1 →
        ‖G i δ w t - G i 0 w t‖ ≤ τ := by
    let M := (536 * √(4 * Real.pi * J ^ 2)) * R
    have hW : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ∀ j, ‖G i δ [j] t‖ ≤ M :=
      fun δ hδ t ht j ↦ (hev i δ hδ).norm_word_le_of_finiteAcousticWordBound ht [j]
        (by simpa using hk) (by simpa using hm) (hword i δ hδ t ht) hJ
    obtain ⟨M', hV⟩ := exists_finiteAcoustic_damping_velocity_bound hε hc (hev i) (hQ i) (hQd i)
      (hmem i) hW
    obtain ⟨K, C₀, C, hK, hC₀, -, hstab⟩ := exists_finiteAcoustic_damping_l2_stability hε
      (le_trans (by norm_num) hk) hab hc hcap.le (F i) (hF i) (hB i) (hev i) (hQ i) (hQd i)
      (hmem i) (M := max M M') (fun δ hδ t ht ↦ (hV δ hδ t ht).trans (le_max_right _ _))
      (fun δ hδ t ht j ↦ (hW δ hδ t ht j).trans (le_max_left _ _))
    have hinit' : Tendsto (fun δ ↦ ‖lift (G i δ [] a - G i 0 [] a)‖) (𝓝[>] 0) (𝓝 0) := by
      refine (hinit i).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT hcap] with δ hδ
      rw [(hev i δ ⟨hδ.1.le, hδ.2⟩).1, (hev i 0 h0).1]
    obtain ⟨δ₀, hδ₀, hlim⟩ := finiteAcoustic_parameter_limit_of_l2_stability
      (G := G i) (G₀ := G i 0) (k := k) (m := m) (η := fun δ ↦ δ) hJ hK hC₀ hcap
      (fun δ hδ ↦ (hev i δ ⟨hδ.1.le, hδ.2⟩).2.2.2.1) (hev i 0 h0).2.2.2.1
      (fun δ hδ t ht ↦ hstab δ ⟨hδ.1.le, hδ.2⟩ t ht) hinit'
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (fun δ hδ t ht ↦ by
        rw [map_sub]
        exact finiteAcousticWordBound_sub (hword i δ ⟨hδ.1.le, hδ.2⟩ t ht) (hword i 0 h0 t ht))
      τ hτ
    exact ⟨δ₀, hδ₀, fun δ hδ t ht w hwk hwm ↦ (hlim δ hδ t ht).2 w hwk hwm⟩
  choose d hd hlim using hone
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun δ _ i ↦ (hι.false i).elim⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min d
  exact ⟨d i₀, hd i₀, fun δ hδ i ↦ hlim i δ ⟨hδ.1, hδ.2.trans (hi₀ i)⟩⟩

end NLW
