module

public import NLW.Acoustic.FiniteNonlinearUniqueness
public import NLW.Acoustic.FiniteNonlinearGluing
import all NLW.Acoustic.FiniteNonlinearUniqueness

/-! # Time-reversed agreement for finite physical evolutions (Section 6.2)

Left traces. A linear symmetric hyperbolic system `A ∂ₜw + ∑ⱼ Sⱼ ∂ⱼw = L w + f`
is reversed by `r = s - t`: the positive time matrix is kept, while the
spatial matrices, the zeroth order term and the source are negated and read at
`s - r`. We prove uniqueness for this reversed equation by the energy method,
show that the reflected original evolution lies in its uniqueness class with
trace `w s` at `r = 0`, and identify any reversed evolution with the same trace
with the reflected one on the overlap. Left continuity of the words at `s`
follows from right continuity of the reversed words at `0`. The finite
physical evolution is placed in this framework with coefficients frozen along
itself. -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Topology

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

private theorem pullback_sub (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) (x y : H) :
    shiftedAcousticPullback θ Q (x - y) =
      shiftedAcousticPullback θ Q x - shiftedAcousticPullback θ Q y := by
  unfold shiftedAcousticPullback
  apply PiLp.ext
  intro i
  simp [map_sub]

private theorem pullback_neg (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) (x : H) :
    shiftedAcousticPullback θ Q (-x) = -shiftedAcousticPullback θ Q x := by
  unfold shiftedAcousticPullback
  apply PiLp.ext
  intro i
  simp [map_neg]

private theorem clm_neg_apply (S : H →L[ℝ] H) (x : H) : (-S) x = -(S x) := rfl

theorem HasShiftedCoefficientDeriv.neg {J : ℝ} {j : Letter} {S S' : H →L[ℝ] H}
    (h : HasShiftedCoefficientDeriv J j S S') : HasShiftedCoefficientDeriv J j (-S) (-S') := by
  obtain ⟨a, ha0, ha, hx⟩ := h
  refine ⟨fun r => -a r, by simp only [ha0], ha.neg, fun x => (hx x).mono fun r hr => ?_⟩
  simp only [clm_neg_apply, pullback_neg] at hr ⊢
  rw [hr]

theorem HasShiftedAcousticTangentialDeriv.sub' {J : ℝ} {j : Letter} {x y u v : H}
    (h₁ : HasShiftedAcousticTangentialDeriv J j x u)
    (h₂ : HasShiftedAcousticTangentialDeriv J j y v) :
    HasShiftedAcousticTangentialDeriv J j (x - y) (u - v) := by
  unfold HasShiftedAcousticTangentialDeriv at *
  refine (h₁.sub h₂).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Pi.sub_apply, pullback_sub]

theorem isSymmetric_neg_clm {S : H →L[ℝ] H} (h : (S : H →ₗ[ℝ] H).IsSymmetric) :
    ((-S : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := fun x y => by
  simpa only [ContinuousLinearMap.coe_coe, clm_neg_apply, inner_neg_left,
    inner_neg_right, neg_inj] using h x y

/-- Coefficient hypotheses of a linear symmetric hyperbolic system
`A ∂ₜw + ∑ⱼ Sⱼ ∂ⱼw = L w + f` on the section space over `[a, b]`: a positive
symmetric time matrix with bounded time derivative, symmetric spatial matrices
with bounded tangential derivatives, and a bounded zeroth order term. -/
structure ShiftedHyperbolicCoefficients (J a b c K B L₀ : ℝ)
    (A A' : ℝ → H →L[ℝ] H) (S S' : Letter → ℝ → H →L[ℝ] H) (L : ℝ → H →L[ℝ] H) : Prop where
  continuousOn : ContinuousOn A (Icc a b)
  hasDerivAt : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t
  coercive : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z)
  symm : ∀ t ∈ Icc a b, (A t : H →ₗ[ℝ] H).IsSymmetric
  flux_symm : ∀ t ∈ Icc a b, ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric
  flux_deriv : ∀ t ∈ Icc a b, ∀ j, HasShiftedCoefficientDeriv J j (S j t) (S' j t)
  deriv_bound : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K
  flux_deriv_bound : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B
  lower_bound : ∀ t ∈ Icc a b, ‖L t‖ ≤ L₀

/-- The uniqueness class: `w` has time derivative `v` within `[a, b]`, the
tangential derivatives `d`, and solves `A v + ∑ⱼ Sⱼ dⱼ = L w + f` there. -/
structure IsShiftedHyperbolicSolution (J a b : ℝ) (A : ℝ → H →L[ℝ] H)
    (S : Letter → ℝ → H →L[ℝ] H) (L : ℝ → H →L[ℝ] H) (f : ℝ → H)
    (w v : ℝ → H) (d : Letter → ℝ → H) : Prop where
  hasDerivWithinAt : ∀ t ∈ Icc a b, HasDerivWithinAt w (v t) (Icc a b) t
  tangential : ∀ t ∈ Icc a b, ∀ j, HasShiftedAcousticTangentialDeriv J j (w t) (d j t)
  equation : ∀ t ∈ Icc a b, A t (v t) + ∑ j, S j t (d j t) = L t (w t) + f t

theorem ShiftedHyperbolicCoefficients.mono_right {J a b b' c K B L₀ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L) (hb : b' ≤ b) :
    ShiftedHyperbolicCoefficients J a b' c K B L₀ A A' S S' L := by
  have h₁ : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right hb
  have h₂ : Ioo a b' ⊆ Ioo a b := Ioo_subset_Ioo_right hb
  exact ⟨hC.continuousOn.mono h₁, fun t ht => hC.hasDerivAt t (h₂ ht),
    fun t ht => hC.coercive t (h₁ ht), fun t ht => hC.symm t (h₁ ht),
    fun t ht => hC.flux_symm t (h₁ ht), fun t ht => hC.flux_deriv t (h₁ ht),
    fun t ht => hC.deriv_bound t (h₂ ht), fun t ht => hC.flux_deriv_bound t (h₂ ht),
    fun t ht => hC.lower_bound t (h₁ ht)⟩

theorem IsShiftedHyperbolicSolution.mono_right {J a b b' : ℝ} {A : ℝ → H →L[ℝ] H}
    {S : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H} {f : ℝ → H}
    {w v : ℝ → H} {d : Letter → ℝ → H}
    (h : IsShiftedHyperbolicSolution J a b A S L f w v d) (hb : b' ≤ b) :
    IsShiftedHyperbolicSolution J a b' A S L f w v d := by
  have h₁ : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right hb
  exact ⟨fun t ht => (h.hasDerivWithinAt t (h₁ ht)).mono h₁,
    fun t ht => h.tangential t (h₁ ht), fun t ht => h.equation t (h₁ ht)⟩

/-- Forward uniqueness for the linear symmetric hyperbolic system: two
solutions in the class with the same trace at `a` agree on `[a, b]`. -/
theorem IsShiftedHyperbolicSolution.eqOn_of_eq_left {J a b c K B L₀ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    {f : ℝ → H} {w₁ v₁ w₂ v₂ : ℝ → H} {d₁ d₂ : Letter → ℝ → H}
    (hab : a ≤ b) (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L)
    (h₁ : IsShiftedHyperbolicSolution J a b A S L f w₁ v₁ d₁)
    (h₂ : IsShiftedHyperbolicSolution J a b A S L f w₂ v₂ d₂) (h0 : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) := by
  have hio : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
  have hw : ContinuousOn (fun t => w₁ t - w₂ t) (Icc a b) := fun t ht =>
    (h₁.hasDerivWithinAt t ht).continuousWithinAt.sub (h₂.hasDerivWithinAt t ht).continuousWithinAt
  have hwd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => w₁ t - w₂ t) (v₁ t - v₂ t) t :=
    ((h₁.hasDerivWithinAt t (hio ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
      ((h₂.hasDerivWithinAt t (hio ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have heq (t : ℝ) (ht : t ∈ Ioo a b) :
      A t (v₁ t - v₂ t) + ∑ j, S j t (d₁ j t - d₂ j t) = L t (w₁ t - w₂ t) := by
    simp only [map_sub, Finset.sum_sub_distrib]
    rw [← add_sub_add_comm, h₁.equation t (hio ht), h₂.equation t (hio ht)]
    abel
  have hr (t : ℝ) (_ : t ∈ Ioo a b) : ‖L t (w₁ t - w₂ t)‖ ≤ L₀ * ‖w₁ t - w₂ t‖ :=
    ((L t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC.lower_bound t (hio ‹_›)) (norm_nonneg _))
  have hz := shifted_acoustic_difference_eq_zero_on_Icc
    (w := fun t => w₁ t - w₂ t) (v := fun t => v₁ t - v₂ t)
    (d := fun j t => d₁ j t - d₂ j t) (r := fun t => L t (w₁ t - w₂ t)) (L := L₀)
    hab hc hK hB hw hC.continuousOn hwd hC.hasDerivAt hC.coercive
    (fun t ht => hC.symm t (hio ht)) (fun t ht => hC.flux_symm t (hio ht))
    (fun t ht => hC.flux_deriv t (hio ht))
    (fun t ht j => (h₁.tangential t (hio ht) j).sub' (h₂.tangential t (hio ht) j))
    heq hC.deriv_bound hC.flux_deriv_bound hr (by simp only [h0, sub_self])
  intro t ht
  exact sub_eq_zero.mp (hz ht)

/-- Time reversal `r = s - t` of the coefficient hypotheses: the time matrix
is kept, the spatial matrices and the zeroth order term are negated. -/
theorem ShiftedHyperbolicCoefficients.reverse {J a s c K B L₀ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    (hC : ShiftedHyperbolicCoefficients J a s c K B L₀ A A' S S' L) :
    ShiftedHyperbolicCoefficients J 0 (s - a) c K B L₀ (fun r => A (s - r))
      (fun r => -A' (s - r)) (fun j r => -S j (s - r)) (fun j r => -S' j (s - r))
      (fun r => -L (s - r)) := by
  have hm : ∀ r ∈ Icc 0 (s - a), s - r ∈ Icc a s := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have ho : ∀ r ∈ Ioo 0 (s - a), s - r ∈ Ioo a s := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨hC.continuousOn.comp (continuous_sub_left s).continuousOn (fun r hr => hm r hr),
    fun r hr => (hC.hasDerivAt _ (ho r hr)).comp_const_sub s r,
    fun r hr => hC.coercive _ (hm r hr), fun r hr => hC.symm _ (hm r hr),
    fun r hr j => isSymmetric_neg_clm (hC.flux_symm _ (hm r hr) j),
    fun r hr j => (hC.flux_deriv _ (hm r hr) j).neg,
    fun r hr => (norm_neg _).trans_le (hC.deriv_bound _ (ho r hr)),
    fun r hr j => (norm_neg _).trans_le (hC.flux_deriv_bound _ (ho r hr) j),
    fun r hr => (norm_neg _).trans_le (hC.lower_bound _ (hm r hr))⟩

/-- The original solution on `[a, s]`, reflected by `r = s - t`, lies in the
uniqueness class of the reversed equation on `[0, s - a]`; its velocity is
negated and its trace at `r = 0` is `w s`. -/
theorem IsShiftedHyperbolicSolution.reflect {J a s : ℝ} {A : ℝ → H →L[ℝ] H}
    {S : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H} {f : ℝ → H}
    {w v : ℝ → H} {d : Letter → ℝ → H}
    (h : IsShiftedHyperbolicSolution J a s A S L f w v d) :
    IsShiftedHyperbolicSolution J 0 (s - a) (fun r => A (s - r)) (fun j r => -S j (s - r))
      (fun r => -L (s - r)) (fun r => -f (s - r)) (fun r => w (s - r)) (fun r => -v (s - r))
      (fun j r => d j (s - r)) := by
  have hm : ∀ r ∈ Icc 0 (s - a), s - r ∈ Icc a s := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨fun r hr => ?_, fun r hr j => h.tangential _ (hm r hr) j, fun r hr => ?_⟩
  · have hd := (h.hasDerivWithinAt (s - r) (hm r hr)).scomp r
      ((hasDerivWithinAt_id r (Icc 0 (s - a))).const_sub s) (fun r hr => hm r hr)
    rw [neg_one_smul] at hd
    exact hd
  · show A (s - r) (-v (s - r)) + ∑ j, (-S j (s - r)) (d j (s - r)) =
      (-L (s - r)) (w (s - r)) + -f (s - r)
    simp only [map_neg, clm_neg_apply, Finset.sum_neg_distrib]
    rw [← neg_add, ← neg_add, h.equation _ (hm r hr)]

/-- **The system (6.6), left traces: identification of the reversed evolution.** A reversed
evolution `W` on `[0, T]` solving the time-reversed equation (time matrix `A (s - r)`, spatial
matrices `-Sⱼ (s - r)`, zeroth order term `-L (s - r)`, source `-f (s - r)`) with trace `W 0 = w s`
equals the reflected original evolution on the overlap `[0, min T (s - a)]`. -/
theorem IsShiftedHyperbolicSolution.reversed_eqOn {J a s T c K B L₀ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    {f : ℝ → H} {w v W V : ℝ → H} {d D : Letter → ℝ → H}
    (has : a ≤ s) (hT : 0 ≤ T) (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hC : ShiftedHyperbolicCoefficients J a s c K B L₀ A A' S S' L)
    (h : IsShiftedHyperbolicSolution J a s A S L f w v d)
    (hR : IsShiftedHyperbolicSolution J 0 T (fun r => A (s - r)) (fun j r => -S j (s - r))
      (fun r => -L (s - r)) (fun r => -f (s - r)) W V D)
    (h0 : W 0 = w s) :
    ∀ r ∈ Icc 0 (min T (s - a)), W r = w (s - r) := by
  have hδ : 0 ≤ min T (s - a) := le_min hT (sub_nonneg.mpr has)
  exact IsShiftedHyperbolicSolution.eqOn_of_eq_left hδ hc hK hB
    (hC.reverse.mono_right (min_le_right _ _)) (hR.mono_right (min_le_left _ _))
    (h.reflect.mono_right (min_le_right _ _)) (by rw [h0, sub_zero])

/-- **The system (6.6), left traces: left continuity of words.** Left continuity at `s` of the words
of the original evolution follows from right continuity at `0` of the words of a reversed evolution
with the common trace. -/
theorem IsShiftedHyperbolicSolution.continuousWithinAt_left_words {J a s T c K B L₀ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    {f : ℝ → H} {w v W V : ℝ → H} {d D : Letter → ℝ → H}
    (has : a < s) (hT : 0 < T) (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hC : ShiftedHyperbolicCoefficients J a s c K B L₀ A A' S S' L)
    (h : IsShiftedHyperbolicSolution J a s A S L f w v d)
    (hR : IsShiftedHyperbolicSolution J 0 T (fun r => A (s - r)) (fun j r => -S j (s - r))
      (fun r => -L (s - r)) (fun r => -f (s - r)) W V D)
    (h0 : W 0 = w s) {m : ℕ} {y y' : ℝ → List Letter → H}
    (hy : ∀ t ∈ Icc a s, ∀ u : List Letter, u.length ≤ m →
      HasShiftedAcousticTangentialWord J u (w t) (y t u))
    (hy' : ∀ r ∈ Icc 0 T, ∀ u : List Letter, u.length ≤ m →
      HasShiftedAcousticTangentialWord J u (W r) (y' r u))
    (hcont : ∀ u : List Letter, u.length ≤ m →
      ContinuousWithinAt (fun r => y' r u) (Icc 0 T) 0) :
    ∀ u : List Letter, u.length ≤ m → ContinuousWithinAt (fun t => y t u) (Icc a s) s := by
  have hδ : 0 < min T (s - a) := lt_min hT (sub_pos.mpr has)
  have hagree := h.reversed_eqOn has.le hT.le hc hK hB hC hR h0
  intro u hu
  have hword : EqOn (fun t => y t u) (fun t => y' (s - t) u) (Icc (s - min T (s - a)) s) := by
    intro t ht
    have hr : s - t ∈ Icc 0 (min T (s - a)) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hrT : s - t ∈ Icc 0 T := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    have hta : t ∈ Icc a s := ⟨by linarith [ht.1, min_le_right T (s - a)], ht.2⟩
    have h₁ := hy t hta u hu
    have h₂ := hy' (s - t) hrT u hu
    rw [hagree (s - t) hr, sub_sub_cancel] at h₂
    exact HasShiftedAcousticTangentialWord.unique h₁ h₂
  have hmap : MapsTo (fun t => s - t) (Icc (s - min T (s - a)) s) (Icc 0 T) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1, min_le_left T (s - a)]⟩
  have hc0 : ContinuousWithinAt (fun r => y' r u) (Icc 0 T) (s - s) := by
    rw [sub_self]
    exact hcont u hu
  have hcomp : ContinuousWithinAt (fun t => y' (s - t) u) (Icc (s - min T (s - a)) s) s :=
    hc0.comp (continuous_sub_left s).continuousWithinAt hmap
  have hs : s ∈ Icc (s - min T (s - a)) s := ⟨by linarith, le_rfl⟩
  have hlocal := hcomp.congr hword (hword hs)
  have hnear : Icc (s - min T (s - a)) s ∈ 𝓝[Icc a s] s := by
    have hlt : s - min T (s - a) < s := by linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)]
      with t ht hgt
    exact ⟨(show s - min T (s - a) < t from hgt).le, ht.2⟩
  exact hlocal.mono_of_mem_nhdsWithin hnear

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ

local notation "lift" => shiftedAcousticArrayToL2
local notation "mult" => continuousMatrixMultiplier (ν := outerTransverseMeasure)

/-- Frozen coefficients of the finite physical equation along a section path
`u`: the coefficient tuple of the point section `(B t, u t)`. -/
noncomputable def finiteAcousticFrozenCoefficients (mode : FiniteGraphNormalization) {ε : ℝ}
    (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    (u : ℝ → C(X, Vec)) (t : ℝ) : FiniteAcousticSectionCoefficients :=
  finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))

/-- The finite physical evolution solves the linear symmetric hyperbolic
system whose coefficients are frozen along the evolution itself. -/
theorem FiniteAcousticLocalEvolution.isShiftedHyperbolicSolution
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)} {g : C(X, Vec)}
    {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V) :
    let C := finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G [])
    IsShiftedHyperbolicSolution J a b (fun t => mult (C t).1)
      (fun j t => mult (finiteAcousticGeneratorFlux Ω (C t).2.1 j))
      (fun t => mult (C t).2.2.1) (fun t => lift (C t).2.2.2)
      (fun t => lift (G [] t)) (fun t => lift (V t)) (fun j t => lift (G [j] t)) := by
  intro C
  unfold FiniteAcousticLocalEvolution at h
  refine ⟨fun t ht => shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivWithinAt t
    (h.2.2.2.2 t ht).1, fun t ht j => ?_, fun t ht => ?_⟩
  · apply strong_flow_derivative
    have hd := h.2.2.2.1 t ht [] hk j 0
    rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] at hd
    exact hd
  · have hu (x : X) := ((h.2.2.2.2 t ht).2 x).2.2
    have he : acousticContinuousMatrixAction (C t).1 (V t) +
        ∑ j, acousticContinuousMatrixAction (finiteAcousticGeneratorFlux Ω (C t).2.1 j) (G [j] t) =
        acousticContinuousMatrixAction (C t).2.2.1 (G [] t) + (C t).2.2.2 := by
      ext x i
      have hx := hu x
      rw [sum_physicalFlux_eq_generator Ω _ (fun i => G [i] t x) x] at hx
      exact congrFun hx i
    have hel := congrArg (fun f : C(X, Vec) => lift f) he
    simp only [map_add, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
      finiteAcousticSectionMultiplier] at hel
    exact hel

/-- The frozen coefficients of a finite physical evolution on `[a, b]`
satisfy the hypotheses of the linear energy method: the time matrix is
`c`-coercive and symmetric with bounded time derivative, the generator fluxes
are symmetric with bounded tangential derivatives, and the zeroth order term
is bounded. -/
theorem FiniteAcousticLocalEvolution.exists_shiftedHyperbolicCoefficients
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V) :
    let C := finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G [])
    ∃ (A' : ℝ → H →L[ℝ] H) (S' : Letter → ℝ → H →L[ℝ] H) (K K' L₀ : ℝ), 0 ≤ K ∧ 0 ≤ K' ∧
      ShiftedHyperbolicCoefficients J a b c K K' L₀ (fun t => mult (C t).1) A'
        (fun j t => mult (finiteAcousticGeneratorFlux Ω (C t).2.1 j)) S'
        (fun t => mult (C t).2.2.1) := by
  intro C
  let I := Icc a b
  have hd := h
  unfold FiniteAcousticLocalEvolution at hd
  have hBreg : ContDiff ℝ 1 B := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_flow_words J B F hF hB
  let P (t : ℝ) := (B t).prodMk (G [] t)
  have hu : ContinuousOn (G []) I := hd.2.2.1 [] (Nat.zero_le _)
  have hPc : ContinuousOn P I := section_pair_continuousOn hBreg.continuous.continuousOn hu
  have hpu : ∀ t ∈ I, ∀ x, P t x ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    fun t ht x => ((hd.2.2.2.2 t ht).2 x).1
  obtain ⟨F₀, hF₀, hFu₀, -⟩ := extend_actual_coefficients mode hε α ℓ δ γ hPc hPc hpu hpu
  let Fe := expandAcousticPointCoefficients Ω ∘ F₀
  have hFe : ContDiff ℝ 1 Fe := (contDiff_expandAcousticPointCoefficients Ω).comp hF₀
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      Fe (P t x) = ((C t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C t).2.1 j x,
        (C t).2.2.1 x, (C t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P t x)) = _
    rw [hFu₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C t) x
  have hux (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (G [] t).comp (finiteAcousticTangentialFlow J j s)) (G [j] t) 0 := by
    have hx := hd.2.2.2.1 t ht [] hk j 0
    rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] at hx
    exact hx
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt P ((deriv B t).prodMk (V t)) t :=
    section_pair_derivative (hBreg.differentiable one_ne_zero t).hasDerivAt
      ((hd.2.2.2.2 t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (P t).comp (finiteAcousticTangentialFlow J j s))
        ((Bx j t).prodMk (G [j] t)) 0 :=
    section_pair_derivative (hBx t j) (hux t ht j)
  obtain ⟨A, A', S, S', M, N₀, hA, hS, hAc, hAd, hSd, hM, hN₀, hAb, hSb₀⟩ :=
    coefficient_operators hFe hPc hpt hpx
      (section_pair_continuousOn (hBreg.continuous_deriv le_rfl).continuousOn hd.2.1)
      (fun j => section_pair_continuousOn (hBxc j).continuousOn (hd.2.2.1 [j] hk))
      (fun t ht x => congrArg Prod.fst (hFu t ht x))
      (fun t ht j x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu t ht x))
  have hfL : Continuous (fun q : FiniteAcousticPoint => (Fe q).2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hFe.continuous))
  let Lc (t : ℝ) := mult ((⟨fun q => (Fe q).2.2.1, hfL⟩ :
    C(FiniteAcousticPoint, Fin 6 → Fin 6 → ℝ)).comp (P t))
  have hLc : ContinuousOn Lc I := (continuousMatrixMultiplier (ν := outerTransverseMeasure)).continuous
    |>.comp_continuousOn ((ContinuousMap.continuous_postcomp _).comp_continuousOn hPc)
  have hLe (t : ℝ) (ht : t ∈ I) : Lc t = mult (C t).2.2.1 := by
    apply congrArg (continuousMatrixMultiplier (ν := outerTransverseMeasure))
    ext x : 1
    exact congrArg (fun z : GeneratorCoefficients => z.2.2.1) (hFu t ht x)
  obtain ⟨L₀, -, hL₀⟩ := continuousOn_norm_bounded hLc
  refine ⟨A', S', M, N₀, L₀, hM, hN₀, ?_⟩
  refine ⟨hAc.congr fun t ht => (hA t ht).symm, fun t ht => ?_, fun t ht z => ?_,
    fun t ht => ?_, fun t ht j => ?_, fun t ht j => ?_,
    fun t ht => hAb t (Ioo_subset_Icc_self ht), fun t ht => hSb₀ t (Ioo_subset_Icc_self ht),
    fun t ht => (hLe t ht) ▸ hL₀ t ht⟩
  · exact (hAd t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => (hA s hs).symm)
  · apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P t) (hpu t ht)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P t) (hpu t ht) x)]
    exact ((hd.2.2.2.2 t ht).2 x).2.1 y
  · exact (actual_section_symmetry mode hε α ℓ δ γ Ω (P t) (hpu t ht)).1
  · exact (actual_section_symmetry mode hε α ℓ δ γ Ω (P t) (hpu t ht)).2 j
  · convert hSd t ht j using 1
    exact (hS t ht j).symm

/-- **The system (6.6), left traces, physical form.** The finite physical evolution on `[a, b]`,
restricted to `[a, s]` and reflected by `r = s - t`, lies in the uniqueness class of the reversed
frozen equation, and every reversed evolution in that class with trace `lift (G [] s)` at `r = 0`
equals the reflected evolution on the overlap `[0, min T (s - a)]`. -/
theorem FiniteAcousticLocalEvolution.reversed_eqOn
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c s T : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (has : a ≤ s) (hsb : s ≤ b) (hT : 0 ≤ T)
    {W Vr : ℝ → H} {D : Letter → ℝ → H}
    (hR : IsShiftedHyperbolicSolution J 0 T
      (fun r => mult (finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G []) (s - r)).1)
      (fun j r => -mult (finiteAcousticGeneratorFlux Ω
        (finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G []) (s - r)).2.1 j))
      (fun r => -mult (finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G []) (s - r)).2.2.1)
      (fun r => -lift (finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G []) (s - r)).2.2.2)
      W Vr D)
    (h0 : W 0 = lift (G [] s)) :
    ∀ r ∈ Icc 0 (min T (s - a)), W r = lift (G [] (s - r)) := by
  obtain ⟨A', S', K, K', L₀, hK, hK', hC⟩ := h.exists_shiftedHyperbolicCoefficients hk F hF hB
  exact ((h.isShiftedHyperbolicSolution hk).mono_right hsb).reversed_eqOn has hT hc hK hK'
    (hC.mono_right hsb) hR h0

/-- **The system (6.6), left traces: left continuity of the words.** For the finite physical
evolution, left continuity at `s` of all words of length at most `m` follows from right continuity
at `0` of the words of a reversed evolution solving the reversed frozen equation with the common
trace. -/
theorem FiniteAcousticLocalEvolution.continuousWithinAt_left_words_of_reversed
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c s T : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (has : a < s) (hsb : s ≤ b) (hT : 0 < T)
    {W Vr : ℝ → H} {D : Letter → ℝ → H}
    (hR : IsShiftedHyperbolicSolution J 0 T
      (fun r => mult (finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G []) (s - r)).1)
      (fun j r => -mult (finiteAcousticGeneratorFlux Ω
        (finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G []) (s - r)).2.1 j))
      (fun r => -mult (finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G []) (s - r)).2.2.1)
      (fun r => -lift (finiteAcousticFrozenCoefficients mode hε α ℓ δ γ B (G []) (s - r)).2.2.2)
      W Vr D)
    (h0 : W 0 = lift (G [] s)) {m : ℕ} {y y' : ℝ → List Letter → H}
    (hy : ∀ t ∈ Icc a s, ∀ u : List Letter, u.length ≤ m →
      HasShiftedAcousticTangentialWord J u (lift (G [] t)) (y t u))
    (hy' : ∀ r ∈ Icc 0 T, ∀ u : List Letter, u.length ≤ m →
      HasShiftedAcousticTangentialWord J u (W r) (y' r u))
    (hcont : ∀ u : List Letter, u.length ≤ m →
      ContinuousWithinAt (fun r => y' r u) (Icc 0 T) 0) :
    ∀ u : List Letter, u.length ≤ m → ContinuousWithinAt (fun t => y t u) (Icc a s) s := by
  obtain ⟨A', S', K, K', L₀, hK, hK', hC⟩ := h.exists_shiftedHyperbolicCoefficients hk F hF hB
  exact ((h.isShiftedHyperbolicSolution hk).mono_right hsb).continuousWithinAt_left_words
    has hT hc hK hK' (hC.mono_right hsb) hR h0 hy hy' hcont

end NLW
