module

public import NLW.Acoustic.OuterExactReference
public import NLW.Acoustic.OuterExactTwoJet
public import NLW.Acoustic.OuterDampingComposition
public import NLW.Acoustic.BaseFamilyOuterFlux
import all NLW.Acoustic.OuterExactReference
import all NLW.Acoustic.OuterDampingComposition
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.FinitePhysicalMixedTame
import NLW.Acoustic.BaseFamilyOuterPrefixComposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient estimates at one point and their stability

Section 6.2, (6.9). The bounds of a comparison are a statement at every point of the slab about the
words of the background there. If the first and second derivatives of the comparison change by a
small amount, together with their words, the bounds persist with twice the constant. The bounds are
asked in a small ball of values of the derivatives of the comparison, not of the geometric entries.

The results summarized here hold under the hypotheses of `OuterExactPointBounds.perturb`.
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "L" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight
local notation "TwoJet" => AcousticOuterFirstJet × AcousticOuterSecondJet

/-- The words of the mass, fluxes, reaction and forcing at zero difference, from the words
`b` of the background at the same point. -/
noncomputable def outerExactPointWord (mode : FiniteGraphNormalization) (ε α ℓ : ℝ) (Ω : ℝ × ℝ)
    (b : List MixedLetter → FiniteAcousticBackground) (p : List MixedLetter) :
    Mat × (L → Mat) × Mat × Vec :=
  dampingChain (outerExactCoefficients mode ε α ℓ 0 0 Ω) (fun q ↦ (b q, (0 : Vec))) p

/-- Section 6.2, (6.9) for the undamped system, at one point of the slab. The words `b` of the
background are taken at this point. The entries are those of `OuterExactReference`, with the lower
bound `m` of the time matrix, and the bounds of the normal symbol. The last four fields hold for all
changes of size `r` of the first and second derivatives of the comparison and for all differences of
size `r`. -/
structure OuterExactPointBounds (mode : FiniteGraphNormalization) (M : ℕ)
    (C m Λ lam tau θ r σ s₀ Ctr ε α ℓ J : ℝ) (Ω : ℝ × ℝ)
    (b : List MixedLetter → FiniteAcousticBackground) : Prop where
  background_le : ∀ p, p.length ≤ M → ‖b p‖ ≤ Λ
  mass : ∀ p, 0 < p.length → p.length ≤ M →
    ω lam tau p * ‖(outerExactPointWord mode ε α ℓ Ω b p).1‖ ≤ C * tau
  flux : ∀ j p, 0 < p.length → p.length ≤ M →
    ω lam tau p * ‖(outerExactPointWord mode ε α ℓ Ω b p).2.1 j‖ ≤ C * lam
  reaction : ∀ p, p.length ≤ M →
    ω lam tau p * ‖outgoingScaleMat θ (outerExactPointWord mode ε α ℓ Ω b p).2.2.1‖ ≤ C
  rotation : ∀ j : Fin 3, J⁻¹ * ‖(outerExactPointWord mode ε α ℓ Ω b []).2.1 (.inr j)‖ ≤ C
  angular : ∀ j : Fin 3, ε * ‖(outerExactPointWord mode ε α ℓ Ω b []).2.1 (.inr j)‖ ≤ C
  residual : ∀ p, p.length ≤ M → ‖(outerExactPointWord mode ε α ℓ Ω b p).2.2.2‖ ≤ σ
  domain : ∀ (v : TwoJet) (u : Vec), ‖v‖ ≤ r → ‖u‖ ≤ r →
    (b [] + outerExactShift v, u) ∈ finiteAcousticPointDomain mode ε α ℓ 0
  derivative_le : ∀ (v : TwoJet) (u : Vec), ‖v‖ ≤ r → ‖u‖ ≤ r → ∀ i ≤ M + 1,
    ‖iteratedFDeriv ℝ i (outerExactCoefficients mode ε α ℓ 0 0 Ω) (b [] + outerExactShift v, u)‖ ≤ Λ
  mass_lower : ∀ (v : TwoJet) (u : Vec), ‖v‖ ≤ r → ‖u‖ ≤ r → ∀ z : Vec, m * (∑ i, z i ^ 2) ≤
    z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ 0 0
      (b [] + outerExactShift v, u)).1 *ᵥ z)
  principal : ∀ (v : TwoJet) (u : Vec), ‖v‖ ≤ r → ‖u‖ ≤ r →
    FiniteAcousticOutgoingSlowPrincipalBounds mode ε α ℓ 0 Ctr s₀ (b [] + outerExactShift v, u)

/-- The constant of the stability of the coefficient words, a polynomial in the bound `Λ` of
the background and of the derivatives of the coefficients. -/
noncomputable def outerExactPointConstant (M : ℕ) (Λ : ℝ) : ℝ :=
  mixedCompositionCount M * ((M + 1) * (Λ * (Λ + 1) ^ M))

theorem outerExactPointConstant_nonneg (M : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    0 ≤ outerExactPointConstant M Λ :=
  mul_nonneg (mixedCompositionCount_nonneg M) (by positivity)

variable {mode : FiniteGraphNormalization} {M : ℕ} {C m Λ lam tau θ r σ s₀ Ctr ε α ℓ J : ℝ}
  {Ω : ℝ × ℝ} {b b' : List MixedLetter → FiniteAcousticBackground} {e : List MixedLetter → TwoJet}
  {η : ℝ}

/-- The coefficient words change by a multiple of the change of the comparison. -/
theorem OuterExactPointBounds.word_sub_le
    (h : OuterExactPointBounds mode M C m Λ lam tau θ r σ s₀ Ctr ε α ℓ J Ω b) (hε : ε ≠ 0)
    (hΛ : 1 ≤ Λ) (hη₁ : η ≤ 1) (hηr : η ≤ r) (he : ∀ p, p.length ≤ M → ‖e p‖ ≤ η)
    (hb : ∀ p, p.length ≤ M → b' p = b p + outerExactShift (e p)) (p : List MixedLetter)
    (hp : p.length ≤ M) : ‖outerExactPointWord mode ε α ℓ Ω b' p -
      outerExactPointWord mode ε α ℓ Ω b p‖ ≤ outerExactPointConstant M Λ * η := by
  let Φ := outerExactCoefficients mode ε α ℓ 0 0 Ω
  have hη : 0 ≤ η := (norm_nonneg _).trans (he [] (Nat.zero_le _))
  have hr : 0 ≤ r := hη.trans hηr
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hcd {q : FiniteAcousticPoint} (hq : q ∈ finiteAcousticPointDomain mode ε α ℓ 0) :
      ContDiffAt ℝ ∞ Φ q := (contDiffOn_outerExactCoefficients (δ := 0) (Ω := Ω) hε q hq).contDiffAt
        ((isOpen_finiteAcousticPointDomain mode hε α ℓ 0).mem_nhds hq)
  let x₀ : OuterTorus × UnitSphere :=
    (0, ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩)
  have h₀ := he [] (Nat.zero_le _)
  have hb₀ := hb [] (Nat.zero_le _)
  have hsub (q : List MixedLetter) (hq : q.length ≤ M) :
      ‖((b' q, (0 : Vec)) : FiniteAcousticPoint) - (b q, 0)‖ ≤ η := by
    rw [hb q hq, Prod.mk_sub_mk, add_sub_cancel_left, sub_self, Prod.norm_mk, norm_zero,
      norm_outerExactShift_apply, max_eq_left (norm_nonneg _)]
    exact he q hq
  have hmain := norm_finiteAcousticCompositionJet_sub_le (f := Φ)
    (u := fun q _ _ ↦ (b' q, (0 : Vec))) (v := fun q _ _ ↦ (b q, (0 : Vec))) (D := Λ) (P := Λ) (N := η)
    (low := M) (m := M) hΛ₀ hΛ hη (by omega) (t := 0) (x := x₀)
    (fun i hi ↦ by
      rw [hb₀]
      exact h.derivative_le (e []) 0 (h₀.trans hηr) (by simpa using hr) i (by omega))
    (fun i hi ↦ by
      refine (norm_iteratedFDeriv_sub_le_of_segment (D := Λ) i (p := (b [], (0 : Vec)))
        (q := (b' [], (0 : Vec))) (fun z hz ↦ ?_) fun z hz ↦ ?_).trans
          (mul_le_mul_of_nonneg_left (hsub [] (Nat.zero_le _)) hΛ₀)
      all_goals
        obtain ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩ := hz
        have hz' : t₁ • ((b [], (0 : Vec)) : FiniteAcousticPoint) + t₂ • (b' [], (0 : Vec)) =
            (b [] + outerExactShift (t₂ • e []), 0) := by
          rw [hb₀]
          refine Prod.ext ?_ (by simp)
          change t₁ • b [] + t₂ • (b [] + outerExactShift (e [])) = _
          rw [smul_add, ← add_assoc, ← add_smul, ht, one_smul, map_smul]
        have hv : ‖t₂ • e []‖ ≤ r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₂]
          exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht₁, ht])).trans
            (h₀.trans hηr)
        rw [hz']
      · exact hcd (h.domain _ 0 hv (by simpa using hr))
      · exact h.derivative_le _ 0 hv (by simpa using hr) (i + 1) (by omega))
    (fun q hq ↦ by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      exact h.background_le q hq)
    (fun q hq ↦ (hsub q hq).trans hη₁) hsub p hp
  rw [finiteAcousticCompositionJet_eq_chain, finiteAcousticCompositionJet_eq_chain] at hmain
  refine hmain.trans_eq ?_
  unfold outerExactPointConstant
  ring

/-- Section 6.2: the coefficient estimates at a point persist under a small change of the first and
second derivatives of the comparison and of their words. The constant `C` is doubled, the radius `r`
halved, `Λ` increases by `1` and `σ` by a multiple of `η`. The change `η` is assumed small. -/
theorem OuterExactPointBounds.perturb
    (h : OuterExactPointBounds mode M C m Λ lam tau θ r σ s₀ Ctr ε α ℓ J Ω b) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hJ : 1 ≤ J) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hl : 0 < lam) (hl₁ : lam ≤ 1) (hτ : 0 < tau)
    (hτ₁ : tau ≤ 1) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hη₁ : η ≤ 1) (hηr : η ≤ r / 2)
    (he : ∀ p, p.length ≤ M → ‖e p‖ ≤ η)
    (hb : ∀ p, p.length ≤ M → b' p = b p + outerExactShift (e p))
    (h₁ : outerExactPointConstant M Λ * η ≤ C * tau) (h₂ : outerExactPointConstant M Λ * η ≤ C * lam)
    (h₃ : outerExactPointConstant M Λ * η ≤ C * θ) :
    OuterExactPointBounds mode M (2 * C) m (Λ + 1) lam tau θ (r / 2)
      (σ + outerExactPointConstant M Λ * η) s₀ Ctr ε α ℓ J Ω b' := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (he [] (Nat.zero_le _))
  have hr : 0 ≤ r := by linarith only [hη, hηr]
  let D := outerExactPointConstant M Λ * η
  have hD : 0 ≤ D := mul_nonneg (outerExactPointConstant_nonneg M (zero_le_one.trans hΛ)) hη
  have hDC : D ≤ C := h₃.trans (mul_le_of_le_one_right hC hθ₁)
  have hword := h.word_sub_le hε.ne' hΛ hη₁ (by linarith only [hηr, hr]) he hb
  have hω (p : List MixedLetter) : 0 ≤ ω lam tau p ∧ ω lam tau p ≤ 1 :=
    ⟨(mixedWordWeight_pos hl hτ p).le, mixedWordWeight_le_one hl hτ hl₁ hτ₁ p⟩
  -- A weighted bound survives the change `D`.
  have key {F : Type} [NormedAddCommGroup F] {x y : F} {c d w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1)
      (hx : w * ‖x‖ ≤ c) (hxy : ‖y - x‖ ≤ d) (hdc : d ≤ c) : w * ‖y‖ ≤ 2 * c := by
    have hy : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      have := norm_add_le x (y - x)
      rwa [add_sub_cancel] at this
    have h₁ := mul_le_mul_of_nonneg_left (hy.trans (add_le_add_right hxy ‖x‖)) hw
    have hd : 0 ≤ d := (norm_nonneg _).trans hxy
    have h₂ : w * d ≤ d := mul_le_of_le_one_left hd hw₁
    rw [mul_add] at h₁
    linarith only [h₁, hx, h₂, hdc]
  have p₁ (p : List MixedLetter) (hp : p.length ≤ M) := (norm_fst_le _).trans (hword p hp)
  have p₂ (p : List MixedLetter) (hp : p.length ≤ M) := (norm_snd_le _).trans (hword p hp)
  have p₃ (p : List MixedLetter) (hp : p.length ≤ M) := (norm_fst_le _).trans (p₂ p hp)
  have p₄ (p : List MixedLetter) (hp : p.length ≤ M) := (norm_snd_le _).trans (p₂ p hp)
  have p₅ (p : List MixedLetter) (hp : p.length ≤ M) := (norm_fst_le _).trans (p₄ p hp)
  have p₆ (p : List MixedLetter) (hp : p.length ≤ M) := (norm_snd_le _).trans (p₄ p hp)
  have hshift (v : TwoJet) : b' [] + outerExactShift v = b [] + outerExactShift (e [] + v) := by
    rw [hb [] (Nat.zero_le _), map_add, add_assoc]
  have hv {v : TwoJet} (hv : ‖v‖ ≤ r / 2) : ‖e [] + v‖ ≤ r :=
    (norm_add_le _ _).trans (by linarith only [he [] (Nat.zero_le _), hηr, hv])
  have hu {u : Vec} (hu : ‖u‖ ≤ r / 2) : ‖u‖ ≤ r := hu.trans (by linarith only [hr])
  refine ⟨fun p hp ↦ ?_, fun p hp₀ hp ↦ ?_, fun j p hp₀ hp ↦ ?_, fun p hp ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun p hp ↦ ?_, fun v u h' h'' ↦ ?_, fun v u h' h'' i hi ↦ ?_, fun v u h' h'' z ↦ ?_,
    fun v u h' h'' ↦ ?_⟩
  · rw [hb p hp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_outerExactShift_apply]
    exact add_le_add (h.background_le p hp) ((he p hp).trans hη₁)
  · exact (key (hω p).1 (hω p).2 (h.mass p hp₀ hp) (p₁ p hp) h₁).trans_eq (by ring)
  · exact (key (hω p).1 (hω p).2 (h.flux j p hp₀ hp)
      ((norm_le_pi_norm _ j).trans (p₃ p hp)) h₂).trans_eq (by ring)
  · refine key (hω p).1 (hω p).2 (h.reaction p hp) (d := θ⁻¹ * D) ?_ ?_
    · rw [← map_sub]
      exact (norm_outgoingScaleMat_le hθ hθ₁ _).trans
        (mul_le_mul_of_nonneg_left (p₅ p hp) (inv_pos.mpr hθ).le)
    · rw [inv_mul_le_iff₀ hθ, mul_comm θ C]
      exact h₃
  · exact key (inv_nonneg.mpr (zero_le_one.trans hJ)) (inv_le_one_of_one_le₀ hJ) (h.rotation j)
      ((norm_le_pi_norm _ (Sum.inr j)).trans (p₃ [] (Nat.zero_le _))) hDC
  · exact key hε.le hε₁ (h.angular j) ((norm_le_pi_norm _ (Sum.inr j)).trans (p₃ [] (Nat.zero_le _))) hDC
  · have hy := norm_add_le (outerExactPointWord mode ε α ℓ Ω b p).2.2.2
      ((outerExactPointWord mode ε α ℓ Ω b' p).2.2.2 - (outerExactPointWord mode ε α ℓ Ω b p).2.2.2)
    rw [add_sub_cancel] at hy
    exact hy.trans (add_le_add (h.residual p hp) (p₆ p hp))
  · rw [hshift]
    exact h.domain _ u (hv h') (hu h'')
  · rw [hshift]
    exact (h.derivative_le _ u (hv h') (hu h'') i hi).trans (by linarith only)
  · rw [hshift]
    exact h.mass_lower _ u (hv h') (hu h'') z
  · rw [hshift]
    exact h.principal _ u (hv h') (hu h'')

end NLW
