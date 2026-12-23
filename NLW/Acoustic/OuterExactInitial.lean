module

public import NLW.Acoustic.OuterExactGrowth
public import NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.OuterExactGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.BaseFamilyOuterPrefixGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # The localized initial energy

Section 6.3, the energy at the initial time. The equation expresses each time derivative through
spatial words, with polynomial losses in `ε⁻¹`. Small spatial words of the data through order `M`
and a small residual therefore give a small energy of order `l`, `2 l ≤ M`, at every center of the
sphere of radius `J`, with no loss in `J`.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "mixedSource" => finiteAcousticMixedSource
local notation "ω" => mixedWordWeight
local notation "ord" => mixedParabolicOrder
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereOuterExactInitial : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

section Evolution

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c D : ℝ} {k M : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  {C Λ lam tau θ r ρ w₀ : ℝ} {m₀ : ℝ → ℝ} {bg : Jet FiniteAcousticBackground} {A₀ R₀ : Jet Mat}
  {S₀ : L → Jet Mat} {f₀ : Jet Vec} {A R : Jet Mat} {T : L → Jet Mat} {f : Jet Vec}

/-- The reference coefficient words are bounded without weights. -/
private theorem outerExact_reference_words_le
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    {t : ℝ} (ht : t ∈ Ioo a D) (x : X) (p : List MixedLetter) (hp : p.length ≤ M) :
    ‖A₀ p t x‖ ≤ Λ + C * w₀⁻¹ ∧ ‖R₀ p t x‖ ≤ Λ + C * w₀⁻¹ ∧
      ∀ j, ‖S₀ j p t x‖ ≤ Λ + C * w₀⁻¹ := by
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hCw : 0 ≤ C * w₀⁻¹ := by positivity
  have hωp := (mixedWordWeight_pos hl hτ p).le
  have hdiv {y : ℝ} (hy : 0 ≤ y) (h : ω lam tau p * (θ * y) ≤ C) : y ≤ Λ + C * w₀⁻¹ := by
    have h₁ : w₀ * y ≤ C :=
      (mul_le_mul_of_nonneg_right (hω p hp) hy).trans (le_trans (le_of_eq (by ring)) h)
    have h₂ : y ≤ C * w₀⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hw₀, mul_comm]
      exact h₁
    linarith only [h₂, hΛ₀]
  have hdiv' {y : ℝ} (hy : 0 ≤ y) (h : ω lam tau p * y ≤ C) : y ≤ Λ + C * w₀⁻¹ :=
    hdiv hy ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy hθ₁) hωp).trans h)
  have hW := hE.words t ht x
  rcases p.length.eq_zero_or_pos with h₀ | h₀
  · obtain rfl := List.eq_nil_of_length_eq_zero h₀
    have hn := hE.derivative_le t ht x 0 (by simpa using hr) 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, ← hE.read t ht x] at hn
    have h₁ := (norm_fst_le _).trans hn
    have h₂ := (norm_snd_le _).trans hn
    have h₃ := (norm_fst_le _).trans h₂
    have h₄ := (norm_fst_le _).trans ((norm_snd_le _).trans h₂)
    have hle : Λ ≤ Λ + C * w₀⁻¹ := le_add_of_nonneg_right hCw
    exact ⟨h₁.trans hle, h₄.trans hle, fun j ↦
      ((norm_le_pi_norm (fun j ↦ S₀ j [] t x) j).trans h₃).trans hle⟩
  · exact ⟨hdiv' (norm_nonneg _) ((hW.mass p h₀ hp).trans (mul_le_of_le_one_right hC hτ₁)),
      hdiv (norm_nonneg _) ((mul_le_mul_of_nonneg_left
        (mul_norm_le_norm_outgoingScaleMat hθ hθ₁ _) hωp).trans (hW.reaction p hp)),
      fun j ↦ hdiv' (norm_nonneg _) ((hW.flux j p h₀ hp).trans (mul_le_of_le_one_right hC hl₁))⟩

/-- The coefficient words of length at most `M` along a solution, at an interior
point where the difference is at most `r` and all words of the solution of at most
the same parabolic order as the given one are at most `1`. -/
theorem OuterExactReference.coefficient_le
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (h : EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f)
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    (hbD : b ≤ D) (hMk : M ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) (x : X)
    (hu : ‖mixedJet 1 G [] t x‖ ≤ r) (p : List MixedLetter) (hp : p.length ≤ M)
    (h₁ : ∀ q, ord q ≤ ord p → ‖mixedJet 1 G q t x‖ ≤ 1) :
    ‖A p t x‖ ≤ outgoingCoefficientSize Λ C w₀ M ∧
      ‖R p t x‖ ≤ outgoingCoefficientSize Λ C w₀ M ∧
      ∀ j, ‖T j p t x‖ ≤ outgoingCoefficientSize Λ C w₀ M := by
  obtain ⟨dA, dR, dT⟩ := hE.coefficient_sub_le_of_order hL hc F hF hB h hΛ hr hbD le_rfl hMk
    (low := M) (by omega) ht x hu p hp (fun q _ hq ↦ h₁ q hq) zero_le_one (fun q _ hq ↦ h₁ q hq)
  obtain ⟨eA, eR, eT⟩ := outerExact_reference_words_le hE hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω
    ⟨ht.1, ht.2.trans_le hbD⟩ x p hp
  have hcomb {P Q : Mat} (hd : ‖P - Q‖ ≤ outgoingDifferenceConstant Λ M * 1)
      (hq : ‖Q‖ ≤ Λ + C * w₀⁻¹) : ‖P‖ ≤ outgoingCoefficientSize Λ C w₀ M := by
    have := norm_le_norm_add_norm_sub' P Q
    unfold outgoingCoefficientSize
    linarith only [this, hd, hq]
  exact ⟨hcomb dA eA, hcomb dR eR, fun j ↦ hcomb (dT j) (eT j)⟩

/-- Section 6.3, the energy at the initial time: at an interior point of the slab, let the spatial
words through order `M` and the residual `ρ` be at most `h₀`, with `Γ ^ M h₀ ≤ min 1 r`, where `Γ`
is `outgoingInitialFactor`. Then every mixed word of parabolic order at most `n ≤ M` is at most `Γ ^
n h₀`. -/
theorem OuterExactReference.mixedJet_le_of_spatial
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    (hbD : b ≤ D) (hMk : M ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) {h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (hρ : ρ ≤ h₀) (hsp : ∀ q : List L, q.length ≤ M → ‖G q t x‖ ≤ h₀)
    (h₁ : outgoingInitialFactor Λ C w₀ c M ^ M * h₀ ≤ 1)
    (h₂ : outgoingInitialFactor Λ C w₀ c M ^ M * h₀ ≤ r)
    (n : ℕ) (hn : n ≤ M) (w : List MixedLetter) (hw : ord w ≤ n) :
    ‖mixedJet 1 G w t x‖ ≤ outgoingInitialFactor Λ C w₀ c M ^ n * h₀ := by
  obtain ⟨A, R, T, f, hjets⟩ := hL.exists_coefficientJets hc F hF hB
  set Γ := outgoingInitialFactor Λ C w₀ c M with hΓ
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΓ₁ : 1 ≤ Γ := one_le_outgoingInitialFactor hΛ₀ hC hw₀ hc M
  have hZ := outgoingCoefficientSize_nonneg hΛ₀ hC hw₀ M
  have hpow {i j : ℕ} (hij : i ≤ j) : Γ ^ i * h₀ ≤ Γ ^ j * h₀ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΓ₁ hij) hh₀
  have hspace (w : List MixedLetter) (h₀' : mixedTime w = 0) (hw : ord w ≤ M) :
      ‖mixedJet 1 G w t x‖ ≤ h₀ := by
    have ho := parabolicOrder_eq w
    simp only [finiteAcousticMixedJet, h₀', one_pow, one_smul, iteratedDeriv_zero]
    exact hsp _ (by omega)
  have hnil : ‖mixedJet 1 G [] t x‖ ≤ r := by
    refine (hspace [] rfl (Nat.zero_le _)).trans (le_trans ?_ h₂)
    simpa only [pow_zero, one_mul] using hpow (Nat.zero_le M)
  induction n generalizing w with
  | zero =>
    have ho := parabolicOrder_eq w
    simpa only [pow_zero, one_mul] using hspace w (by omega) (by omega)
  | succ n ih =>
    have ih' := ih (by omega)
    have ho := parabolicOrder_eq w
    rcases (mixedTime w).eq_zero_or_pos with h0 | hpos
    · refine (hspace w h0 (hw.trans hn)).trans ?_
      simpa only [pow_zero, one_mul] using hpow (Nat.zero_le (n + 1))
    by_cases hlt : ord w ≤ n
    · exact (ih' w hlt).trans (hpow (Nat.le_succ n))
    let v : List MixedLetter := List.replicate (mixedTime w - 1) none ++ (mixedSpace w).map some
    have hv := mixed_normal_form (mixedTime w - 1) (mixedSpace w)
    have hov : ord v = 2 * (mixedTime w - 1) + (mixedSpace w).length := by
      rw [parabolicOrder_eq, hv.1, hv.2]
    have hlen := length_le_mixedParabolicOrder v
    have hwv : mixedJet 1 G w t x = mixedJet 1 G (none :: v) t x := by
      have e₁ : mixedTime (none :: v) = mixedTime w := by
        change mixedTime v + 1 = _
        rw [hv.1]
        omega
      have e₂ : mixedSpace (none :: v) = mixedSpace w := hv.2
      simp only [finiteAcousticMixedJet, e₁, e₂]
    have hH : 0 ≤ Γ ^ n * h₀ := by positivity
    have hsmall (p : List MixedLetter) (hp : ord p ≤ n) : ‖mixedJet 1 G p t x‖ ≤ 1 :=
      (ih' p hp).trans ((hpow (by omega : n ≤ M)).trans h₁)
    have hstep := time_word_le (M := M) (u := mixedJet 1 G) (v := v) (n := n) (A := A) (R := R)
      (T := T) (f := f) (t := t) (x := x) hZ hH (by omega) (by omega) hc
      (fun z ↦ by
        have eq := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
          ((B t).prodMk (G [] t))
          (fun y ↦ ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 y).1) x
        have e₁ := congrArg Prod.fst (hjets.read t (Ioo_subset_Icc_self ht) x)
        have e₂ := congrArg Prod.fst eq
        dsimp only at e₁ e₂
        rw [e₁, e₂]
        exact hL.pointMass (Ioo_subset_Icc_self ht) x z)
      (hL.mixed_equation hc F hF hB hjets v (by omega) ht x)
      (fun p hp ↦ hE.coefficient_le hL hc F hF hB hjets hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD hMk ht x hnil p
        ((length_le_mixedParabolicOrder p).trans (by omega)) (fun q hq ↦ hsmall q (by omega)))
      (by
        rw [hE.forcing_eq hL hjets hbD le_rfl hMk v (by omega) ht x]
        refine ((hE.residual t ⟨ht.1, ht.2.trans_le hbD⟩ x v (by omega)).trans hρ).trans ?_
        simpa only [pow_zero, one_mul] using hpow (Nat.zero_le n))
      ih'
    rw [hwv]
    refine hstep.trans ?_
    rw [pow_succ', mul_assoc Γ]
    refine mul_le_mul_of_nonneg_right ?_ hH
    rw [hΓ, outgoingInitialFactor]
    exact le_add_of_nonneg_left zero_le_one

/-- The bound for the localized initial energy in terms of the mixed words. The
last factor bounds the integral of the localizing weight. -/
noncomputable def outerExactInitialEnergy (ε Λ C w₀ : ℝ) (M l : ℕ) (H : ℝ) : ℝ :=
  ((𝒲 l).card : ℝ) * (216 * outgoingCoefficientSize Λ C w₀ M * H ^ 2 * ((ε ^ 2)⁻¹ / 2))

theorem outerExactInitialEnergy_nonneg (ε : ℝ) {Λ C w₀ : ℝ} (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hw : 0 < w₀)
    (M l : ℕ) (H : ℝ) : 0 ≤ outerExactInitialEnergy ε Λ C w₀ M l H := by
  have := outgoingCoefficientSize_nonneg hΛ hC hw M
  unfold outerExactInitialEnergy
  positivity

/-- Section 6.3, the energy at the initial time: let `2 l ≤ M`, let the data have spatial words
through order `M` at most `σ`, let the residual be at most `ρ`, and let `Γ ^ M (2 σ + ρ) ≤ min 1 r`,
where `Γ` is `outgoingInitialFactor`. If the energy of order `l` is continuous on `[a, b]`, then at
the initial time it is at most `outerExactInitialEnergy`, at any center. -/
theorem OuterExactReference.energy_initial_le
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hε₀ : 0 < ε) (hab : a < b)
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    (hbD : b ≤ D) (hMk : M ≤ k) {l : ℕ} (hlM : 2 * l ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (hdata : ∀ q : List L, q.length ≤ M → ‖G q a‖ ≤ σ) (hρ : 0 ≤ ρ) (c₀ : UnitSphere)
    (h₁ : outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) ≤ 1)
    (h₂ : outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) ≤ r)
    (hEc : ContinuousOn (outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G c₀) (Icc a b)) :
    outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G c₀ a ≤
      outerExactInitialEnergy ε Λ C w₀ M l (outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ)) := by
  classical
  set H := outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) with hH
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΓ₁ := one_le_outgoingInitialFactor hΛ₀ hC hw₀ hc M
  have hh₀ : 0 ≤ 2 * σ + ρ := by positivity
  have hZ := outgoingCoefficientSize_nonneg hΛ₀ hC hw₀ M
  have hH₀ : 0 ≤ H := mul_nonneg (pow_nonneg (zero_le_one.trans hΓ₁) _) hh₀
  obtain ⟨A, R, T, f, hjets⟩ := hL.exists_coefficientJets hc F hF hB
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hnear : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b ∧ ∀ q ∈ graphWordsThrough L M, ‖G q t‖ ≤ 2 * σ := by
    have hI : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT hab
    refine hI.and ?_
    rw [Filter.eventually_all_finset]
    intro q hq
    have hq' := mem_graphWordsThrough.mp hq
    have hcq := ((hL.2.2.1 q (hq'.trans hMk)).norm a haI).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
    exact (hcq.eventually (gt_mem_nhds ((hdata q hq').trans_lt (by linarith only [hσ])))).mono
      fun _ h ↦ h.le
  have hbound : ∀ᶠ t in 𝓝[>] a, outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G c₀ t ≤
      outerExactInitialEnergy ε Λ C w₀ M l H := by
    filter_upwards [hnear] with t ⟨ht, hq⟩
    have hmix (x : X) (w : List MixedLetter) (hw : ord w ≤ M) : ‖mixedJet 1 G w t x‖ ≤ H :=
      hE.mixedJet_le_of_spatial hL hc F hF hB hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD hMk ht x hh₀
        (by linarith only [hσ]) (fun q hq' ↦ (((G q t).norm_coe_le_norm x).trans
          (hq q (mem_graphWordsThrough.mpr hq'))).trans (le_add_of_nonneg_right hρ))
        h₁ h₂ M le_rfl w hw
    unfold outerExactEnergy outerExactInitialEnergy
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hvl := mem_graphWordsThrough.mp hv
    have hvo := mixedParabolicOrder_le v
    have hP : 0 ≤ 216 * outgoingCoefficientSize Λ C w₀ M * H ^ 2 := by positivity
    refine (integral_mono (g := fun x ↦ 216 * outgoingCoefficientSize Λ C w₀ M * H ^ 2 *
      outerExactWeight ε J c₀ x) (integrable_of_continuous_outerTransverse
        ((outerExactWeight ε J c₀).continuous.mul (continuous_growthDensity _ _)))
      (integrable_of_continuous_outerTransverse (by fun_prop)) fun x ↦ ?_).trans ?_
    · have hA := (hE.coefficient_le hL hc F hF hB hjets hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD hMk ht x
        ((hmix x [] (Nat.zero_le _)).trans h₂) [] (Nat.zero_le _)
        (fun q hq ↦ (hmix x q (hq.trans (Nat.zero_le _))).trans h₁)).1
      have e : A [] t x = _ := congrArg Prod.fst (hjets.read t (Ioo_subset_Icc_self ht) x)
      rw [e] at hA
      have hU : ‖weightedMixedWord θ lam tau a b G v t x‖ ≤ H := by
        rw [weightedMixedWord_apply θ lam tau G v ht x, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mixedWordWeight_pos hl hτ v)]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (mixedWordWeight_le_one hl hτ hl₁ hτ₁ v)).trans
            ((norm_outgoingScaleVec_le hθ hθ₁ _).trans (hmix x v (by omega)))
      have hsq : (∑ i, weightedMixedWord θ lam tau a b G v t x i ^ 2) ≤ 6 * H ^ 2 := by
        calc
          _ ≤ ∑ _i : Fin 6, H ^ 2 := Finset.sum_le_sum fun i _ ↦
            sq_le_sq' (neg_le_of_abs_le ((norm_le_pi_norm _ i).trans hU))
              ((le_abs_self _).trans ((norm_le_pi_norm _ i).trans hU))
          _ = _ := by simp
      dsimp only
      rw [mul_comm _ (outerExactWeight ε J c₀ x)]
      refine mul_le_mul_of_nonneg_left ((disk_density_le_norm _ _).trans ?_)
        (outerExactWeight_nonneg ε J c₀ x)
      calc
        _ ≤ 36 * outgoingCoefficientSize Λ C w₀ M * (6 * H ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hsq
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_outerExactWeight_le hε₀ J c₀) hP
  have hlim : Tendsto (outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G c₀) (𝓝[>] a)
      (𝓝 (outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G c₀ a)) :=
    (hEc a haI).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
  exact le_of_tendsto hlim hbound

end Evolution

end NLW
