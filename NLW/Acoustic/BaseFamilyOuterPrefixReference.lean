module

public import NLW.Acoustic.BaseFamilyOuterPrefixEnergy
public import NLW.Acoustic.BaseFamilyOuterPrefixComposition
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixComposition
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearUniqueness
import NLW.Acoustic.FinitePhysicalWeightedBootstrap

/-! # Coefficient estimates along the outgoing reference

Section 6.2, (6.9). The estimates concern the background alone: the mixed words of the coefficients
at zero difference, polynomial bounds for the background words and for the derivatives of the
coefficient functions on a fixed tube, and the lower bound for the mass. The difference between the
coefficients along a solution and along the reference then follows with an explicit constant.
-/

public section

namespace NLW

open Filter Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "ω" => mixedWordWeight

local instance instCompactSpaceUnitSphereBaseFamilyOuterPrefixReference :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Mass, fluxes along the five tangential generators, reaction and forcing
of the outgoing comparison system at one point. -/
@[expose] noncomputable def outgoingGeneratorCoefficients (ε α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    (p : FiniteAcousticPoint) : Mat × (L → Mat) × Mat × Vec :=
  let C := finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ p
  (C.1, finiteAcousticGeneratorFlux Ω C.2.1, C.2.2.1, C.2.2.2)

/-- Section 6.2, (6.9), for the background `B` on `(a, D)`, through mixed order `M`. The jets `b`,
`A₀`, `R₀`, `S₀`, `f₀` are the mixed derivatives of the background and of the coefficients at zero
difference. `C` and `m₀` are independent of `ε`, while `Λ` is a power of `ε⁻¹`. The reaction is
conjugated by the weight `θ` of the potential, because its entry `b₁ = d_B / (2 ε)` in the equation
`h_t = b₁ u` is not bounded. The weight is of order `ε`. -/
structure BaseFamilyOuterReferenceEstimates (M : ℕ) (C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J : ℝ)
    (Ω : ℝ × ℝ) (B : ℝ → C(X, FiniteAcousticBackground)) (a D : ℝ)
    (b : Jet FiniteAcousticBackground) (A₀ R₀ : Jet Mat) (S₀ : L → Jet Mat) (f₀ : Jet Vec) :
    Prop where
  background : HasMixedJets 1 J a D M b
  background_nil : ∀ t ∈ Ioo a D, ∀ x, b [] t x = B t x
  background_le : ∀ t ∈ Ioo a D, ∀ x p, p.length ≤ M → ‖b p t x‖ ≤ Λ
  mass_jets : HasMixedJets 1 J a D M A₀
  reaction_jets : HasMixedJets 1 J a D M R₀
  flux_jets : ∀ j, HasMixedJets 1 J a D M (S₀ j)
  forcing_jets : HasMixedJets 1 J a D M f₀
  read : ∀ t ∈ Ioo a D, ∀ x, (A₀ [] t x, (fun j ↦ S₀ j [] t x), R₀ [] t x, f₀ [] t x) =
    outgoingGeneratorCoefficients ε α ℓ δ γ Ω (B t x, 0)
  words : ∀ t ∈ Ioo a D, ∀ x, OutgoingReferenceWordBounds lam tau C J M A₀
    (fun p s y ↦ outgoingScaleMat θ (R₀ p s y)) S₀ t x
  residual : ∀ t ∈ Ioo a D, ∀ x p, p.length ≤ M → ‖f₀ p t x‖ ≤ ρ
  domain : ∀ t ∈ Ioo a D, ∀ x (u : Vec), ‖u‖ ≤ r →
    (B t x, u) ∈ finiteAcousticPointDomain .outgoing ε α ℓ γ
  derivative_le : ∀ t ∈ Ioo a D, ∀ x (u : Vec), ‖u‖ ≤ r → ∀ i ≤ M + 1,
    ‖iteratedFDeriv ℝ i (outgoingGeneratorCoefficients ε α ℓ δ γ Ω) (B t x, u)‖ ≤ Λ
  mass_lower : ∀ t ∈ Ioo a D, ∀ x (u : Vec), ‖u‖ ≤ r → ∀ z : Vec,
    m₀ * t * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (B t x, u)).1 *ᵥ z)

/-- The explicit constant for coefficient differences through order `m`. -/
noncomputable def outgoingDifferenceConstant (Λ : ℝ) (m : ℕ) : ℝ :=
  mixedCompositionCount m * ((m + 1) * (Λ * (Λ + 1) ^ m))

theorem outgoingDifferenceConstant_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (m : ℕ) :
    0 ≤ outgoingDifferenceConstant Λ m :=
  mul_nonneg (mixedCompositionCount_nonneg m) (by positivity)

theorem HasMixedJets.mono_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ J a b b' : ℝ} {k k' : ℕ} {P : Jet E} (h : HasMixedJets σ J a b k P) (hb : b' ≤ b)
    (hk : k' ≤ k) : HasMixedJets σ J a b' k' P :=
  fun w hw j t ht x ↦ h w (hw.trans_le hk) j t ⟨ht.1, ht.2.trans_le hb⟩ x

section Evolution

variable {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c D : ℝ} {k M : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  {C m₀ Λ lam tau θ r ρ : ℝ} {bg : Jet FiniteAcousticBackground} {A₀ R₀ : Jet Mat}
  {S₀ : L → Jet Mat} {f₀ : Jet Vec} {A R : Jet Mat} {T : L → Jet Mat} {f : Jet Vec}

private theorem contDiff_outgoingExpand (Ω : ℝ × ℝ) :
    ContDiff ℝ ∞ (expandAcousticPointCoefficients Ω) := by
  refine contDiff_fst.prodMk ((contDiff_pi.mpr ?_).prodMk contDiff_snd.snd)
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun C : Coefficients ↦ C.2.1 i) :=
    (contDiff_pi.mp contDiff_snd.fst) i
  intro j
  rcases j with j | j
  · fin_cases j
    · change ContDiff ℝ ∞ (fun C : Coefficients ↦ finiteAcousticGeneratorFlux Ω C.2.1 (.inl 0))
      simpa only [finiteAcousticGeneratorFlux_inl_zero] using (hc 0).const_smul Ω.1
    · change ContDiff ℝ ∞ (fun C : Coefficients ↦ finiteAcousticGeneratorFlux Ω C.2.1 (.inl 1))
      simpa only [finiteAcousticGeneratorFlux_inl_one] using (hc 0).const_smul Ω.2
  · simpa only [finiteAcousticGeneratorFlux_inr] using hc j.succ

private theorem contDiffOn_outgoingGeneratorCoefficients (hε : ε ≠ 0) :
    ContDiffOn ℝ ∞ (outgoingGeneratorCoefficients ε α ℓ δ γ Ω)
      (finiteAcousticPointDomain .outgoing ε α ℓ γ) :=
  (contDiff_outgoingExpand Ω).comp_contDiffOn
    (contDiffOn_finiteAcousticPointCoefficients .outgoing hε α ℓ δ γ)

/-- The weighted reordering defect of a mixed word uses only words with the
same letters counts, hence the same weight. -/
theorem FiniteAcousticLocalEvolution.norm_mixedJet_reorder_le_of_weight
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hJ : 0 < J) (Q : Vec →L[ℝ] Vec) (w : List MixedLetter) (hw : w.length + 1 ≤ k) {t : ℝ}
    (ht : t ∈ Ioo a b) (x : X) {N : ℝ} (hN : 0 ≤ N)
    (hz : ∀ q, q.length = w.length → ω lam tau q = ω lam tau w → ‖Q (mixedJet 1 G q t x)‖ ≤ N)
    (j : L) :
    ‖Q (mixedJet 1 G (some j :: w) t x) - Q (mixedJet 1 G (w ++ [some j]) t x)‖ ≤
      (w.length : ℝ) * (J⁻¹ * tangentialBracketSize j) * N := by
  have ho := mixed_order w
  have hω (p : List MixedLetter) : ω lam tau p = tau ^ mixedTime p * lam ^ (mixedSpace p).length := by
    induction p with
    | nil => simp [mixedWordWeight, mixedTime, mixedSpace]
    | cons i p ih =>
      cases i <;> simp only [mixedWordWeight, ih, mixedTime, mixedSpace, List.filterMap_cons,
        id_eq, List.length_cons, pow_succ] <;> ring
  have he := hL.iteratedDeriv_spatial_word_reorder hc F hF hB (mixedTime w) j (mixedSpace w)
    (by omega) ht
  let ev : C(X, Vec) →L[ℝ] Vec := Q.comp (ContinuousMap.evalCLM ℝ x)
  have ee := congrArg ev he
  have hm (z : List L → C(X, Vec)) : ev (spatialReorder J z j (mixedSpace w)) =
      spatialReorder J (fun q ↦ ev (z q)) j (mixedSpace w) :=
    map_spatialReorder J z j (mixedSpace w) ev.toLinearMap
  rw [map_add, hm] at ee
  change Q (iteratedDeriv (mixedTime w) (G (j :: mixedSpace w)) t x) =
    Q (iteratedDeriv (mixedTime w) (G (mixedSpace w ++ [j])) t x) +
      spatialReorder J (fun q ↦ Q (iteratedDeriv (mixedTime w) (G q) t x)) j (mixedSpace w) at ee
  have htime : mixedTime (w ++ [some j]) = mixedTime w := by
    rw [mixedTime_append, show mixedTime [some j] = 0 from rfl, add_zero]
  have hspace : mixedSpace (w ++ [some j]) = mixedSpace w ++ [j] := mixedSpace_append _ _
  simp only [finiteAcousticMixedJet, htime, hspace,
    show mixedTime (some j :: w) = mixedTime w from rfl,
    show mixedSpace (some j :: w) = j :: mixedSpace w from rfl,
    one_pow, one_smul, ee, add_sub_cancel_left]
  have h := norm_spatialReorder_le (J := J) (j := j) (w := mixedSpace w)
    (z := fun q ↦ Q (iteratedDeriv (mixedTime w) (G q) t x)) hN (fun q hq ↦ by
      have hn := mixed_normal_form (mixedTime w) q
      have h := hz (List.replicate (mixedTime w) none ++ q.map some)
        (by simp only [List.length_append, List.length_replicate, List.length_map]; omega)
        (by rw [hω, hω, hn.1, hn.2, hq])
      simpa only [finiteAcousticMixedJet, hn.1, hn.2, one_pow, one_smul] using h)
  rw [sum_abs_bracket_eq hJ] at h
  refine h.trans ?_
  have hlen : ((mixedSpace w).length : ℝ) ≤ w.length := by exact_mod_cast (by omega)
  have hb := tangentialBracketSize_nonneg j
  have hJi : 0 ≤ J⁻¹ := (inv_pos.mpr hJ).le
  gcongr

/-- The forcing of the comparison system does not depend on the difference,
so its words along the solution are the words along the reference. -/
theorem BaseFamilyOuterReferenceEstimates.forcing_eq
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (h : EvolutionCoefficientJets .outgoing hε α ℓ δ γ J Ω B a b k G A R T f)
    (hbD : b ≤ D) {l : ℕ} (hlM : l ≤ M) (hlk : l ≤ k)
    (p : List MixedLetter) (hp : p.length ≤ l) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    f p t x = f₀ p t x := by
  refine (h.forcing.mono_right le_rfl hlk).eq_of_nil (hE.forcing_jets.mono_right hbD hlM)
    (fun s hs y ↦ ?_) p hp t ht x
  have h₁ := congrArg (fun z ↦ z.2.2.2) (h.read s (Ioo_subset_Icc_self hs) y)
  have h₂ := congrArg (fun z ↦ z.2.2.2) (hE.read s ⟨hs.1, hs.2.trans_le hbD⟩ y)
  have h₃ := congrArg (fun z : Coefficients ↦ z.2.2.2)
    (finiteAcousticSectionCoefficientsOfPoint_apply .outgoing hε α ℓ δ γ ((B s).prodMk (G [] s))
      (fun y ↦ ((hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).2 y).1) y)
  dsimp only [outgoingGeneratorCoefficients] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  exact finiteAcousticPointCoefficients_source_eq_zero_state .outgoing ε α ℓ δ γ _

/-- Section 6.2, (6.9) and Proposition 6.3: the mixed words of the coefficients along a solution,
minus those along the reference, are linear in the words of the solution, with an explicit constant.
Only words of at most the same parabolic order enter. -/
theorem BaseFamilyOuterReferenceEstimates.coefficient_sub_le_of_order
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (h : EvolutionCoefficientJets .outgoing hε α ℓ δ γ J Ω B a b k G A R T f)
    (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hbD : b ≤ D) {l low : ℕ} (hlM : l ≤ M) (hlk : l ≤ k)
    (hcount : l < 2 * (low + 1)) {t : ℝ} (ht : t ∈ Ioo a b) (x : X)
    (hu : ‖mixedJet 1 G [] t x‖ ≤ r) (p : List MixedLetter) (hp : p.length ≤ l)
    (hlo : ∀ q, q.length ≤ low → mixedParabolicOrder q ≤ mixedParabolicOrder p →
      ‖mixedJet 1 G q t x‖ ≤ 1) {N : ℝ} (hN : 0 ≤ N)
    (hhi : ∀ q, q.length ≤ l → mixedParabolicOrder q ≤ mixedParabolicOrder p →
      ‖mixedJet 1 G q t x‖ ≤ N) :
    ‖A p t x - A₀ p t x‖ ≤ outgoingDifferenceConstant Λ l * N ∧
      ‖R p t x - R₀ p t x‖ ≤ outgoingDifferenceConstant Λ l * N ∧
      ∀ j, ‖T j p t x - S₀ j p t x‖ ≤ outgoingDifferenceConstant Λ l * N := by
  classical
  let Φ := outgoingGeneratorCoefficients ε α ℓ δ γ Ω
  let P : Jet FiniteAcousticPoint := fun q s y ↦ (bg q s y, mixedJet 1 G q s y)
  let P₀ : Jet FiniteAcousticPoint := fun q s y ↦ (bg q s y, 0)
  have htD : t ∈ Ioo a D := ⟨ht.1, ht.2.trans_le hbD⟩
  have hsub (s : ℝ) (hs : s ∈ Ioo a b) : s ∈ Ioo a D := ⟨hs.1, hs.2.trans_le hbD⟩
  have hbg := hE.background.mono_right hbD hlM
  have hP : HasMixedJets 1 J a b l P := fun w hw j s hs y ↦
    (hbg w hw j s hs y).prodMk ((hL.hasMixedJets_words hc F hF hB) w (hw.trans_le hlk) j s hs y)
  have hP₀ : HasMixedJets 1 J a b l P₀ := fun w hw j s hs y ↦
    (hbg w hw j s hs y).prodMk (hasDerivAt_const _ _)
  have hPn (s : ℝ) (hs : s ∈ Ioo a b) (y : X) : P [] s y = (B s y, G [] s y) := by
    simp only [P, hE.background_nil s (hsub s hs) y, mixedJet_nil]
  have hP₀n (s : ℝ) (hs : s ∈ Ioo a b) (y : X) : P₀ [] s y = (B s y, 0) := by
    simp only [P₀, hE.background_nil s (hsub s hs) y]
  have hΦ := contDiffOn_outgoingGeneratorCoefficients (α := α) (ℓ := ℓ) (δ := δ) (γ := γ)
    (Ω := Ω) hε
  have hop := isOpen_finiteAcousticPointDomain .outgoing hε α ℓ γ
  have hcd {q : FiniteAcousticPoint} (hq : q ∈ finiteAcousticPointDomain .outgoing ε α ℓ γ) :
      ContDiffAt ℝ ∞ Φ q := (hΦ q hq).contDiffAt (hop.mem_nhds hq)
  have hQ : HasMixedJets 1 J a b l (finiteAcousticCompositionJet Φ P) := hP.comp fun s hs y ↦ by
    rw [hPn s hs y]
    exact hcd ((hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).2 y).1
  have hQ₀ : HasMixedJets 1 J a b l (finiteAcousticCompositionJet Φ P₀) := hP₀.comp fun s hs y ↦ by
    rw [hP₀n s hs y]
    exact hcd (hE.domain s (hsub s hs) y 0 (by simpa using hr))
  let W : Jet (Mat × (L → Mat) × Mat × Vec) := fun q s y ↦
    (A q s y, (fun j ↦ T j q s y), R q s y, f q s y)
  let W₀ : Jet (Mat × (L → Mat) × Mat × Vec) := fun q s y ↦
    (A₀ q s y, (fun j ↦ S₀ j q s y), R₀ q s y, f₀ q s y)
  have hW : HasMixedJets 1 J a b l W := fun q hq j s hs y ↦
    (h.mass q (hq.trans_le hlk) j s hs y).prodMk
      ((hasDerivAt_pi.mpr fun i ↦ h.flux i q (hq.trans_le hlk) j s hs y).prodMk
        ((h.reaction q (hq.trans_le hlk) j s hs y).prodMk
          (h.forcing q (hq.trans_le hlk) j s hs y)))
  have hW₀ : HasMixedJets 1 J a b l W₀ := fun q hq j s hs y ↦
    ((hE.mass_jets.mono_right hbD hlM) q hq j s hs y).prodMk
      ((hasDerivAt_pi.mpr fun i ↦ ((hE.flux_jets i).mono_right hbD hlM) q hq j s hs y).prodMk
        (((hE.reaction_jets.mono_right hbD hlM) q hq j s hs y).prodMk
          ((hE.forcing_jets.mono_right hbD hlM) q hq j s hs y)))
  have hWe : W p t x = finiteAcousticCompositionJet Φ P p t x := by
    refine hW.eq_of_nil hQ (fun s hs y ↦ ?_) p hp t ht x
    rw [finiteAcousticCompositionJet_nil, hPn s hs y]
    have eq := finiteAcousticSectionCoefficientsOfPoint_apply .outgoing hε α ℓ δ γ
      ((B s).prodMk (G [] s))
      (fun y ↦ ((hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).2 y).1) y
    exact (h.read s (Ioo_subset_Icc_self hs) y).trans
      ((expandAcousticPointCoefficients_readback Ω _ y).symm.trans
        (congrArg (expandAcousticPointCoefficients Ω) eq))
  have hW₀e : W₀ p t x = finiteAcousticCompositionJet Φ P₀ p t x := by
    refine hW₀.eq_of_nil hQ₀ (fun s hs y ↦ ?_) p hp t ht x
    rw [finiteAcousticCompositionJet_nil, hP₀n s hs y]
    exact hE.read s (hsub s hs) y
  let P' : Jet FiniteAcousticPoint := fun q s y ↦ (bg q s y,
    if mixedParabolicOrder q ≤ mixedParabolicOrder p then mixedJet 1 G q s y else 0)
  have hP'e (q : List MixedLetter) (hq : mixedParabolicOrder q ≤ mixedParabolicOrder p) :
      P' q t x = P q t x := by
    change (bg q t x, ite _ _ _) = (bg q t x, _)
    rw [ite_eq_left hq]
  have hP'n : P' [] t x = P [] t x := hP'e [] (Nat.zero_le _)
  have hcongr : finiteAcousticCompositionJet Φ P' p t x = finiteAcousticCompositionJet Φ P p t x :=
    finiteAcousticCompositionJet_congr p hP'e
  have hdiffP (q : List MixedLetter) {n : ℝ} (hn : 0 ≤ n)
      (h : mixedParabolicOrder q ≤ mixedParabolicOrder p → ‖mixedJet 1 G q t x‖ ≤ n) :
      ‖P' q t x - P₀ q t x‖ ≤ n := by
    by_cases hq : mixedParabolicOrder q ≤ mixedParabolicOrder p
    · have : P' q t x - P₀ q t x = ((0 : FiniteAcousticBackground), mixedJet 1 G q t x) := by
        rw [hP'e q hq]
        exact Prod.ext (sub_self _) (sub_zero _)
      rw [this, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact h hq
    · have : P' q t x - P₀ q t x = 0 := by
        change (bg q t x, ite _ _ _) - (bg q t x, (0 : Vec)) = 0
        rw [ite_eq_right hq, sub_self]
      rwa [this, norm_zero]
  have hu' : ‖G [] t x‖ ≤ r := by rwa [mixedJet_nil] at hu
  have hseg {z : FiniteAcousticPoint} (hz : z ∈ segment ℝ (P₀ [] t x) (P [] t x)) :
      ∃ u : Vec, ‖u‖ ≤ r ∧ z = (B t x, u) := by
    rw [hPn t ht x, hP₀n t ht x] at hz
    obtain ⟨θ₁, θ₂, h₁, h₂, h₁₂, rfl⟩ := hz
    refine ⟨θ₂ • G [] t x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₂]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [h₁, h₁₂])).trans hu'
    · refine Prod.ext ?_ ?_
      · change θ₁ • B t x + θ₂ • B t x = B t x
        rw [← add_smul, h₁₂, one_smul]
      · change θ₁ • (0 : Vec) + θ₂ • G [] t x = _
        rw [smul_zero, zero_add]
  have hmain := norm_finiteAcousticCompositionJet_sub_le (f := Φ) (u := P') (v := P₀)
    (zero_le_one.trans hΛ) hΛ hN hcount (t := t) (x := x)
    (fun i hi ↦ by
      rw [hP'n, hPn t ht x]
      exact hE.derivative_le t htD x _ hu' i (by omega))
    (fun i hi ↦ by
      have h₀ := hdiffP [] hN (hhi [] (Nat.zero_le _))
      rw [hP'n] at h₀ ⊢
      refine (norm_iteratedFDeriv_sub_le_of_segment (D := Λ) i (fun z hz ↦ ?_)
        (fun z hz ↦ ?_)).trans (mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hΛ))
      · obtain ⟨u, hu, rfl⟩ := hseg hz
        exact hcd (hE.domain t htD x u hu)
      · obtain ⟨u, hu, rfl⟩ := hseg hz
        exact hE.derivative_le t htD x u hu (i + 1) (by omega))
    (fun q hq ↦ by
      change max ‖bg q t x‖ ‖(0 : Vec)‖ ≤ Λ
      rw [norm_zero, max_eq_left (norm_nonneg _)]
      exact hE.background_le t htD x q (hq.trans hlM))
    (fun q hq ↦ hdiffP q zero_le_one (hlo q hq))
    (fun q hq ↦ hdiffP q hN (hhi q hq)) p hp
  rw [hcongr, ← hWe, ← hW₀e] at hmain
  have hmain' : ‖W p t x - W₀ p t x‖ ≤ outgoingDifferenceConstant Λ l * N :=
    hmain.trans_eq (by unfold outgoingDifferenceConstant; ring)
  have h₁ := (norm_fst_le _).trans hmain'
  have h₂ := (norm_snd_le _).trans hmain'
  have h₃ := (norm_fst_le _).trans h₂
  have h₄ := (norm_fst_le _).trans ((norm_snd_le _).trans h₂)
  exact ⟨h₁, h₄, fun j ↦ (norm_le_pi_norm (W p t x - W₀ p t x).2.1 j).trans h₃⟩

/-- `coefficient_sub_le_of_order` when all words of the solution through the
given length are bounded. -/
theorem BaseFamilyOuterReferenceEstimates.coefficient_sub_le
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (h : EvolutionCoefficientJets .outgoing hε α ℓ δ γ J Ω B a b k G A R T f)
    (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hbD : b ≤ D) {l low : ℕ} (hlM : l ≤ M) (hlk : l ≤ k)
    (hcount : l < 2 * (low + 1)) {t : ℝ} (ht : t ∈ Ioo a b) (x : X)
    (hu : ‖mixedJet 1 G [] t x‖ ≤ r)
    (hlo : ∀ p, p.length ≤ low → ‖mixedJet 1 G p t x‖ ≤ 1) {N : ℝ} (hN : 0 ≤ N)
    (hhi : ∀ p, p.length ≤ l → ‖mixedJet 1 G p t x‖ ≤ N)
    (p : List MixedLetter) (hp : p.length ≤ l) :
    ‖A p t x - A₀ p t x‖ ≤ outgoingDifferenceConstant Λ l * N ∧
      ‖R p t x - R₀ p t x‖ ≤ outgoingDifferenceConstant Λ l * N ∧
      ∀ j, ‖T j p t x - S₀ j p t x‖ ≤ outgoingDifferenceConstant Λ l * N :=
  hE.coefficient_sub_le_of_order hL hc F hF hB h hΛ hr hbD hlM hlk hcount ht x hu p hp
    (fun q hq _ ↦ hlo q hq) hN (fun q hq _ ↦ hhi q hq)

end Evolution

end NLW
