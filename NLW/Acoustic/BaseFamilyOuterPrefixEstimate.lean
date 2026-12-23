module

public import NLW.Acoustic.BaseFamilyOuterPrefixInitial
public import NLW.Acoustic.BaseFamilyOuterEnergyBootstrap
import NLW.Acoustic.BaseFamilyOuterPrefixRegularity
import NLW.Acoustic.BaseFamilyOuterPrefixGronwall
import NLW.Acoustic.BaseFamilyOuterPrincipal
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.BaseFamilyOuterPrefixGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.TorusSphereProjectionSobolev

/-! # The word prefix estimate for the outgoing problem

Section 6.2, Proposition 6.3, in the form required by the continuation to `s = 3 / 2` in
`BaseFamilyOuterEnergyBootstrap`. The weighted energy grows at most by the power `(t / a) ^ (K /
m₀)`, whose exponent is independent of `ε`. The estimate is conditional on explicit budgets for the
initial words and the residual. One of them involves the radius: the final energy must be below a
threshold proportional to `J⁻²`. Since the paper's `J` is exponentially large, fixed powers of `ε`
do not meet these budgets there; the use is at fixed parameters, with data and residual chosen small
after `J`, as for the exact undamped reference.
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
local notation "ω" => mixedWordWeight
local notation "toL2" => shiftedAcousticArrayToL2
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereBaseFamilyOuterPrefixEstimate :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The bound for the energy on the whole slab `[a, 3 / 2]`: the initial
energy and the residual, times the power of the ratio of times. -/
noncomputable def outgoingFinalEnergy (Λ C₀ m₀ w₀ c σ ρ a : ℝ) (M l : ℕ) : ℝ :=
  (3 / 2 / a) ^ (outgoingPrefixRate l C₀ / m₀) *
    (outgoingInitialEnergy Λ C₀ w₀ M l
        (outgoingInitialFactor Λ C₀ w₀ (c / 4) M ^ M * (2 * σ + ρ)) +
      outgoingPrefixRate l C₀ * ρ ^ 2 * outerTransverseVolume * (3 / 2))

section Evolution

variable {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}

/-- The margin of an evolution controls the weighted words by the energy. -/
theorem FiniteAcousticLocalEvolution.margin_mul_weightedWordSquare_le
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (θ lam tau : ℝ) (l : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    c * weightedWordSquare θ lam tau a b l G t ≤
      outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G t := by
  unfold weightedWordSquare outgoingPrefixEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [norm_sq_shiftedAcousticArrayToL2, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_outerTransverse (by fun_prop))
    (integrable_of_continuous_outerTransverse (continuous_growthDensity _ _)) fun x ↦ ?_
  exact ((hL.2.2.2.2 t ht).2 x).2.1 (weightedMixedWord θ lam tau a b G v t x)

/-- One spatial word is one of the weighted mixed words, up to the end times. -/
theorem sq_mul_norm_word_sq_le_weightedWordSquare {θ lam tau w₀ : ℝ} {l : ℕ} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau) (hw₀ : 0 ≤ w₀)
    (hω : ∀ p : List MixedLetter, p.length ≤ l → w₀ ≤ θ * ω lam tau p)
    (G : List L → ℝ → C(X, Vec)) (a b t : ℝ) (w : List L) (hw : w.length ≤ l) :
    (w₀ * ‖toL2 (G w t)‖) ^ 2 ≤ weightedWordSquare θ lam tau a b l G t := by
  let q : List MixedLetter := w.map some
  have hq : mixedTime q = 0 ∧ mixedSpace q = w := by
    simpa only [List.replicate_zero, List.nil_append] using mixed_normal_form 0 w
  have hql : q.length ≤ l := by simpa only [q, List.length_map] using hw
  let Pw := ContinuousLinearMap.compLeftContinuous ℝ X (outgoingScaleVec θ) (G w t)
  have hU : weightedMixedWord θ lam tau a b G q t = ω lam tau q • Pw := by
    simp only [weightedMixedWord, hq.1, hq.2, iteratedDerivWithin_zero, Pw]
  have hle : ‖toL2 (weightedMixedWord θ lam tau a b G q t)‖ ^ 2 ≤
      weightedWordSquare θ lam tau a b l G t :=
    Finset.single_le_sum (f := fun q ↦ ‖toL2 (weightedMixedWord θ lam tau a b G q t)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_graphWordsThrough.mpr hql)
  have hωp := mixedWordWeight_pos hl hτ q
  rw [hU, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hωp] at hle
  refine (pow_le_pow_left₀ (mul_nonneg hw₀ (norm_nonneg _)) ?_ 2).trans hle
  calc
    _ ≤ θ * ω lam tau q * ‖toL2 (G w t)‖ := mul_le_mul_of_nonneg_right (hω q hql) (norm_nonneg _)
    _ = ω lam tau q * (θ * ‖toL2 (G w t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_norm_toL2_le_norm_scale hθ hθ₁ (G w t)) hωp.le

/-- The initial words of an evolution are the tangential derivatives of the
initial section. -/
theorem FiniteAcousticLocalEvolution.initial_word_eq
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V) (hab : a ≤ b)
    {M : ℕ} (hMk : M ≤ k) {g₀ : List L → C(X, Vec)} (hg₀ : g₀ [] = g)
    (hd : ∀ q : List L, q.length < M → ∀ (j : L) (s : ℝ),
      HasDerivAt (fun r ↦ (g₀ q).comp (finiteAcousticTangentialFlow J j r))
        ((g₀ (j :: q)).comp (finiteAcousticTangentialFlow J j s)) s)
    (q : List L) (hq : q.length ≤ M) : G q a = g₀ q := by
  induction q with
  | nil => rw [hL.1, hg₀]
  | cons j q ih =>
    have hq' : q.length < M := hq
    have h₁ := hL.2.2.2.1 a ⟨le_rfl, hab⟩ q (hq'.trans_le hMk) j 0
    rw [ih hq'.le] at h₁
    have h₂ := h₁.unique (hd q hq' j 0)
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using h₂

end Evolution

/-- Section 6.2, Proposition 6.3, with explicit constants: the word prefix estimate at scale `η` for
the outgoing problem, from the coefficient estimates along the reference, small initial words and a
small residual, under the explicit budgets `h₁`, `h₂`, `hθ`, `hfin`; the budget `hθ` contains `J⁻²`.
The bootstrap assumption of the prefix estimate is not needed, because the energy closes its own
continuity argument. -/
theorem baseFamilyOuterWordPrefixEstimate_of_reference (j : ℕ) {C ε R₀ : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hR₀ : 1 ≤ R₀) {m : ℕ} (hm : 12 ≤ m) {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ} (hJ : 4 ≤ J)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    {g : C(X, Vec)} {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (hg : ∀ n : ℕ, ∃ Q : ℝ, FiniteAcousticWordBound J n (toL2 g) Q)
    {C₀ m₀ Λ lam tau θ r ρ σ w₀ κ : ℝ} {bg : Jet FiniteAcousticBackground} {A₀ Rr : Jet Mat}
    {S₀ : L → Jet Mat} {f₀ : Jet Vec}
    (hE : BaseFamilyOuterReferenceEstimates (2 * (m - 1)) C₀ m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B
      (ε ^ 2 * R₀) (3 / 2) bg A₀ Rr S₀ f₀)
    (hC₀ : 0 ≤ C₀) (hm₀ : 0 < m₀) (hΛ : 1 ≤ Λ) (hl : 0 < lam) (hτ : 0 < tau) (hl₁ : lam ≤ 1)
    (hτ₁ : tau ≤ 1) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hσ : 0 < σ) (hw₀ : 0 < w₀) (hw₁ : w₀ ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hω : ∀ p : List MixedLetter, p.length ≤ 2 * (m - 1) → w₀ ≤ θ * ω lam tau p)
    {g₀ : List L → C(X, Vec)} (hg₀ : g₀ [] = g)
    (hgd : ∀ q : List L, q.length < 2 * (m - 1) → ∀ (j : L) (s : ℝ),
      HasDerivAt (fun r ↦ (g₀ q).comp (finiteAcousticTangentialFlow J j r))
        ((g₀ (j :: q)).comp (finiteAcousticTangentialFlow J j s)) s)
    (hgσ : ∀ q : List L, q.length ≤ 2 * (m - 1) → ‖g₀ q‖ ≤ σ)
    (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hκr : κ ≤ r)
    (hκs : θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ (m - 1) +
      outgoingDifferenceConstant Λ (m - 5)) * κ ≤ C₀ * w₀)
    (h₁ : outgoingInitialFactor Λ C₀ w₀ (c / 4) (2 * (m - 1)) ^ (2 * (m - 1)) * (2 * σ + ρ) ≤ 1)
    (h₂ : outgoingInitialFactor Λ C₀ w₀ (c / 4) (2 * (m - 1)) ^ (2 * (m - 1)) * (2 * σ + ρ) ≤ r)
    (hθ : outgoingFinalEnergy Λ C₀ m₀ w₀ c σ ρ (ε ^ 2 * R₀) (2 * (m - 1)) (m - 1) <
      c / 4 * (κ / (mixedEmbeddingConstant * J * w₀⁻¹ + 1)) ^ 2)
    (hfin : outgoingFinalEnergy Λ C₀ m₀ w₀ c σ ρ (ε ^ 2 * R₀) (2 * (m - 1)) (m - 1) ≤
      c / 4 * (w₀ * (η * C)) ^ 2) :
    BaseFamilyOuterWordPrefixEstimate j C ε R₀ hε m α ℓ δ γ J Ω B g c η := by
  intro b hab hb G V he S hS d hd t ht _ w hw
  set a := ε ^ 2 * R₀ with ha_def
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR₀)
  have hc₄ : 0 < c / 4 := by positivity
  have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  obtain ⟨_, G', V', he', -, heq⟩ := he.exists_all_orders hm hJ hab hc₄ F hF hB hS hg (m + 10)
  have hdw : d t w = toL2 (G' w t) := by
    refine HasShiftedAcousticTangentialWord.unique (hd t htI w (by omega)) ?_
    rw [← heq htI]
    exact he'.hasShiftedAcousticTangentialWord htI w (by omega)
  have hω' (p : List MixedLetter) (hp : p.length ≤ 2 * (m - 1)) : w₀ ≤ ω lam tau p :=
    (hω p hp).trans (mul_le_of_le_one_left (mixedWordWeight_pos hl hτ p).le hθ₁)
  let E := outgoingPrefixEnergy hε.ne' α ℓ δ γ θ lam tau a b (m - 1) B G'
  let K := outgoingPrefixRate (m - 1) C₀
  let W := weightedWordSquare θ lam tau a b (m - 1) G'
  let e := mixedEmbeddingConstant * J * w₀⁻¹
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 6).trans (six_le_outgoingPrefixRate _ hC₀)
  have hJ₀ : 0 ≤ J := by linarith only [hJ]
  have he₀ : 0 ≤ e := by
    have := mixedEmbeddingConstant_nonneg
    positivity
  have hvol := outerTransverseVolume_nonneg
  obtain ⟨hEc, E', hE'⟩ := hE.outgoingPrefixEnergy_deriv_le he' hc₄ F hF hB hab hb hθ₀ hθ₁ hl hτ hl₁ hτ₁
    (by linarith only [hJ]) hC₀ hΛ hr hw₀ hw₁ (l := m - 1) (low := m - 5)
    (fun p hp ↦ hω' p (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hWE (s : ℝ) (hs : s ∈ Icc a b) : c / 4 * W s ≤ E s :=
    he'.margin_mul_weightedWordSquare_le θ lam tau (m - 1) hs
  have hW₀ (s : ℝ) : 0 ≤ W s := weightedWordSquare_nonneg ..
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hinit := hE.outgoingPrefixEnergy_initial_le he' hc₄ F hF hB hab hl₁ hτ₁ hC₀ hΛ hr hw₀
    hθ₀ hθ₁ hl hτ hω hb (by omega) (l := m - 1) le_rfl hσ
    (fun q hq ↦ by
      rw [he'.initial_word_eq hab.le (by omega) hg₀ hgd q hq]
      exact hgσ q hq) hρ h₁ h₂ hEc
  have hP : 0 ≤ K * ρ ^ 2 * outerTransverseVolume := by positivity
  have hEa : 0 ≤ E a := (mul_nonneg hc₄.le (hW₀ a)).trans (hWE a haI)
  have hq : 0 ≤ K / m₀ := by positivity
  have hgrow : (b / a) ^ (K / m₀) * (E a + K * ρ ^ 2 * outerTransverseVolume * (b - a)) ≤
      outgoingFinalEnergy Λ C₀ m₀ w₀ c σ ρ a (2 * (m - 1)) (m - 1) := by
    unfold outgoingFinalEnergy
    refine mul_le_mul ?_ (add_le_add hinit ?_) ?_ ?_
    · exact Real.rpow_le_rpow (div_pos (ha.trans hab) ha).le
        (div_le_div_of_nonneg_right hb ha.le) hq
    · exact mul_le_mul_of_nonneg_left (by linarith only [hb, ha]) hP
    · exact add_nonneg hEa (mul_nonneg hP (sub_nonneg.mpr hab.le))
    · exact Real.rpow_nonneg (by positivity) _
  have hbound := le_div_rpow_mul_of_bootstrap ha hab.le hq hP hEa hEc (fun s hs ↦ (hE' s hs).1)
    (θ := c / 4 * (κ / (e + 1)) ^ 2)
    (fun s hs hsθ ↦ by
      have hsI := Ioo_subset_Icc_self hs
      have hs₀ : 0 < s := ha.trans hs.1
      have hWs : W s ≤ (κ / (e + 1)) ^ 2 :=
        le_of_mul_le_mul_left ((hWE s hsI).trans hsθ) hc₄
      have hsq : √(W s) ≤ κ / (e + 1) := Real.sqrt_le_iff.mpr ⟨by positivity, hWs⟩
      have hlow (p : List MixedLetter) (hp : p.length ≤ m - 5) (x : X) :
          ‖mixedJet 1 G' p s x‖ ≤ κ := by
        have h := he'.norm_mixedJet_le_weightedWordSquare hc₄ F hF hB hJ (lam := lam) (tau := tau)
          (l := m - 1) hθ₀ hθ₁ hw₀ (fun p hp ↦ hω p (by omega)) p (by omega) (by omega) hs x
        refine h.trans ((mul_le_mul_of_nonneg_left hsq he₀).trans ?_)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith only [hκ]
      have h := (hE' s hs).2 κ hκ hκ₁ hκr hκs hlow
      have hu (x : X) : ‖G' [] s x‖ ≤ r := by
        have h₀ := (hlow [] (Nat.zero_le _) x).trans hκr
        rwa [mixedJet_nil] at h₀
      have hm := hE.weightedWordSquare_le he' (l := m - 1) hsI
        ⟨hs.1, hs.2.trans_le hb⟩ hu
      have hWm : K * W s ≤ K / m₀ / s * E s := by
        have h₃ : W s ≤ E s / (m₀ * s) := by
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact hm
        calc
          _ ≤ K * (E s / (m₀ * s)) := mul_le_mul_of_nonneg_left h₃ hK
          _ = _ := by field_simp
      exact h.trans (add_le_add hWm le_rfl))
    (hgrow.trans_lt hθ)
  have hEt : E t ≤ c / 4 * (w₀ * (η * C)) ^ 2 := (hbound t htI).trans (hgrow.trans hfin)
  have hWt : W t ≤ (w₀ * (η * C)) ^ 2 := le_of_mul_le_mul_left ((hWE t htI).trans hEt) hc₄
  have hηC : 0 ≤ η * C := mul_nonneg hη hC
  have hword := (sq_mul_norm_word_sq_le_weightedWordSquare hθ₀ hθ₁ hl hτ hw₀.le
    (fun p hp ↦ hω p (by omega)) G' a b t w hw).trans hWt
  have hnorm : ‖d t w‖ ≤ η * C := by
    rw [hdw]
    exact le_of_mul_le_mul_left ((pow_le_pow_iff_left₀ (by positivity) (by positivity)
      two_ne_zero).mp hword) hw₀
  refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ hη)
  have hlogR : 1 ≤ 1 + Real.log R₀ := le_add_of_nonneg_right (Real.log_nonneg hR₀)
  have hlog : 1 ≤ outgoingBootstrapLog ε R₀ t :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr ht.1.le))
  have hrem : 0 ≤ outgoingBootstrapRemainder j C ε R₀ t := by
    have := zero_le_one.trans hlog
    unfold outgoingBootstrapRemainder
    positivity
  have h₃ : C ≤ C * (1 + Real.log R₀) ^ (j + 2) * outgoingBootstrapLog ε R₀ t ^ ((j + 1) ^ 2) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right hC
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hlogR) (one_le_pow₀ hlog))
  linarith only [h₃, hrem]

end NLW
