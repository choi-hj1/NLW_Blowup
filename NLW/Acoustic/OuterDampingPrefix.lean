module

public import NLW.Acoustic.BaseFamilyOuterPrefixInitial
public import NLW.Acoustic.FiniteNonlinearTopOrder
import NLW.Acoustic.BaseFamilyOuterPrefixEstimate
import NLW.Acoustic.BaseFamilyOuterPrefixGronwall
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.BaseFamilyOuterPrefixGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearLocalSolution

/-! # Small solutions of the outer system near a comparison field

The limit `δ → 0` in Corollary 6.4, with the energy of Section 6.2, Proposition 6.3, at fixed
parameters. The size `s` allowed for the initial words and for the residual depends only on the
order `m`, the target size `η`, the slab, the generator radius, `c`, `r` and the constants `C₀`,
`m₀`, `Λ` of `BaseFamilyOuterReferenceEstimates`, and not on the comparison field itself. This is
what permits a smooth comparison field close to an exact solution of finite regularity: the
comparison field is chosen after `s`.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "ω" => mixedWordWeight
local notation "toL2" => shiftedAcousticArrayToL2

local instance instCompactSpaceUnitSphereOuterDampingPrefix : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- With unit weights every mixed word has weight one. -/
theorem mixedWordWeight_one_one (p : List MixedLetter) : ω 1 1 p = 1 := by
  induction p with
  | nil => rfl
  | cons j p ih => cases j <;> simp only [mixedWordWeight, ih, one_mul]

/-- The energy bound on a slab `[a, D]`, as a function of the size of the data
and of the residual. -/
private noncomputable def dampingFinalEnergy (Λ C₀ m₀ c a D : ℝ) (M l : ℕ) (s : ℝ) : ℝ :=
  (D / a) ^ (outgoingPrefixRate l C₀ / m₀) *
    (outgoingInitialEnergy Λ C₀ 1 M l
        (outgoingInitialFactor Λ C₀ 1 c M ^ M * (2 * s + s)) +
      outgoingPrefixRate l C₀ * s ^ 2 * outerTransverseVolume * (D - a))

private theorem tendsto_dampingFinalEnergy (Λ C₀ m₀ c a D : ℝ) (M l : ℕ) :
    Tendsto (dampingFinalEnergy Λ C₀ m₀ c a D M l) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (dampingFinalEnergy Λ C₀ m₀ c a D M l) := by
    unfold dampingFinalEnergy outgoingInitialEnergy
    fun_prop
  have h := hc.tendsto 0
  have h0 : dampingFinalEnergy Λ C₀ m₀ c a D M l 0 = 0 := by
    simp [dampingFinalEnergy, outgoingInitialEnergy]
  rwa [h0] at h

/-- Section 6.2, Proposition 6.3, and the limit `δ → 0` in Corollary 6.4, at fixed parameters. For
given bounds of the reference coefficients there is one size `s` such that every evolution on a part
`[a, b]` of the slab, whose initial words through order `2 (m - 1)` are at most `s` and whose
comparison field has residual at most `s`, keeps its square integrable words through order `m - 1`
and its mixed words through order `m - 5` below `η`. The size `s` does not depend on the comparison
field, the damping or the evolution. -/
theorem exists_outerDamping_smallness {m : ℕ} (hm : 12 ≤ m)
    {J a D c C₀ m₀ Λ r η : ℝ} (hJ : 4 ≤ J) (ha : 0 < a) (haD : a < D) (hc : 0 < c)
    (hC₀ : 0 < C₀) (hm₀ : 0 < m₀) (hΛ : 1 ≤ Λ) (hr : 0 < r) (hη : 0 < η) :
    ∃ s > (0 : ℝ), s ≤ 1 ∧ ∀ {ε : ℝ} (hε : ε ≠ 0) {α ℓ δ γ : ℝ} {Ω : ℝ × ℝ}
      {B : ℝ → C(X, FiniteAcousticBackground)}
      (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
      (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
      ∀ {bg : Jet FiniteAcousticBackground} {A₀ Rr : Jet Mat} {S₀ : L → Jet Mat} {f₀ : Jet Vec},
      BaseFamilyOuterReferenceEstimates (2 * (m - 1)) C₀ m₀ Λ 1 1 1 r s ε α ℓ δ γ J Ω B
        a D bg A₀ Rr S₀ f₀ →
      ∀ {b : ℝ} {k : ℕ} {g : C(X, Vec)} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)},
      a < b → b ≤ D → 2 * (m - 1) ≤ k →
      FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V →
      (∀ q : List L, q.length ≤ 2 * (m - 1) → ‖G q a‖ ≤ s) →
      (∀ t ∈ Icc a b, FiniteAcousticWordBound J (m - 1) (toL2 (G [] t)) η) ∧
        ∀ t ∈ Ioo a b, ∀ p : List MixedLetter, p.length ≤ m - 5 → ∀ x,
          ‖mixedJet 1 G p t x‖ ≤ η := by
  set M := 2 * (m - 1) with hM
  set K := outgoingPrefixRate (m - 1) C₀ with hKdef
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 6).trans (six_le_outgoingPrefixRate _ hC₀.le)
  have hD₁ := outgoingDifferenceConstant_nonneg (zero_le_one.trans hΛ) (m - 1)
  have hD₂ := outgoingDifferenceConstant_nonneg (zero_le_one.trans hΛ) (m - 5)
  set d := outgoingDifferenceConstant Λ (m - 1) + outgoingDifferenceConstant Λ (m - 5) with hd
  have hd₀ : 0 ≤ d := add_nonneg hD₁ hD₂
  -- The threshold for the short words.
  set κ := min (min 1 r) (min η (C₀ / (d + 1))) with hκdef
  have hκ : 0 < κ := lt_min (lt_min one_pos hr) (lt_min hη (by positivity))
  have hκ₁ : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hκr : κ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hκη : κ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hκd : d * κ ≤ C₀ := by
    have h : κ ≤ C₀ / (d + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h, hκ, hd₀]
  set e := mixedEmbeddingConstant * J with he
  have he₀ : 0 ≤ e := mul_nonneg mixedEmbeddingConstant_nonneg (by linarith only [hJ])
  set N : ℝ := ((graphWordsThrough L (m - 1)).card : ℝ) with hN
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  set τ := min (c * (κ / (e + 1)) ^ 2) (c * (η ^ 2 / (N + 1))) with hτ
  have hτ₀ : 0 < τ := by positivity
  set Γ := outgoingInitialFactor Λ C₀ 1 c M ^ M with hΓ
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, dampingFinalEnergy Λ C₀ m₀ c a D M (m - 1) s < τ ∧
      Γ * (2 * s + s) ≤ 1 ∧ Γ * (2 * s + s) ≤ r ∧ s ≤ 1 ∧ 0 < s := by
    have h₁ := nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
      ((tendsto_dampingFinalEnergy Λ C₀ m₀ c a D M (m - 1)).eventually (Iio_mem_nhds hτ₀))
    have hcont : Tendsto (fun s : ℝ ↦ Γ * (2 * s + s)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun s : ℝ ↦ Γ * (2 * s + s) := by fun_prop
      simpa only [mul_zero, add_zero] using h.tendsto 0
    have h₂ := nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (hcont.eventually (Iio_mem_nhds one_pos))
    have h₃ := nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (hcont.eventually (Iio_mem_nhds hr))
    have h₄ := nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))
    filter_upwards [h₁, h₂, h₃, h₄, self_mem_nhdsWithin] with s a₁ a₂ a₃ a₄ a₅
    exact ⟨a₁, le_of_lt a₂, le_of_lt a₃, le_of_lt a₄, a₅⟩
  obtain ⟨s, hsE, h₁, h₂, hs₁, hs⟩ := hsmall.exists
  refine ⟨s, hs, hs₁, ?_⟩
  intro ε hε α ℓ δ γ Ω B F hF hB bg A₀ Rr S₀ f₀ hE b k g G V hab hb hk hL hdata
  have hJ₁ : 1 ≤ J := by linarith only [hJ]
  let E := outgoingPrefixEnergy hε α ℓ δ γ 1 1 1 a b (m - 1) B G
  let W := weightedWordSquare 1 1 1 a b (m - 1) G
  have hω (p : List MixedLetter) (_ : p.length ≤ M) : (1 : ℝ) ≤ 1 * ω 1 1 p := by
    rw [mixedWordWeight_one_one, one_mul]
  obtain ⟨hEc, E', hE'⟩ := hE.outgoingPrefixEnergy_deriv_le hL hc F hF hB hab hb one_pos le_rfl
    one_pos one_pos le_rfl le_rfl hJ₁ hC₀.le hΛ hr.le one_pos le_rfl (l := m - 1) (low := m - 5)
    (fun p _ ↦ (mixedWordWeight_one_one p).ge) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hWE (t : ℝ) (ht : t ∈ Icc a b) : c * W t ≤ E t :=
    hL.margin_mul_weightedWordSquare_le 1 1 1 (m - 1) ht
  have hW₀ (t : ℝ) : 0 ≤ W t := weightedWordSquare_nonneg ..
  have hvol := outerTransverseVolume_nonneg
  have hinit := hE.outgoingPrefixEnergy_initial_le hL hc F hF hB hab le_rfl le_rfl hC₀.le hΛ hr.le
    one_pos one_pos le_rfl one_pos one_pos hω hb hk (l := m - 1) le_rfl hs hdata hs.le h₁ h₂ hEc
  have hP : 0 ≤ K * s ^ 2 * outerTransverseVolume := by positivity
  have hEa : 0 ≤ E a := (mul_nonneg hc.le (hW₀ a)).trans (hWE a ⟨le_rfl, hab.le⟩)
  have hq : 0 ≤ K / m₀ := by positivity
  have hgrow : (b / a) ^ (K / m₀) * (E a + K * s ^ 2 * outerTransverseVolume * (b - a)) ≤
      dampingFinalEnergy Λ C₀ m₀ c a D M (m - 1) s := by
    unfold dampingFinalEnergy
    refine mul_le_mul ?_ (add_le_add hinit ?_) ?_ ?_
    · exact Real.rpow_le_rpow (div_pos (ha.trans hab) ha).le
        (div_le_div_of_nonneg_right hb ha.le) hq
    · exact mul_le_mul_of_nonneg_left (by linarith only [hb]) hP
    · exact add_nonneg hEa (mul_nonneg hP (sub_nonneg.mpr hab.le))
    · exact Real.rpow_nonneg (div_pos (ha.trans haD) ha).le _
  -- Short mixed words from the energy.
  have hshort (t : ℝ) (ht : t ∈ Ioo a b) (hEt : E t ≤ c * (κ / (e + 1)) ^ 2)
      (p : List MixedLetter) (hp : p.length ≤ m - 5) (x : X) : ‖mixedJet 1 G p t x‖ ≤ κ := by
    have hWt : W t ≤ (κ / (e + 1)) ^ 2 :=
      le_of_mul_le_mul_left ((hWE t (Ioo_subset_Icc_self ht)).trans hEt) hc
    have hsq : √(W t) ≤ κ / (e + 1) := Real.sqrt_le_iff.mpr ⟨by positivity, hWt⟩
    have h := hL.norm_mixedJet_le_weightedWordSquare hc F hF hB hJ (θ := 1) (lam := 1) (tau := 1)
      (w₀ := 1) (l := m - 1) one_pos le_rfl one_pos
      (fun p _ ↦ by rw [mixedWordWeight_one_one, one_mul]) p (by omega) (by omega) ht x
    rw [inv_one, mul_one] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hsq he₀).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hκ]
  have hbound := le_div_rpow_mul_of_bootstrap ha hab.le hq hP hEa hEc (fun t ht ↦ (hE' t ht).1)
    (θ := c * (κ / (e + 1)) ^ 2)
    (fun t ht hEt ↦ by
      have htI := Ioo_subset_Icc_self ht
      have ht₀ : 0 < t := ha.trans ht.1
      have hlow := hshort t ht hEt
      have h := (hE' t ht).2 κ hκ.le hκ₁ hκr
        (by rw [inv_one, one_pow, one_mul, mul_one]; exact hκd) hlow
      have hu (x : X) : ‖G [] t x‖ ≤ r := by
        have h₀ := (hlow [] (Nat.zero_le _) x).trans hκr
        rwa [mixedJet_nil] at h₀
      have hmass := hE.weightedWordSquare_le hL (l := m - 1) htI ⟨ht.1, ht.2.trans_le hb⟩ hu
      have hWm : K * W t ≤ K / m₀ / t * E t := by
        have h₃ : W t ≤ E t / (m₀ * t) := by
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact hmass
        calc
          _ ≤ K * (E t / (m₀ * t)) := mul_le_mul_of_nonneg_left h₃ hK
          _ = _ := by field_simp
      exact h.trans (add_le_add hWm le_rfl))
    ((hgrow.trans_lt hsE).trans_le (min_le_left _ _))
  have hEτ (t : ℝ) (ht : t ∈ Icc a b) : E t ≤ τ := (hbound t ht).trans (hgrow.trans hsE.le)
  refine ⟨fun t ht ↦ ?_, fun t ht p hp x ↦
    (hshort t ht ((hEτ t (Ioo_subset_Icc_self ht)).trans (min_le_left _ _)) p hp x).trans hκη⟩
  have hWt : W t ≤ η ^ 2 / (N + 1) :=
    le_of_mul_le_mul_left (((hWE t ht).trans (hEτ t ht)).trans (min_le_right _ _)) hc
  refine ⟨fun w ↦ toL2 (G w t), fun w hw ↦ hL.hasShiftedAcousticTangentialWord ht w (by omega), ?_⟩
  refine Real.sqrt_le_iff.mpr ⟨hη.le, ?_⟩
  have hword (w : List L) (hw : w ∈ graphWordsThrough L (m - 1)) :
      ‖toL2 (G w t)‖ ^ 2 ≤ η ^ 2 / (N + 1) := by
    have h := sq_mul_norm_word_sq_le_weightedWordSquare (θ := 1) (lam := 1) (tau := 1) (w₀ := 1)
      (l := m - 1) one_pos le_rfl one_pos one_pos zero_le_one
      (fun p _ ↦ by rw [mixedWordWeight_one_one, one_mul]) G a b t w
      (mem_graphWordsThrough.mp hw)
    rw [one_mul] at h
    exact h.trans hWt
  calc
    _ ≤ ∑ _w ∈ graphWordsThrough L (m - 1), η ^ 2 / (N + 1) := Finset.sum_le_sum hword
    _ = N * (η ^ 2 / (N + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ η ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [sq_nonneg η]

end NLW
