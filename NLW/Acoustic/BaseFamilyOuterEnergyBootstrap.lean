module

public import NLW.Acoustic.BaseFamilyOuterEnergyContinuity
public import NLW.Acoustic.BaseFamilyOuterPatches

/-! # Outgoing continuation from word prefix inequalities

Section 4.4, (4.31) and (4.26). The unknowns are normalized by a scale `η`. The theorems are not to
be used with `η = ε^B₀` against an approximate reference: the tube radius contains `√(4πJ²)` and the
generator radius `J` is exponentially large in `1/ε`. They are for use at fixed parameters (the
limit `δ → 0` in Corollary 6.4), with the exact undamped solution as reference and `η` chosen small
after `J`. The energy observables are the normalized word norms `‖d t w‖ / η`, so that only the
prefix improvement and the initial bound remain. The prefix hypothesis may use a uniform bound at
the top order `m`, which every competing evolution of the continuation theorem has.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Matrix Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "WordL2" => L2Array (Fin 6) outerTransverseMeasure

/-- Section 4.4, (4.26): on every prefix `[ε² R₀, b]`, for every local evolution with margin `c / 4`
and uniformly bounded words through order `m`, the bootstrap bound `‖d s w‖ ≤ η · cap(s)` through
order `m - 1` on `[ε² R₀, t]` improves at `t` to the bound of (4.31). The constant `C` multiplies
the normalized quantities and is independent of `ε`. -/
@[expose] def BaseFamilyOuterWordPrefixEstimate
    (j : ℕ) (C ε R₀ : ℝ) (hε : 0 < ε) (m : ℕ) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (g : C(X, Vec)) (c η : ℝ) : Prop :=
  ∀ b : ℝ, ε ^ 2 * R₀ < b → b ≤ 3 / 2 →
    ∀ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
    FiniteAcousticLocalEvolution .outgoing hε.ne' α ℓ δ γ J Ω B (ε ^ 2 * R₀) b (c / 4)
      (m - 5) g G V →
    ∀ (S : ℝ), (∀ t ∈ Icc (ε ^ 2 * R₀) b,
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) S) →
    ∀ (d : ℝ → List Letter → WordL2),
      (∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ w, w.length ≤ m →
        HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (d t w)) →
      ∀ t ∈ Ioc (ε ^ 2 * R₀) b,
        (∀ s ∈ Icc (ε ^ 2 * R₀) t, ∀ w : List Letter, w.length ≤ m - 1 →
          ‖d s w‖ ≤ η * outgoingBootstrapCap j ε R₀ s) →
        ∀ w : List Letter, w.length ≤ m - 1 →
          ‖d t w‖ ≤ η * (C * (1 + Real.log R₀) ^ (j + 2) *
              outgoingBootstrapLog ε R₀ t ^ ((j + 1) ^ 2) +
            outgoingBootstrapRemainder j C ε R₀ t)

/-- The tube radius at `3/2` for the word observables at scale `η`. -/
@[expose] def baseFamilyOuterWordTubeRadius (m j : ℕ) (ε R₀ J η : ℝ) : ℝ :=
  baseFamilyOuterTubeRadius (graphWordsThrough Letter (m - 1)) (Fin 0)
    j ε R₀ J η

/-- Section 4.4, continuation of the outgoing solution to `3/2`, from the word prefix inequalities
and the initial word bound `η · C (1 + log R₀)`. The thresholds depend only on `j` and `C`.

This is a conditional theorem for use at fixed parameters (the limit `δ → 0` in Corollary 6.4): the
tube radius contains `√(4πJ²)` and the generator radius `J` is exponentially large in `1/ε`, so the
scale `η` has to be chosen small after `J`, with the exact undamped solution as reference. It does
not treat differences of size `ε ^ B` against an approximate reference. -/
theorem exists_finiteAcousticNonlinearEvolution_of_wordPrefix
    (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Rmin ≥ (1 : ℝ), ∃ εmax > (0 : ℝ),
    ∀ {R₀ ε : ℝ}, Rmin ≤ R₀ → (hε : 0 < ε) → ε < εmax → ε ^ 2 * R₀ < 3 / 2 →
    ∀ (m : ℕ), 12 ≤ m → ∀ (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ), 4 ≤ J →
    ∀ (B : ℝ → C(X, FiniteAcousticBackground))
      (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
    (∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z))) →
    ∀ (g : C(X, Vec)) {Q : ℝ}, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q →
    ∀ {c η : ℝ}, 0 < c → 0 < η →
    ∀ {K : Set FiniteAcousticPoint}, IsCompact K →
    K ⊆ finiteAcousticPointDomain .outgoing ε α ℓ γ →
    (∀ x, (B (ε ^ 2 * R₀) x, g x) ∈ K) →
    (∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ p).1 *ᵥ z)) →
    (∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (x : X) (u : Vec),
      ‖u‖ ≤ baseFamilyOuterWordTubeRadius m j ε R₀ J η → (B t x, u) ∈ K) →
    FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 g)
      (η * (C * (1 + Real.log R₀))) →
    BaseFamilyOuterWordPrefixEstimate j C ε R₀ hε m α ℓ δ γ J Ω B g c η →
    ∃ R : ℝ, ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution .outgoing hε.ne' α ℓ δ γ J Ω B (ε ^ 2 * R₀) (3 / 2) c
        (m - 5) g G V ∧
      ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2),
        FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R ∧
        ∀ x, (B t x, G [] t x) ∈ K := by
  classical
  obtain ⟨Rmin, hRmin, εmax, hεmax, hsmall⟩ := outgoing_twoLevel_budget_threshold j C hC
  refine ⟨Rmin, hRmin, εmax, hεmax, ?_⟩
  intro R₀ ε hR hε hεs haD m hm α ℓ δ γ J Ω hJ B F hF hB g Q hg c η hc hη K hK hKU hi hM
    hTube hinit hEst
  set a := ε ^ 2 * R₀ with ha_def
  set W := graphWordsThrough Letter (m - 1) with hW
  set cap := outgoingBootstrapCap j ε R₀ with hcap_def
  have hR1 := hRmin.trans hR
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR1)
  have hlog (t : ℝ) (ht : a ≤ t) : 1 ≤ outgoingBootstrapLog ε R₀ t :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr ht))
  have hcap0 (s : ℝ) (hs : a ≤ s) : 0 ≤ cap s :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hR1) _)
      (pow_nonneg (zero_le_one.trans (hlog s hs)) _)
  have hcap (s : ℝ) (hs : s ∈ Icc a (3 / 2)) : cap s ≤ cap (3 / 2) := by
    have hlog' := Real.log_le_log (div_pos (ha.trans_le hs.1) ha)
      (div_le_div_of_nonneg_right hs.2 ha.le)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hlog s hs.1))
      (add_le_add_right hlog' 1) _) (Real.rpow_nonneg (zero_le_one.trans hR1) _)
  set L := η * (W.card : ℝ) * cap (3 / 2) with hL_def
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hη.le (Nat.cast_nonneg _)) (hcap0 _ haD.le)
  have hrad : baseFamilyOuterWordTubeRadius m j ε R₀ J η = 536 * √(4 * Real.pi * J ^ 2) * L := by
    simp only [baseFamilyOuterWordTubeRadius, baseFamilyOuterTubeRadius, Fintype.card_coe,
      Fintype.card_fin, Nat.cast_zero, add_zero, hL_def, hW, hcap_def]
  apply exists_finiteAcousticNonlinearEvolution_of_lowerWordBound m hm .outgoing hε.ne'
    α ℓ δ γ Ω hJ B F hF hB haD g hg hc hL hK hKU hi hM
  intro b hab hbD G V he hwords
  obtain ⟨S, hS⟩ := hwords
  let d (t : ℝ) : List Letter → WordL2 := if ht : t ∈ Icc a b then (hS t ht).choose else 0
  have hd (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length ≤ m) :
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (d t w) := by
    unfold d
    rw [dite_eq_left ht]
    exact (hS t ht).choose_spec.1 w hw
  have hlen (w : W) : w.val.length ≤ m - 1 := mem_graphWordsThrough.mp w.property
  have hstate : ContinuousOn (fun t ↦ shiftedAcousticArrayToL2 (G [] t)) (Icc a b) :=
    shiftedAcousticArrayToL2.continuous.comp_continuousOn (he.2.2.1 [] (Nat.zero_le _))
  have hcont (w : W) : ContinuousOn (fun t ↦ ‖d t w.val‖ / η) (Icc a b) := by
    refine (ContinuousOn.norm ?_).div_const η
    exact continuousOn_shiftedAcousticWord_of_norm_le (J := J) (S := S) (m := m) hstate hd
      (fun t ht w hw ↦ (hS t ht).norm_le hw (hd t ht w hw)) w.val
      (by have := hlen w; omega)
  have hrem (t : ℝ) (ht : a ≤ t) : 0 ≤ outgoingBootstrapRemainder j C ε R₀ t := by
    have := zero_le_one.trans (hlog t ht)
    unfold outgoingBootstrapRemainder
    positivity
  have hstart (w : W) : ‖d a w.val‖ / η < cap a := by
    have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hw : w.val.length ≤ m := (hlen w).trans (Nat.sub_le _ _)
    have hda := hd a haI w.val hw
    rw [he.1] at hda
    have h₁ : ‖d a w.val‖ / η ≤ C * (1 + Real.log R₀) :=
      (div_le_iff₀' hη).mpr (hinit.norm_le (hlen w) hda)
    have h₂ := hsmall hR hε hεs le_rfl haD.le (n := 1) (d := 0) (by omega) (by omega)
    rw [pow_one, pow_zero, mul_one] at h₂
    exact h₁.trans_lt ((le_add_of_nonneg_right (hrem a le_rfl)).trans_lt h₂)
  have hXY := outgoing_twoLevel_continuity (κ := Fin 0) j hε hR1
    (fun (w : W) t ↦ ‖d t w.val‖ / η) (fun k ↦ k.elim0) hcont (fun k ↦ k.elim0) hstart
    (fun k ↦ k.elim0) (fun t ht hp ↦ by
      refine ⟨fun w ↦ ?_, fun k ↦ k.elim0⟩
      have htD := ht.2.trans hbD
      have hboot : ∀ s ∈ Icc a t, ∀ v : List Letter, v.length ≤ m - 1 → ‖d s v‖ ≤ η * cap s :=
        fun s hs v hv ↦
          (div_le_iff₀' hη).mp ((hp s hs).1 ⟨v, mem_graphWordsThrough.mpr hv⟩)
      have h₁ := hEst b hab hbD G V he S hS d hd t ht hboot w.val (hlen w)
      have h₂ := hsmall hR hε hεs ht.1.le htD (n := j + 2) (d := (j + 1) ^ 2) le_rfl
        ((Nat.pow_le_pow_left (by omega : j + 1 ≤ j + 3) 2).trans
          (Nat.le_mul_of_pos_left _ two_pos))
      exact ((div_le_iff₀' hη).mpr h₁).trans_lt h₂)
  intro t ht
  have htD : t ∈ Icc a (3 / 2) := ⟨ht.1, ht.2.trans hbD⟩
  have hbound (w : List Letter) (hw : w ∈ W) : ‖d t w‖ ≤ η * cap (3 / 2) := by
    have h := (hXY t ht).1 ⟨w, hw⟩
    exact (div_le_iff₀' hη).mp (h.le.trans (hcap t htD))
  have hnorm : FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L := by
    refine ⟨d t, fun w hw ↦ hd t ht w (hw.trans (Nat.sub_le _ _)), ?_⟩
    have hsum : √(∑ w ∈ W, ‖d t w‖ ^ 2) ≤ ∑ w ∈ W, ‖d t w‖ := by
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    refine hsum.trans ((Finset.sum_le_sum hbound).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hL_def]
    ring
  have hem := he.norm_word_le_of_finiteAcousticWordBound ht []
    (by simp; omega) (by simp; omega) hnorm hJ
  exact ⟨fun x ↦ hTube t htD x (G [] t x)
    (hrad ▸ ((G [] t).norm_coe_le_norm x).trans hem), hnorm⟩

end NLW
