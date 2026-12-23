module

public import NLW.Acoustic.SeedInnerComparison
public import NLW.Acoustic.SeedInnerClose
public import NLW.Acoustic.OuterExactComparisonData
public import NLW.Acoustic.SeedFixedPointLow
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.OuterExactWords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inner part of the outer comparison for the actual histories

Sections 4.2, 6.1, 6.2 and 6.3. For an actual inward history, a layer on a logarithmic interval and
the seed with the layer potential of the same expansion, the comparison potential of the transition,
the graphs of (4.8) and the section `r = -M₁' log (1/ε)` satisfy `OuterExactInnerData`, under the
hypotheses of `exists_seedInner_innerData`. Among them are the signs and sizes `DampingBudget` in
the transition and for the seed, and the smallness of the words of the field in the ball for the
null heights above `seedFixedPointLow` and up to `1 + ε`. They are not proved here. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => Angles × ℝ × Space
local notation "Slow" => Angles × Space
local notation "MixedLetter" => AcousticMixedLetter

open SeedTaperAtlas

/-- A constant passes through the words. -/
private theorem word_const_mul (J c : ℝ) (F : Phys → ℝ) (w : List MixedLetter) :
    dampingAmbientWord J (fun z ↦ c * F z) w = fun z ↦ c * dampingAmbientWord J F w z := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    funext z
    change fderiv ℝ (dampingAmbientWord J (fun z ↦ c * F z) w) z (dampingVelocity J l z) = _
    rw [ih]
    change fderiv ℝ (c • dampingAmbientWord J F w) z _ = _
    rw [fderiv_const_smul_field]
    rfl

/-- The tangential words of a height which is read from `1 + ε² b` are at most one for small `ε`. -/
private theorem exists_height_word_le_one {ι K : Type*} (S : SeedTaperAtlas ι K) {M hi ε₀ : ℝ} (hM : 0 < M) (hhi : 0 < hi) (hε₀ : ε₀ < 1)
    {b : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hb : (S.layer M hi ε₀ hM hhi hε₀).Good b) (n : ℕ) :
    ∃ ε₁ > (0 : ℝ), ∀ i, (S.layer M hi ε₀ hM hhi hε₀).eps i ≤ ε₁ → ∀ (I : Set ℝ) (J : ℝ) (f : Phys → ℝ),
      (S.layer M hi ε₀ hM hhi hε₀).SeedInnerReading i I J
        (fun k q ↦ 1 + (S.layer M hi ε₀ hM hhi hε₀).eps ((S.layer M hi ε₀ hM hhi hε₀).base k) ^ 2 * b k q) f →
        ∀ r ∈ I, ∀ (θ : Angles) (y : UnitSphere) (w : List MixedLetter), OuterExactTangential w → 0 < w.length → w.length ≤ n →
          |dampingAmbientWord J f w (r, (θ, (y : Space)))| ≤ 1 := by
  let A := S.layer M hi ε₀ hM hhi hε₀
  have hεb : A.Good fun k q ↦ A.eps (A.base k) * b k q := (Good.eps A).mul hb
  have h₁ := (hεb.seedInnerControlled_eps_mul (𝓡 := univ))
  obtain ⟨ε₁, hε₁, h₂⟩ := h₁.2 n
  have hF : A.Good fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q := (Good.const A 1).add ((Good.eps_pow A 2).mul hb)
  refine ⟨ε₁, hε₁, fun i hi' I J f hf r hr θ y w hw hw₀ hwn ↦ ?_⟩
  obtain ⟨k, hk, q, hq, -, hword⟩ := hf.exists_word_eq hF hr θ y
  have h₃ := h₂ k (by rw [hk]; exact hi') q hq (mem_univ _) w hwn
  -- The weight of a tangential word is one.
  have hω : ∀ w : List MixedLetter, OuterExactTangential w → mixedWordWeight 1 (A.eps (A.base k)) w = 1 := by
    intro w
    induction w with
    | nil => exact fun _ ↦ rfl
    | cons l w ih =>
      intro h
      obtain ⟨l', rfl⟩ := h l (List.mem_cons_self)
      exact (one_mul _).trans (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
  rw [hω w hw, one_mul] at h₃
  have h₄ := seedInnerWord_add (Good.const A 1) h₁.1 w k hq
  have h₅ : (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * b k q) = fun k q ↦ (1 : ℝ) + A.eps (A.base k) * (A.eps (A.base k) * b k q) :=
    funext fun k ↦ funext fun q ↦ by ring
  rw [hword w, h₅, h₄]
  beta_reduce
  rw [seedInnerWord_const 1 (List.ne_nil_of_length_pos hw₀), zero_add]
  exact h₃

/-- The inner part of the outer comparison, `exists_seedInner_innerData`, with one more conclusion
on the height, under the same hypotheses: over the sphere and for `left + 5 / 2 < r < hi - 5 / 2`
the nonempty tangential words of the height in the parameter `r`, of length at most `4 m + 20`, are
at most one. -/
theorem exists_seedInner_innerData_words {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ)
    {N : ℕ} (hN₁ : 1 ≤ N) (m : ℕ) : ∃ q₀ : ℕ, ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∀ {hi : ℝ}, 3 < hi →
      ∃ C₁ ≥ (0 : ℝ), ∃ Cr ≥ (0 : ℝ), ∃ μ₁ > (0 : ℝ), μ₁ ≤ 1 / 4 ∧ ∀ q ≥ q₀, ∀ {M₁ M₁' : ℝ}, 0 < M₁ → M₁ < M₁' → ∀ (C₀ : ℝ) (N₁ N₃ : ℕ),
      ∀ {Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀),
        0 < seedTaperEll N Λ aStar → ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential →
        T.outgoing = H.family.outgoing → T.SeedInnerBounds B c → ∀ {m' : ℕ}, N₁ + 2 * (2 * m + 8 - 1) + 5 ≤ m' →
        OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' → ∀ {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
        (hs : T.Small M hi ε₀ hM hhi hε₀), 0 < ε₀ → M₁' < M →
        ∀ {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
        (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {J' : ℕ}, 1 ≤ J' → m' ≤ J' + 2 →
      let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
      (∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k, hs.coeff.res w k q = A.eps (A.base k) ^ J' * G k q) →
      ∃ e : {u : H.Index // H.family.atlas.eps u ≤ ε₀} → Phys → ℝ,
        (∀ i, ContDiff ℝ ∞ (e i) ∧ AcousticPhysicalPeriodic (e i)) ∧
        (∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ r ∈ Ioo (A.left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
          |e i (i.1.eps ^ 2 * r, θ, (y : Space))| ≤ (i.1.eps)⁻¹ ∧
            |i.1.eps ^ 2 * fderiv ℝ (e i) (i.1.eps ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0)| ≤ (i.1.eps)⁻¹) ∧
        ∀ {η : ℝ} (hη : 0 < η), ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ}, SeedTaperHistory.OuterExactQuietLink T i.1 Hs →
          ∀ {J : ℝ}, i.1.eps * J = i.1.radius → ∀ {height : Phys → ℝ}, ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
          (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
          (∀ r ∈ Ioo (A.left i + 5 / 2) (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
            outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs (e i)
              (i.1.eps ^ 2 * r, θ, (y : Space))) →
          (∀ r ∈ Ioo (A.left i + 5 / 2) (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere) (v : List MixedLetter),
            OuterExactTangential v → 0 < v.length → v.length ≤ 4 * m + 20 →
              |dampingAmbientWord J (outerExactTransitionHeight i.1.eps height) v (r, (θ, (y : Space)))| ≤ 1) ∧
          ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Even g → (∀ x ≠ 0, HasDerivAt (deriv g) (radialField i.1.alpha x (deriv g x)) x) →
          g (radialXi i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) 1) = radialXi i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) 1 →
          ∀ {R : Slow → ℝ} {R₀ R₁ gap low₁ K cb Cb Ab : ℝ}, 0 ≤ R₀ → R₀ ≤ R₁ → R₁ ≤ hi - 3 → i.1.eps ^ q ≤ gap →
          let L := i.1.eps ^ 2 * seedTaperEll N Λ aStar
          let a := -(M₁' * Real.log (1 / i.1.eps))
          let S := H.seedInnerSeed hs hw M₁ i.1 g R
          let ref := H.seedInnerReference hs hw i
          (field : ∀ κ : ℝ, seedFixedPointLow M₁ C₀ i.1.eps < κ → κ ≤ 1 + i.1.eps → i.1.alpha * L * κ < 1 → ∀ (θ : Angles) (y : UnitSphere),
            let x : Phys := (κ, (θ, (y : Space)))
            ContDiffAt ℝ (4 * m + 20 : ℕ) (fun z : Phys ↦ R (dampingBallMap i.1.alpha L z)) x ∧
              ∀ v : List MixedLetter, v.length ≤ 4 * m + 20 →
                |dampingAmbientWord J (fun z : Phys ↦ R (dampingBallMap i.1.alpha L z)) v x| ≤ i.1.eps ^ N₃) →
          (transition : ∀ t ∈ Ioc (i.1.eps ^ 2 * a) (i.1.eps ^ 2 * R₀), ∀ (θ : Angles) (y : UnitSphere),
            -(1 / 4) ≤ height (t, θ, (y : Space)) →
              DampingBudget i.1.eps i.1.alpha L cb Cb Ab gap (outerGlobalClock N) ref θ (height (t, θ, (y : Space))) y) →
          (seed : ∀ θ : Angles, ∀ κ ∈ Ioc low₁ K, ∀ y : UnitSphere,
            DampingBudget i.1.eps i.1.alpha L cb Cb Ab (gap / 2) (outerGlobalClock N) (dampingSeedPhase S) θ κ y) →
          OuterExactInnerData pole ρ m q N₁ N₃ C₁ μ₁ M₁' R₀ R₁ 1 i.1.eps i.1.alpha L K cb Cb Ab J (outerGlobalClock N) S height ref a low₁
            gap μ₁ μ₁ Cr := by
  obtain ⟨p₀, hcomp⟩ := exists_seedInner_comparison hnet hN₁ (2 * (2 * m + 8 - 1))
  refine ⟨p₀ + 1, fun B c hc hi hhi₃ ↦ ?_⟩
  obtain ⟨C₁, hC₁, Cr, hCr, μ₁, hμ, hμ₁, hcomp⟩ := hcomp B hc hi
  refine ⟨C₁, hC₁, Cr, hCr, μ₁, hμ, hμ₁, fun q hq M₁ M₁' hM₁ hM₁' C₀ N₁ N₃ ↦ ?_⟩
  intro Λ hN hΛ aStar d₀ r₀ H hℓ T hT hTo hB m' hm' hin M ε₀ hM hhi hε₀ hs hpos hMM w hw J' hJ'₁ hJ' A hres
  obtain ⟨d, hd, e, hes, heb, hcomp⟩ := hcomp q (by omega) N₁ H hℓ hT hTo hB hm' hin hs hw hJ'₁ hJ' hres
  refine ⟨e, hes, heb, fun {η} hη ↦ ?_⟩
  obtain ⟨e₁, he₁, hcomp⟩ := hcomp hη
  obtain ⟨e₂, he₂, hclose⟩ := H.exists_seedInner_seed_word hs hw hT hℓ hhi₃ hpos hM₁
  obtain ⟨e₃, he₃, hheight⟩ := exists_height_word_le_one H.family.atlas hM hhi hε₀ (hd.shift_good hs.rise_good) (4 * m + 20)
  -- The size of the graphs.
  obtain ⟨X, hX, hprof⟩ := T.exists_profile_bound
  let Y := 2 * X + |T.shift| + 3 + |C₀|
  have hY : 0 < Y := by positivity
  -- The logarithm exceeds a given number.
  let l := 2 / (M - M₁') + (2 + Y) / (M₁' - M₁) + 1
  have hl : 0 < l := by
    have h₁ : 0 < M - M₁' := sub_pos.mpr hMM
    have h₂ : 0 < M₁' - M₁ := sub_pos.mpr hM₁'
    positivity
  refine ⟨min (min e₁ e₂) (min e₃ (min (Real.exp (-l)) (min (min μ₁ (1 / (seedTaperEll N Λ aStar + 1))) (1 / (Cr + 1))))),
    by positivity, ?_⟩
  intro i hi' Hs hlink J hJ height hh hhp hrate heq
  have k₁ := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k₂ := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k₀ := hi'.trans (min_le_right _ _)
  have k₃ := k₀.trans (min_le_left _ _)
  have k₄ := k₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k₅ := k₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have k₇ := k₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have k₆ := k₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hread, hcomp⟩ := hcomp i k₁ hlink hJ hh hhp hrate heq
  refine ⟨fun r hr θ y v hv hv₀ hvn ↦ hheight i k₃ _ J _ hread r hr θ y v hv hv₀ hvn, ?_⟩
  intro g hg hge hode hg₁ R R₀ R₁ gap low₁ K cb Cb Ab hR₀ hR₁ hR₁' hgap L a S ref field transition seed
  have hε : 0 < i.1.eps := i.1.eps_pos
  have hε₁ : i.1.eps ≤ 1 := A.eps_le_one i
  have hlog : l ≤ Real.log (i.1.eps)⁻¹ := by
    rw [Real.log_inv]
    have := Real.log_le_log hε k₄
    rw [Real.log_exp] at this
    linarith only [this]
  have hlog₀ : 0 < Real.log (i.1.eps)⁻¹ := hl.trans_le hlog
  have hM₁₀ : 0 < M₁' := hM₁.trans hM₁'
  -- The position of the first graph.
  have ha : a = -(M₁' * Real.log (i.1.eps)⁻¹) := by
    change -(M₁' * Real.log (1 / i.1.eps)) = _
    rw [one_div]
  have hleft : A.left i = -M * Real.log (i.1.eps)⁻¹ - 1 := rfl
  have hd₁ : 2 < (M - M₁') * Real.log (i.1.eps)⁻¹ := by
    have h₁ : 0 < M - M₁' := sub_pos.mpr hMM
    have h₂ : 2 / (M - M₁') < Real.log (i.1.eps)⁻¹ := by
      refine lt_of_lt_of_le ?_ hlog
      have : 0 < (2 + Y) / (M₁' - M₁) := div_pos (by positivity) (sub_pos.mpr hM₁')
      change _ < 2 / (M - M₁') + (2 + Y) / (M₁' - M₁) + 1
      linarith only [this]
    rwa [div_lt_iff₀' h₁] at h₂
  have hd₂ : 2 + Y ≤ (M₁' - M₁) * Real.log (i.1.eps)⁻¹ := by
    have h₁ : 0 < M₁' - M₁ := sub_pos.mpr hM₁'
    have h₂ : (2 + Y) / (M₁' - M₁) ≤ Real.log (i.1.eps)⁻¹ := by
      refine le_trans ?_ hlog
      have : 0 < 2 / (M - M₁') := div_pos two_pos (sub_pos.mpr hMM)
      change _ ≤ 2 / (M - M₁') + (2 + Y) / (M₁' - M₁) + 1
      linarith only [this]
    rwa [div_le_iff₀' h₁] at h₂
  have ha₀ : a < 0 := by
    rw [ha]
    exact neg_neg_of_pos (mul_pos hM₁₀ hlog₀)
  have ha₁ : A.left i + 3 < a := by
    rw [ha, hleft]
    linarith only [hd₁]
  have hq₁ : i.1.eps ^ q ≤ i.1.eps := pow_le_of_le_one hε.le hε₁ (by omega)
  have haI : a ∈ Ioo (A.left i + 5 / 2) (hi - 5 / 2) := ⟨by linarith only [ha₁], by linarith only [ha₀, hhi₃]⟩
  have hR₀I : R₀ ∈ Ioo (A.left i + 5 / 2) (hi - 5 / 2) := ⟨by linarith only [ha₁, ha₀, hR₀], by linarith only [hR₁, hR₁']⟩
  refine ⟨hJ.symm, le_rfl, ha₀.le.trans (hR₀.trans hR₁), hq₁.trans k₅, hgap, hcomp a R₁ haI.1 (by linarith only [hR₁']),
    hq₁.trans k₅, hCr, ?_, fun r hr θ y v hv hv₀ hvn ↦ ?_, fun θ y v hv ↦ ?_, transition, seed⟩
  · rw [← one_div, le_div_iff₀ (pow_pos hε q)]
    have h₁ : i.1.eps * (Cr + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp k₆
    have h₂ : Cr * i.1.eps ^ q ≤ Cr * i.1.eps := mul_le_mul_of_nonneg_left hq₁ hCr
    linarith only [h₁, h₂, hε]
  · have hrI : r ∈ Ioo (A.left i + 5 / 2) (hi - 5 / 2) := by
      rcases hr with rfl | rfl
      · exact haI
      · exact hR₀I
    exact hheight i k₃ _ J _ hread r hrI θ y v hv hv₀ hvn
  · -- The first graph.
    have hy₁ := mem_sphere_zero_iff_norm.mp y.2
    obtain ⟨k, hk, hz⟩ := exists_mem_seedInnerDom (A := A) i haI θ (norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero))
    obtain ⟨Q, -, hQ, hQa, hch⟩ := H.seedInner_graph_point hs hd hread hk hz hy₁
    have hQa' := abs_le.mp hQa
    -- The height of the first graph.
    let κ := height (i.1.eps ^ 2 * a, θ, (y : Space))
    have hκ : κ = 1 + A.eps (A.base k) ^ 2 * T.rise ε₀ k Q := congrArg (fun p : Lift ↦ p.1.1) hch
    rw [hk] at hκ
    have hrise : -Q.1.1 - (2 * X + |T.shift|) ≤ T.rise ε₀ k Q := by
      have h₁ := (hprof k.1 ((SeedTaperTraces.outArg H.family.atlas k Q, Q.1.2), Q.2) ⟨⟨hs.outArg_mem k Q hQ, hQ.1.2⟩, mem_univ _⟩).1
      have h₂ := (hprof k.1 ((0, Q.1.2), Q.2) (SeedTaperTraces.trace_mem_dom T hQ)).2.1
      have h₃ : |k.1.1.eps * T.correction k.1 ((0, Q.1.2), Q.2)| ≤ X := by
        rw [abs_mul, abs_of_pos k.1.1.eps_pos]
        exact (mul_le_of_le_one_left (abs_nonneg _) (A.eps_le_one (A.base k))).trans h₂
      change _ ≤ -Q.1.1 + T.outgoing k.1 ((SeedTaperTraces.outArg H.family.atlas k Q, Q.1.2), Q.2) + T.shift +
        k.1.1.eps * T.correction k.1 ((0, Q.1.2), Q.2)
      linarith only [(abs_le.mp h₁).1, (abs_le.mp h₃).1, neg_abs_le T.shift]
    have hlow : seedFixedPointLow M₁ C₀ i.1.eps < κ := by
      rw [hκ, seedFixedPointLow]
      refine add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left ?_ (pow_pos hε 2))
      refine lt_of_lt_of_le ?_ hrise
      have h₁ : a = -(M₁' * Real.log (i.1.eps)⁻¹) := ha
      have h₂ : 2 + (2 * X + |T.shift| + 3 + |C₀|) ≤ (M₁' - M₁) * Real.log (i.1.eps)⁻¹ := hd₂
      linarith only [h₁, h₂, hQa'.2, le_abs_self C₀]
    have hup : κ ≤ 1 + i.1.eps := by
      have h₁ := H.abs_seedInner_height_sub_one_le hs hQ
      have h₂ : hs.graph.height k Q = κ := (congrArg (fun p : Lift ↦ p.1.1) hch).symm
      rw [h₂, hk] at h₁
      have h₃ : κ - 1 ≤ i.1.eps := (abs_le.mp h₁).2
      linarith only [h₃]
    have hαL : i.1.alpha * L * κ < 1 := by
      have hα := (H.scales i.1).alpha_pos
      have hα₁ := (H.scales i.1).alpha_lt
      have h₁ : i.1.eps * (seedTaperEll N Λ aStar + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp k₇
      have hL₀ : 0 < L := mul_pos (pow_pos hε 2) hℓ
      have hL₁ : L ≤ 1 := by
        have h₂ : L ≤ i.1.eps * seedTaperEll N Λ aStar := by
          change i.1.eps ^ 2 * _ ≤ _
          refine mul_le_mul_of_nonneg_right ?_ hℓ.le
          exact pow_le_of_le_one hε.le hε₁ two_ne_zero
        linarith only [h₁, h₂, hε]
      have h₃ : i.1.alpha * L < 1 / 2 := (mul_le_of_le_one_right hα.le hL₁).trans_lt hα₁
      have h₄ : κ ≤ 2 := by linarith only [hup, hε₁]
      calc i.1.alpha * L * κ ≤ i.1.alpha * L * 2 := mul_le_mul_of_nonneg_left h₄ (mul_pos hα hL₀).le
        _ < 1 := by linarith only [h₃]
    obtain ⟨hf, hfw⟩ := field κ hlow hup hαL θ y
    have h₁ := hclose i k₂ hg hge hode hg₁ R (4 * m + 20) J k hk Q hQ (by linarith only [hQa'.1, ha₁]) (by linarith only [hQa'.2, ha₀, hhi₃])
      (by
        have : a ≤ -M₁ * Real.log (i.1.eps)⁻¹ - 2 := by
          rw [ha]
          linarith only [hd₂, hY]
        linarith only [hQa'.2, this]) (height (i.1.eps ^ 2 * a, θ, (y : Space)), (θ, (y : Space))) ⟨mem_univ _, hz.2⟩ hy₁ hch hf v hv
    refine (congrArg (‖·‖) h₁).trans_le ?_
    have h₂ : dampingAmbientWord J (fun z : Phys ↦ i.1.eps / 2 * R (dampingBallMap i.1.alpha L z)) v
        (height (i.1.eps ^ 2 * a, θ, (y : Space)), (θ, (y : Space))) = i.1.eps / 2 *
          dampingAmbientWord J (fun z : Phys ↦ R (dampingBallMap i.1.alpha L z)) v
            (height (i.1.eps ^ 2 * a, θ, (y : Space)), (θ, (y : Space))) := congrFun (word_const_mul J (i.1.eps / 2) _ v) _
    rw [h₂, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
    have h₃ := hfw v hv
    have h₄ : i.1.eps / 2 ≤ 1 := by linarith only [hε₁]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₄).trans h₃

/-- Proposition 4.3, and Sections 6.1, 6.2 and 6.3: the inner part of the outer comparison for the
actual objects. Order of the choices: the net of caps, `N` and the order `m`; the least exponent
`q₀`; the bounds `B`, `c > 0` of the traces and the right end `hi > 3` of the logarithmic interval;
the constants `C₁`, `Cr` and the lower bound `μ₁`; the exponent `q ≥ q₀`; the positions `0 < M₁ <
M₁'` of the interior taper of the layer and of the first graph; a constant `C₀` and the accuracies
`N₁` and `N₃`. Then follow a history `H` with `L₀ > 0`, its traces `T` with the bounds `B`, `c` and
an inward residual of order `m' ≥ N₁ + 2 (2 m + 7) + 5`; a logarithmic interval of length `M > M₁'`
on which the moving graphs satisfy `Small`; and an expansion `w` with residual of order `J' ≥ m' -
2`, `J' ≥ 1`. This gives the corrections `e` of the graphs; and for every extension `η` of the
outgoing profile a threshold for `ε`, uniform in the odd exponent.

The corrections `e` and `ε² ∂_s e` are at most `ε⁻¹` over the sphere for `left + 1 < r < hi - 1` and
small `ε`.

Below the threshold let `ε J` be the radius of the sphere, let `Hs` be linked to the correction of
the traces by `OuterExactQuietLink`, and let the height be smooth and periodic with nonzero rate,
and over the sphere for `left + 5 / 2 < r < hi - 5 / 2` equal to the graph height with the
correction `e`. Then `OuterExactInnerData` holds on `[-M₁' log (1/ε), R₁]` for
`0 ≤ R₀ ≤ R₁ ≤ hi - 3`, with the height bound one, for the seed with the layer potential of `w`, a
normalized radial background `g` and a field `R` in the ball, under the following hypotheses:

* `field`: over the sphere, for null heights `κ` with `low < κ ≤ 1 + ε` and `α L κ < 1`, where
  `low = seedFixedPointLow M₁ C₀ ε`, the field is of class `C^(4 m + 20)` in the variables of the
  section, and its words through this order are at most `ε^N₃`. The number `C₀` is fixed before
  `N₁`;
* `transition` and `seed`: the bounds `DampingBudget` of the comparison potential on the graphs
  `s ≤ ε² R₀` with the gap `gap ≥ ε^q`, and of the seed for `low₁ < κ ≤ K` with half of this gap. -/
theorem exists_seedInner_innerData {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ)
    {N : ℕ} (hN₁ : 1 ≤ N) (m : ℕ) : ∃ q₀ : ℕ, ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∀ {hi : ℝ}, 3 < hi →
      ∃ C₁ ≥ (0 : ℝ), ∃ Cr ≥ (0 : ℝ), ∃ μ₁ > (0 : ℝ), μ₁ ≤ 1 / 4 ∧ ∀ q ≥ q₀, ∀ {M₁ M₁' : ℝ}, 0 < M₁ → M₁ < M₁' → ∀ (C₀ : ℝ) (N₁ N₃ : ℕ),
      ∀ {Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀),
        0 < seedTaperEll N Λ aStar → ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential →
        T.outgoing = H.family.outgoing → T.SeedInnerBounds B c → ∀ {m' : ℕ}, N₁ + 2 * (2 * m + 8 - 1) + 5 ≤ m' →
        OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' → ∀ {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
        (hs : T.Small M hi ε₀ hM hhi hε₀), 0 < ε₀ → M₁' < M →
        ∀ {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
        (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {J' : ℕ}, 1 ≤ J' → m' ≤ J' + 2 →
      let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
      (∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k, hs.coeff.res w k q = A.eps (A.base k) ^ J' * G k q) →
      ∃ e : {u : H.Index // H.family.atlas.eps u ≤ ε₀} → Phys → ℝ,
        (∀ i, ContDiff ℝ ∞ (e i) ∧ AcousticPhysicalPeriodic (e i)) ∧
        (∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ r ∈ Ioo (A.left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
          |e i (i.1.eps ^ 2 * r, θ, (y : Space))| ≤ (i.1.eps)⁻¹ ∧
            |i.1.eps ^ 2 * fderiv ℝ (e i) (i.1.eps ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0)| ≤ (i.1.eps)⁻¹) ∧
        ∀ {η : ℝ} (hη : 0 < η), ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ}, SeedTaperHistory.OuterExactQuietLink T i.1 Hs →
          ∀ {J : ℝ}, i.1.eps * J = i.1.radius → ∀ {height : Phys → ℝ}, ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
          (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
          (∀ r ∈ Ioo (A.left i + 5 / 2) (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
            outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs (e i)
              (i.1.eps ^ 2 * r, θ, (y : Space))) →
          ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Even g → (∀ x ≠ 0, HasDerivAt (deriv g) (radialField i.1.alpha x (deriv g x)) x) →
          g (radialXi i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) 1) = radialXi i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) 1 →
          ∀ {R : Slow → ℝ} {R₀ R₁ gap low₁ K cb Cb Ab : ℝ}, 0 ≤ R₀ → R₀ ≤ R₁ → R₁ ≤ hi - 3 → i.1.eps ^ q ≤ gap →
          let L := i.1.eps ^ 2 * seedTaperEll N Λ aStar
          let a := -(M₁' * Real.log (1 / i.1.eps))
          let S := H.seedInnerSeed hs hw M₁ i.1 g R
          let ref := H.seedInnerReference hs hw i
          (field : ∀ κ : ℝ, seedFixedPointLow M₁ C₀ i.1.eps < κ → κ ≤ 1 + i.1.eps → i.1.alpha * L * κ < 1 → ∀ (θ : Angles) (y : UnitSphere),
            let x : Phys := (κ, (θ, (y : Space)))
            ContDiffAt ℝ (4 * m + 20 : ℕ) (fun z : Phys ↦ R (dampingBallMap i.1.alpha L z)) x ∧
              ∀ v : List MixedLetter, v.length ≤ 4 * m + 20 →
                |dampingAmbientWord J (fun z : Phys ↦ R (dampingBallMap i.1.alpha L z)) v x| ≤ i.1.eps ^ N₃) →
          (transition : ∀ t ∈ Ioc (i.1.eps ^ 2 * a) (i.1.eps ^ 2 * R₀), ∀ (θ : Angles) (y : UnitSphere),
            -(1 / 4) ≤ height (t, θ, (y : Space)) →
              DampingBudget i.1.eps i.1.alpha L cb Cb Ab gap (outerGlobalClock N) ref θ (height (t, θ, (y : Space))) y) →
          (seed : ∀ θ : Angles, ∀ κ ∈ Ioc low₁ K, ∀ y : UnitSphere,
            DampingBudget i.1.eps i.1.alpha L cb Cb Ab (gap / 2) (outerGlobalClock N) (dampingSeedPhase S) θ κ y) →
          OuterExactInnerData pole ρ m q N₁ N₃ C₁ μ₁ M₁' R₀ R₁ 1 i.1.eps i.1.alpha L K cb Cb Ab J (outerGlobalClock N) S height ref a low₁
            gap μ₁ μ₁ Cr := by
  obtain ⟨q₀, h⟩ := exists_seedInner_innerData_words hnet hN₁ m
  refine ⟨q₀, fun B c hc hi hhi₃ ↦ ?_⟩
  obtain ⟨C₁, hC₁, Cr, hCr, μ₁, hμ, hμ₁, h⟩ := h B hc hhi₃
  refine ⟨C₁, hC₁, Cr, hCr, μ₁, hμ, hμ₁, fun q hq M₁ M₁' hM₁ hM₁' C₀ N₁ N₃ ↦ ?_⟩
  intro Λ hN hΛ aStar d₀ r₀ H hℓ T hT hTo hB m' hm' hin M ε₀ hM hhi hε₀ hs hpos hMM w hw J' hJ'₁ hJ' A hres
  obtain ⟨e, hes, heb, h⟩ := h q hq hM₁ hM₁' C₀ N₁ N₃ H hℓ hT hTo hB hm' hin hs hpos hMM hw hJ'₁ hJ' hres
  refine ⟨e, hes, heb, fun {η} hη ↦ ?_⟩
  obtain ⟨ε₁, hε₁, h⟩ := h hη
  exact ⟨ε₁, hε₁, fun i hi' Hs hlink J hJ height hh hhp hrate heq ↦ (h i hi' hlink hJ hh hhp hrate heq).2⟩

end NLW
