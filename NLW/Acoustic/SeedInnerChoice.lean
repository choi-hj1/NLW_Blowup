module

public import NLW.Acoustic.SeedInnerFamilies
public import NLW.Acoustic.SeedInnerTime
public import NLW.Acoustic.SeedInnerCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar functions of the transition

Proposition 4.3. For the moving graphs read at the radius `r + ε² d`, the scalar families of the
transition are read by functions on the section which satisfy the bounds of `SeedInnerFunctions` at
all points over the sphere. The constant and the lower bound of the time coefficient depend on the
bounds of the traces at `κ = 1`, on the right end of the interval and on the order only. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint

universe u v

namespace SeedTaperTraces

open SeedTaperAtlas

/-- Proposition 4.3: the scalar functions of the transition. For the bounds `B` and `c > 0` of the
traces, the right end `hi` and the order `n` there is a constant `C₁` with the following property.
Let `T` have these bounds, let the moving graphs satisfy the smallness conditions, and let `w` be a
relative velocity with residual `O(ε^N)`, `N ≥ 1`, whose velocity is at least `1 / 4` for `ε ≤ t`.
There is a small change `d` of the radius, which vanishes for `r ≥ -1`, such that for every residual
`ε^m E` with `E` in the algebra and every `a < m` there is a threshold for `ε`, below which the
functions exist, on every open set of radii with `left + 5 / 4 ≤ r` and `left + 1 < r < hi - 1`. The
time coefficient is at least `2 μ`, for every `μ ≤ c / 4`, and the residual is of size `ε^a`. -/
theorem exists_seedInner_functions (B : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (hi : ℝ) (n : ℕ) :
    ∃ C₁ ≥ (0 : ℝ), ∀ {ι : Type u} {K : Type v} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M ε₀ : ℝ} {hM : 0 < M}
      {hhi : 0 < hi} {hε₀ : ε₀ < 1}, T.SeedInnerBounds B c → ∀ hs : T.Small M hi ε₀ hM hhi hε₀,
      ∀ (w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ) (N : ℕ) (t : ℝ),
      let A := S.layer M hi ε₀ hM hhi hε₀
      A.Good w → 1 ≤ N → (∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k, hs.coeff.res w k q = A.eps (A.base k) ^ N * G k q) →
      0 < t → (∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, 1 / 4 ≤ hs.graph.outerChartVel w k q) →
      ∃ d, A.SeedInnerSmall d ∧ (∀ k q, -1 ≤ q.1.1 → d k q = 0) ∧ ∀ E, A.Good E → ∀ m a : ℕ, a + 1 ≤ m →
        ∃ ε₁ > (0 : ℝ), ∀ i, A.eps i ≤ ε₁ → ∀ (I : Set ℝ) (J : ℝ), IsOpen I → I ⊆ Ioo (A.left i + 1) (A.hi - 1) →
          A.eps i * J = A.radius i → (∀ r ∈ I, A.left i + 5 / 4 ≤ r) →
          ∃ (fs fa fr fx : Phys → ℝ) (fb : Fin 3 → Phys → ℝ) (fw : Fin 4 → Phys → ℝ), ∀ μ ≤ c / 4, ∀ r ∈ I,
            ∀ (θ : Angles) (v : UnitSphere), A.SeedInnerFunctions i I J (A.seedInnerShift d (T.rise ε₀)) (hs.seedInnerSpeed d)
              (A.seedInnerShift d (hs.graph.outerChartVel w)) (A.seedInnerShift d (hs.seedInnerSlope w))
              (fun k q ↦ A.eps (A.base k) ^ m * A.seedInnerShift d E k q) n C₁ μ (A.eps i ^ a) fs fa fr fx fb fw
              (r, (θ, (v : Space))) := by
  obtain ⟨Ct, hCt, htime⟩ := exists_seedInner_time.{u, v} B hc hi n
  obtain ⟨Cr, hreact⟩ := exists_seedInner_reaction.{u, v} B hc hi
  let C₁ : ℝ := Ct + |Cr n| + |B (n + 1) + 1 + 1 + 1| + |B (n + 1) + 1 + 1| + |B (n + 1 + 1) + 1 + 1 + 1|
  have hle : Ct ≤ C₁ ∧ Cr n ≤ C₁ ∧ B (n + 1) + 1 + 1 + 1 ≤ C₁ ∧ B (n + 1) + 1 + 1 ≤ C₁ ∧
      |(1 / 2 : ℝ)| * (B (n + 1 + 1) + 1 + 1 + 1) ≤ C₁ := by
    have h₁ := le_abs_self (Cr n)
    have h₂ := le_abs_self (B (n + 1) + 1 + 1 + 1)
    have h₃ := le_abs_self (B (n + 1) + 1 + 1)
    have h₄ := le_abs_self (B (n + 1 + 1) + 1 + 1 + 1)
    have k₁ := abs_nonneg (Cr n)
    have k₂ := abs_nonneg (B (n + 1) + 1 + 1 + 1)
    have k₃ := abs_nonneg (B (n + 1) + 1 + 1)
    have k₄ := abs_nonneg (B (n + 1 + 1) + 1 + 1 + 1)
    have h₅ : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    simp only [C₁]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith only [k₁, k₂, k₃, k₄]
    · linarith only [h₁, hCt, k₂, k₃, k₄]
    · linarith only [h₂, hCt, k₁, k₃, k₄]
    · linarith only [h₃, hCt, k₁, k₂, k₄]
    · rw [h₅]
      linarith only [h₄, hCt, k₁, k₂, k₃, k₄]
  refine ⟨C₁, hCt.trans hle.1, ?_⟩
  intro ι K S T M ε₀ hM hhi hε₀ hT hs w N t A hw hN hres ht₀ ht
  obtain ⟨d, hd, hd₀, e₁, he₁, htime⟩ := htime hT hs w N t hw hN hres ht₀ ht
  obtain ⟨F, hF, hFe⟩ := hreact hT hs w d t hw hd ht₀ ht
  refine ⟨d, hd, hd₀, fun E hE m a ham ↦ ?_⟩
  -- The families with explicit bounds.
  have hS := hs.seedInnerSpeed_controlled hd hT
  have hR (j : Fin 3) := hs.seedInner_rot_controlled hd hT (j, j + 1)
  have hW (j : Fin 4) : A.SeedInnerControlled univ (fun n ↦ |(1 / 2 : ℝ)| * (B (n + 1 + 1) + 1 + 1 + 1))
      (A.seedInnerWeight (hs.seedInnerSpeed d) j) := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact hS.dirT.const_mul (1 / 2)
    · exact (hS.rot (j, j + 1)).const_mul (1 / 2)
  have hE' := hd.shift_good hE
  have hX : A.Good fun k q ↦ A.eps (A.base k) ^ m * A.seedInnerShift d E k q := (Good.eps_pow A m).mul hE'
  obtain ⟨e₂, he₂, tS⟩ := hS.2.exists_tame hS.1 n
  choose e₃ he₃ tR using fun j ↦ (hR j).2.exists_tame (hR j).1 n
  choose e₄ he₄ tW using fun j ↦ (hW j).2.exists_tame (hW j).1 n
  obtain ⟨e₅, he₅, tF⟩ := hF.2.exists_tame hF.1 n
  obtain ⟨CE, hCE, bE, tE⟩ := hE'.exists_seedInner_tame n
  obtain ⟨e₆, he₆, sE⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ CE bE
  refine ⟨min (min (min e₁ e₂) (min t e₅)) (min e₆ (min (Finset.univ.inf' Finset.univ_nonempty e₃)
    (Finset.univ.inf' Finset.univ_nonempty e₄))), lt_min (by positivity) (lt_min he₆ (lt_min
      ((Finset.lt_inf'_iff _).mpr fun j _ ↦ he₃ j) ((Finset.lt_inf'_iff _).mpr fun j _ ↦ he₄ j))), ?_⟩
  intro i hi' I J hIo hIs hJ hIl
  have h₀ := hi'.trans (min_le_left _ _)
  have h₁ := h₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ := h₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hit := h₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₅ := h₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₀' := hi'.trans (min_le_right _ _)
  have h₆ := h₀'.trans (min_le_left _ _)
  have h₃ (j) := (h₀'.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (Finset.inf'_le e₃ (Finset.mem_univ j))
  have h₄ (j) := (h₀'.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (Finset.inf'_le e₄ (Finset.mem_univ j))
  have hε := A.eps_pos i
  have hε₁ := A.eps_le_one i
  have hread {G : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hG : A.Good G) := exists_seedInnerReading (A := A) hG hIo hIs hJ
  obtain ⟨fa, ra, ta⟩ := htime i h₁ I J hIo hIs hJ hIl
  obtain ⟨fs, rs⟩ := hread hS.1
  choose fb rb using fun j ↦ hread (hR j).1
  choose fw rw' using fun j ↦ hread (hW j).1
  obtain ⟨fr, rr⟩ := hread hF.1
  obtain ⟨fx, rx⟩ := hread hE'
  refine ⟨fs, fa, fr, fun z ↦ A.eps i ^ m * fx z, fb, fw, fun μ hμ r hr θ v ↦ ?_⟩
  have hr₁ := hIs hr
  have rx' := (rx.const_mul (A.eps i ^ m)).congr (G := fun k q ↦ A.eps (A.base k) ^ m * A.seedInnerShift d E k q)
    fun k hk q _ _ ↦ by rw [hk]
  refine ⟨rs, rb, rw', ra, rr.congr fun k hk q hq _ ↦ hFe k (by rw [hk]; exact hit) hq, rx',
    (tS i h₂ I J fs rs r hr (mem_univ _) θ v).mono zero_le_one hle.2.2.1,
    fun j ↦ (tR j i (h₃ j) I J (fb j) (rb j) r hr (mem_univ _) θ v).mono zero_le_one hle.2.2.2.1,
    fun j ↦ (tW j i (h₄ j) I J (fw j) (rw' j) r hr (mem_univ _) θ v).mono zero_le_one hle.2.2.2.2,
    (ta r hr θ v).1.mono hε.le hle.1,
    (tF i h₅ I J fr rr r hr (mem_univ _) θ v).mono zero_le_one hle.2.1, ?_, ?_⟩
  · refine ((tE i I J fx rx r hr θ v).const_mul (A.eps i ^ m)).mono zero_le_one ?_
    have hsmall := sE i h₆ r (by linarith only [hr₁.1]) (by
      have : r < hi - 1 := hr₁.2
      linarith only [this])
    rw [abs_of_pos (pow_pos hε m)]
    have hp : A.eps i ^ m ≤ A.eps i ^ a * A.eps i := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hε.le hε₁ ham
    have hX₀ : 0 ≤ CE * (1 + A.hi - r) ^ bE := (tE i I J fx rx r hr θ v).nonneg
    calc _ ≤ A.eps i ^ a * A.eps i * (CE * (1 + A.hi - r) ^ bE) := mul_le_mul_of_nonneg_right hp hX₀
      _ = A.eps i ^ a * (A.eps i * (CE * (1 + A.hi - r) ^ bE)) := by ring
      _ ≤ A.eps i ^ a * 1 := mul_le_mul_of_nonneg_left hsmall (pow_pos hε a).le
      _ = _ := mul_one _
  · linarith only [(ta r hr θ v).2, hμ]

end SeedTaperTraces

end NLW
