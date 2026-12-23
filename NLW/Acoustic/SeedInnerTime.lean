module

public import NLW.Acoustic.SeedInnerFast
public import NLW.Acoustic.SeedInnerRoot
public import NLW.Acoustic.SeedInnerUniform
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.OuterChartRefReact
import all NLW.Angular.LayerLogEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time coefficient of the transition on the logarithmic interval

Proposition 4.3(iii), the lower bound of the time coefficient. On the corrected graphs the time
coefficient of the transition approximation is read as a function on the section. Its lower bound
and the constant of the weighted words of positive order, which are `O(ε)` with the weight `ε` for
the evolution parameter, depend neither on the length of the logarithmic interval nor on the
accuracy of the expansion of the layer. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Plane" => Fin 3 × Fin 3

universe u v

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F : K → Lift → ℝ}

/-- A family of the algebra without angular dependence, with a power of the weight as constant. -/
private theorem exists_tame_slow_good (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ (i : ι) (I : Set ℝ) (J : ℝ) (f : Phys → ℝ), A.SeedInnerReading i I J F f →
      ∀ r ∈ I, ∀ (θ : Angles) (v : UnitSphere),
        OuterChartRefTame J 1 (A.eps i) (A.eps i) n (C * (1 + A.hi - r) ^ b) f (r, (θ, (v : Space))) := by
  obtain ⟨C, hC, b, h⟩ := exists_seedInner_tame_slow hF hs n
  obtain ⟨C₁, hC₁, b₁, h₁⟩ := (hF.1 0).exists_abs_le
  obtain ⟨C₂, hC₂, b₂, h₂⟩ := (hF.dirR.1 0).exists_abs_le
  choose C₃ hC₃ b₃ h₃ using fun a : Plane ↦ ((hF.slowRot hs a).1 0).exists_abs_le
  let D := C₁ + C₂ + ∑ a, C₃ a + C
  let e := b₁ + b₂ + ∑ a, b₃ a + b
  have hS : 0 ≤ ∑ a, C₃ a := Finset.sum_nonneg fun a _ ↦ hC₃ a
  refine ⟨D + D, by positivity, e, fun i I J f hf r hr θ v ↦ ?_⟩
  have hε := A.eps_pos i
  have hw : (1 : ℝ) ≤ 1 + A.hi - r := by
    have h₄ : r < A.hi - 1 := (hf.subset hr).2
    linarith only [h₄]
  have hle {c : ℝ} {m : ℕ} (hc₀ : 0 ≤ c) (hc : c ≤ D) (hm : m ≤ e) :
      c * (1 + A.hi - r) ^ m ≤ D * (1 + A.hi - r) ^ e :=
    mul_le_mul hc (pow_le_pow_right₀ hw hm) (pow_nonneg (zero_le_one.trans hw) _) (hc₀.trans hc)
  have h₄ := h i I J f hf r hr (D * (1 + A.hi - r) ^ e) (fun k _ q hq hqr ↦ by
    have hwt : A.wt q = 1 + A.hi - r := by rw [← hqr]; rfl
    refine ⟨(h₁ k q hq).trans ?_, (h₂ k q hq).trans ?_, fun a ↦ (h₃ a k q hq).trans ?_⟩
    · rw [hwt]
      exact hle hC₁ (by linarith only [hC₂, hS, hC]) (by omega)
    · rw [hwt]
      exact hle hC₂ (by linarith only [hC₁, hS, hC]) (by omega)
    · rw [hwt]
      have h₅ : C₃ a ≤ ∑ a, C₃ a := Finset.single_le_sum (fun a _ ↦ hC₃ a) (Finset.mem_univ a)
      have h₆ : b₃ a ≤ ∑ a, b₃ a := Finset.single_le_sum (fun a _ ↦ Nat.zero_le (b₃ a)) (Finset.mem_univ a)
      exact hle (hC₃ a) (by linarith only [h₅, hC₁, hC₂, hC]) (by omega)) θ v
  refine h₄.mono hε.le ?_
  have h₅ : A.eps i * (C * (1 + A.hi - r) ^ b) ≤ C * (1 + A.hi - r) ^ b :=
    mul_le_of_le_one_left (by positivity) (A.eps_le_one i)
  have h₆ := hle hC (by linarith only [hC₁, hC₂, hS]) (by omega : b ≤ e)
  rw [add_mul]
  linarith only [h₅, h₆]

/-- The derivatives of the cutoff of the correction. -/
private theorem exists_cut_bound : ∃ X ≥ (0 : ℝ), ∀ {ι K : Type*} (A : SeedTaperAtlas ι K) (k : K), ∀ q ∈ A.dom k,
    |1 - A.seedInnerCut k q| ≤ X ∧ |seedTaperDir ((1, 0), 0) (fun k q ↦ 1 - A.seedInnerCut k q) k q| ≤ X ∧
      ∀ a : Plane, |A.slowRot a (fun k q ↦ 1 - A.seedInnerCut k q) k q| ≤ X := by
  obtain ⟨Y, hY⟩ := exists_seedTaper_iteratedDeriv_le_of_eventually_const (contDiff_layerLeftCutoff 0)
    (a := 0) (b := 1) (c := 1) (d := 0) (fun r hr ↦ layerLeftCutoff_eq_one hr.le)
    (fun r hr ↦ layerLeftCutoff_eq_zero (by linarith only [hr])) 1
  have hY₀ : 0 ≤ Y := (abs_nonneg _).trans (hY 0)
  have hd (r₀ r : ℝ) : ∃ y, |y| ≤ Y ∧ HasDerivAt (layerLeftCutoff r₀) y r := by
    have h₁ : layerLeftCutoff r₀ = fun r ↦ layerLeftCutoff 0 (r - r₀) := funext (seedTaper_leftCutoff_translate r₀)
    have h₂ := (((contDiff_layerLeftCutoff 0).differentiable (by simp)) (r - r₀)).hasDerivAt
    refine ⟨deriv (layerLeftCutoff 0) (r - r₀), ?_, ?_⟩
    · have := hY (r - r₀)
      rwa [iteratedDeriv_one] at this
    · rw [h₁]
      exact h₂.comp_sub_const r r₀
  have hmem (r₀ r : ℝ) : layerLeftCutoff r₀ r ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨1 + 2 * Y, by positivity, fun {ι K} A k q hq ↦ ?_⟩
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  obtain ⟨y₁, hy₁, h₁⟩ := hd (A.left (A.base k) + 1 / 4) q.1.1
  obtain ⟨y₂, hy₂, h₂⟩ := hd (-2) q.1.1
  have h₃ := (((h₁.const_sub 1).mul h₂).const_sub 1).comp_hasFDerivAt q (ℓ.hasFDerivAt (x := q))
  have hdir (e : Lift) : seedTaperDir e (fun k q ↦ 1 - A.seedInnerCut k q) k q =
      -(-y₁ * layerLeftCutoff (-2) q.1.1 + (1 - layerLeftCutoff (A.left (A.base k) + 1 / 4) q.1.1) * y₂) * e.1.1 :=
    DFunLike.congr_fun h₃.fderiv e
  have m₁ := hmem (A.left (A.base k) + 1 / 4) q.1.1
  have m₂ := hmem (-2) q.1.1
  refine ⟨?_, ?_, fun a ↦ ?_⟩
  · have h₄ := seedInnerCut_mem (A := A) k q
    rw [abs_le]
    constructor <;> linarith only [h₄.1, h₄.2, hY₀]
  · rw [hdir]
    change |_ * (1 : ℝ)| ≤ _
    rw [mul_one, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg m₂.1, abs_of_nonneg (sub_nonneg.mpr m₁.2)]
    have h₄ : |y₁| * layerLeftCutoff (-2) q.1.1 ≤ Y * 1 := mul_le_mul hy₁ m₂.2 m₂.1 hY₀
    have h₅ : (1 - layerLeftCutoff (A.left (A.base k) + 1 / 4) q.1.1) * |y₂| ≤ 1 * Y :=
      mul_le_mul (by linarith only [m₁.1]) hy₂ (abs_nonneg _) zero_le_one
    linarith only [h₄, h₅]
  · rw [slowRot, hdir, hdir]
    change |_ * (_ * (0 : ℝ)) + _ * (_ * (0 : ℝ))| ≤ _
    simp only [mul_zero, add_zero, abs_zero]
    positivity

namespace SeedInnerReading

variable {i : ι} {I : Set ℝ} {J : ℝ} {f : Phys → ℝ}

/-- Restriction to a smaller interval. -/
theorem restrict (h : A.SeedInnerReading i I J F f) {I' : Set ℝ} (hI : IsOpen I') (hs : I' ⊆ I) :
    A.SeedInnerReading i I' J F f :=
  ⟨fun k hk z hz hz₁ ↦ h.reads k hk z ⟨hs hz.1, hz.2⟩ hz₁, h.smooth, h.periodic, hI, hs.trans h.subset, h.radius⟩

end SeedInnerReading

end SeedTaperAtlas

namespace SeedTaperTraces

open SeedTaperAtlas

/-- Proposition 4.3, on the corrected graphs. For the bounds `B` and `c > 0` of the traces, the
right end `hi` and the order `n` there is a constant `C₁` such that the following holds for all
traces with these bounds, on every logarithmic interval on which the moving graphs satisfy the
smallness conditions, for every relative velocity `w` with residual `O(ε^N)`, `N ≥ 1`, whose
velocity is at least `1 / 4` for `ε ≤ t`. There are a small change `d` of the radius, which vanishes
for `r ≥ -1`, and `ε₁ > 0`, such that for `ε ≤ ε₁` and on every open set of radii in `left + 5 / 4 ≤
r` and `left + 1 < r < hi - 1` the time coefficient on the graphs read at the radius `r + ε² d` is
read by a function on the section. Over the sphere this function is at least `c / 2`, and its
weighted words of positive order through `n` are at most `C₁ ε`. -/
theorem exists_seedInner_time (B : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (hi : ℝ) (n : ℕ) :
    ∃ C₁ ≥ (0 : ℝ), ∀ {ι : Type u} {K : Type v} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M ε₀ : ℝ} {hM : 0 < M}
      {hhi : 0 < hi} {hε₀ : ε₀ < 1}, T.SeedInnerBounds B c → ∀ hs : T.Small M hi ε₀ hM hhi hε₀,
      ∀ (w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ) (N : ℕ) (t : ℝ),
      let A := S.layer M hi ε₀ hM hhi hε₀
      A.Good w → 1 ≤ N → (∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k, hs.coeff.res w k q = A.eps (A.base k) ^ N * G k q) →
      0 < t → (∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, 1 / 4 ≤ hs.graph.outerChartVel w k q) →
      ∃ d, A.SeedInnerSmall d ∧ (∀ k q, -1 ≤ q.1.1 → d k q = 0) ∧ ∃ ε₁ > (0 : ℝ), ∀ i, A.eps i ≤ ε₁ →
        ∀ (I : Set ℝ) (J : ℝ), IsOpen I → I ⊆ Ioo (A.left i + 1) (A.hi - 1) → A.eps i * J = A.radius i →
          (∀ r ∈ I, A.left i + 5 / 4 ≤ r) → ∃ f : Phys → ℝ, A.SeedInnerReading i I J (SeedTaperGraph.seedInnerDensity A
            (A.seedInnerShift d (hs.graph.outerChartVel w)) (A.seedInnerShift d hs.graph.rise)) f ∧
            ∀ r ∈ I, ∀ (θ : Angles) (v : UnitSphere),
              OuterChartRefTame J 1 (A.eps i) (A.eps i) n C₁ f (r, (θ, (v : Space))) ∧ c / 2 ≤ f (r, (θ, (v : Space))) := by
  obtain ⟨Cp, hosc⟩ := exists_seedInner_oscillation.{u, v} B (max 2 |hi|)
  obtain ⟨C₀, hC₀, hroot⟩ := exists_seedInner_root_bound.{u, v} B hc hi
  obtain ⟨X, hX, hcut⟩ := exists_cut_bound.{u, v}
  let KR : ℝ := 2 ^ n * ((X + 1) * (|Cp n| + 2 ^ n * ((C₀ + 1) * |Cp n|)))
  have hKR : 0 ≤ KR := by positivity
  refine ⟨(C₀ + 1) + (C₀ + 1) + 1 + KR + 1, by positivity, ?_⟩
  intro ι K S T M ε₀ hM hhi hε₀ hT hs w N t A hw hN hres ht₀ ht
  let C := hs.coeff
  let g := hs.graph
  have hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q := hs.velocity_le
  obtain ⟨a₁, ha₁, hE, hdens⟩ := g.exists_seedInner_density hV hw ht
  let 𝓡 : Set ℝ := {r | |r| ≤ max 2 |hi|}
  obtain ⟨P, P', E₁, hP, hP', hE₁, he₁⟩ := hosc hT hs 𝓡 (fun _ hr ↦ hr) w a₁ N t hw hN hres ha₁ hE
  let d := A.seedInnerMove a₁
  have hd : A.SeedInnerSmall d := seedInnerMove_small ha₁
  obtain ⟨E₂, hE₂, he₂⟩ := g.exists_seedInner_density_shift hd ha₁ hdens
  obtain ⟨E₃, hE₃, he₃⟩ := seedInnerMove_time ha₁
  let m := seedTaperMean a₁
  have hm : A.Good m := ha₁.mean
  let cut' : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦ 1 - A.seedInnerCut k q
  have hcg : A.Good cut' := (Good.const A 1).sub seedInnerCut_good
  let E : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦ E₂ k q + cut' k q * E₁ k q - A.eps (A.base k) * E₃ k q
  have hEg : A.Good E := (hE₂.add (hcg.mul hE₁)).sub ((Good.eps A).mul hE₃)
  -- The bounds for small `ε`.
  obtain ⟨Y₁, hY₁, b₁, t₁⟩ := exists_seedInner_tame_slow C.gap_good C.gap_prop.slow n
  obtain ⟨Y₂, hY₂, b₂, t₂⟩ := exists_seedInner_tame_slow C.root_good C.gap_prop.slow_root n
  obtain ⟨Y₃, hY₃, b₃, t₃⟩ := exists_seedInner_tame_slow hcg (fun _ _ _ _ _ ↦ rfl) n
  obtain ⟨Y₄, hY₄, b₄, t₄⟩ := exists_tame_slow_good hm (seedTaperMean_slow a₁) n
  obtain ⟨Y₅, hY₅, b₅, t₅⟩ := hEg.exists_seedInner_tame n
  obtain ⟨e₀, he₀₀, hroot⟩ := hroot hT hs
  obtain ⟨e₁, he₁₀, s₁⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ Y₁ b₁
  obtain ⟨e₂, he₂₀, s₂⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ Y₂ b₂
  obtain ⟨e₃, he₃₀, s₃⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ Y₃ b₃
  let δ := min 1 (c / 8)
  have hδ : 0 < δ := by positivity
  obtain ⟨e₄, he₄₀, s₄⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ (Y₄ / δ) b₄
  obtain ⟨e₅, he₅₀, s₅⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ (Y₅ / δ) b₅
  obtain ⟨e₆, he₆₀, tpM⟩ := hP.2.exists_tame hP.1 n
  obtain ⟨e₇, he₇₀, tpM'⟩ := hP'.2.exists_tame hP'.1 n
  refine ⟨d, hd, fun k q hq ↦ ?_, min (min t e₀) (min (min (min e₁ e₂) (min e₃ e₄))
    (min (min e₅ e₆) (min e₇ (c / (8 * (KR + 1)))))), by positivity, ?_⟩
  · change A.seedInnerCut k q * _ = 0
    rw [seedInnerCut_eq_zero (Or.inr hq), zero_mul]
  intro i hi' I J hIo hIs hJ hIl
  have hit := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hi₀ := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₀ := hi'.trans (min_le_right _ _)
  have h₁ := h₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h₂ := h₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h₃ := h₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₄ := h₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h₅ := h₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h₆ := h₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h₇ := h₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₈ := h₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let ε := A.eps i
  have hε : 0 < ε := A.eps_pos i
  have hε₁ : ε ≤ 1 := A.eps_le_one i
  -- Functions on the section for all the families.
  have hread {F : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hF : A.Good F) := exists_seedInnerReading (A := A) hF
    hIo hIs hJ
  obtain ⟨f₁, r₁⟩ := hread C.gap_good
  obtain ⟨f₂, r₂⟩ := hread C.root_good
  obtain ⟨f₃, r₃⟩ := hread hcg
  obtain ⟨f₄, r₄⟩ := hread hm
  obtain ⟨f₅, r₅⟩ := hread hEg
  obtain ⟨f₆, r₆⟩ := hread hP.1
  obtain ⟨f₇, r₇⟩ := hread hP'.1
  let R := fun z ↦ f₃ z * (f₆ z + f₂ z * f₇ z)
  have hRr := r₃.mul (r₆.add (r₂.mul r₇))
  have hall := (((r₁.add r₂).add (r₄.const_mul ε)).add (hRr.const_mul ε)).add ((r₅.const_mul ε).const_mul ε)
  -- The time coefficient is the sum of the functions.
  refine ⟨_, hall.congr fun k hk q hq _ ↦ ?_, fun r hr θ v ↦ ?_⟩
  · have hk' : A.eps (A.base k) = ε := congrArg A.eps hk
    have hkt : A.eps (A.base k) ≤ t := hk'.trans_le hit
    have k₁ := he₂ k hkt q hq
    have k₂ : a₁ k q - m k q = P k q + C.root k q * P' k q + A.eps (A.base k) * E₁ k q := he₁ k hkt q hq
    have k₃ : seedTaperDir (seedTaperTimeDir A.time) d k q = A.seedInnerCut k q * (a₁ k q - m k q) +
      A.eps (A.base k) ^ 2 * E₃ k q := he₃ k q hq
    rw [k₁, k₃, ← hk']
    change C.gap k q + C.root k q + A.eps (A.base k) * (a₁ k q - (A.seedInnerCut k q * (a₁ k q - m k q) +
      A.eps (A.base k) ^ 2 * E₃ k q)) + A.eps (A.base k) ^ 2 * E₂ k q =
        C.gap k q + C.root k q + A.eps (A.base k) * m k q + A.eps (A.base k) * ((1 - A.seedInnerCut k q) *
      (P k q + C.root k q * P' k q)) + A.eps (A.base k) * (A.eps (A.base k) * (E₂ k q +
        (1 - A.seedInnerCut k q) * E₁ k q - A.eps (A.base k) * E₃ k q))
    linear_combination (A.eps (A.base k) * (1 - A.seedInnerCut k q)) * k₂
  have hrl : A.left i < r := by linarith only [hIl r hr]
  have hrh : r < hi := by
    have : r < hi - 1 := (hIs hr).2
    linarith only [this]
  have hroot' (k) (hk : A.base k = i) (q) (hq : q ∈ A.dom k) := hroot k (by
    change A.eps (A.base k) ≤ e₀
    rw [hk]
    exact hi₀) q hq
  -- The bounds of the pieces.
  have b₁' := (t₁ i I J f₁ r₁ r hr C₀ (fun k hk q hq _ ↦ by
    have := hroot' k hk q hq
    refine ⟨this.2.1.1, ?_, fun a ↦ (this.2.2.2 a).1⟩
    rw [this.2.2.1.1, abs_zero]
    exact hC₀) θ v).mono hε.le (add_le_add_right (s₁ i h₁ r hrl hrh) C₀)
  have b₂' := (t₂ i I J f₂ r₂ r hr C₀ (fun k hk q hq _ ↦ by
    have := hroot' k hk q hq
    exact ⟨this.2.1.2.1, this.2.2.1.2, fun a ↦ (this.2.2.2 a).2⟩) θ v).mono hε.le
      (add_le_add_right (s₂ i h₂ r hrl hrh) C₀)
  have b₃' := (t₃ i I J f₃ r₃ r hr X (fun k _ q hq _ ↦ hcut A k q hq) θ v).mono hε.le
    (add_le_add_right (s₃ i h₃ r hrl hrh) X)
  have hsmall {Y : ℝ} {b : ℕ} (hs' : ε * (Y / δ * (1 + hi - r) ^ b) ≤ 1) : ε * (Y * (1 + hi - r) ^ b) ≤ δ := by
    have k₁ : ε * (Y / δ * (1 + hi - r) ^ b) = ε * (Y * (1 + hi - r) ^ b) / δ := by ring
    rw [k₁, div_le_one hδ] at hs'
    exact hs'
  have b₄' : OuterChartRefTame J 1 ε ε n δ (fun z ↦ ε * f₄ z) (r, (θ, (v : Space))) :=
    ((t₄ i I J f₄ r₄ r hr θ v).const_mul ε).mono hε.le (by
      rw [abs_of_pos hε]
      exact hsmall (s₄ i h₄ r hrl hrh))
  have b₅' : OuterChartRefTame J 1 ε ε n δ (fun z ↦ ε * (ε * f₅ z)) (r, (θ, (v : Space))) := by
    have k₁ : OuterChartRefTame J 1 ε 1 n δ (fun z ↦ ε * f₅ z) (r, (θ, (v : Space))) :=
      ((t₅ i I J f₅ r₅ r hr θ v).const_mul ε).mono zero_le_one (by
        rw [abs_of_pos hε]
        exact hsmall (s₅ i h₅ r hrl hrh))
    exact k₁.small_mul (by rwa [abs_of_pos hε]) (by rw [abs_of_pos hε, mul_one])
  have bR : OuterChartRefTame J 1 ε 1 n KR R (r, (θ, (v : Space))) := by
    by_cases hr₂ : r < -2
    · -- The cutoff is one.
      let I' := I ∩ Iio (-2)
      have hI' : IsOpen I' := hIo.inter isOpen_Iio
      have k₁ := (hRr.restrict hI' inter_subset_left).congr (G := fun _ _ ↦ (0 : ℝ)) fun k hk q hq hqI ↦ by
        have k₂ : A.seedInnerCut k q = 1 := by
          rw [seedInnerCut_eq_of_left (by rw [hk]; exact hIl _ hqI.1), layerLeftCutoff_eq_one (le_of_lt hqI.2)]
        change (0 : ℝ) = (1 - A.seedInnerCut k q) * _
        rw [k₂, sub_self, zero_mul]
      have k₃ : A.SeedInnerReading i I' J (fun _ _ ↦ (0 : ℝ)) fun _ ↦ 0 :=
        ⟨fun _ _ _ _ _ ↦ rfl, contDiff_const, fun _ _ ↦ rfl, hI', inter_subset_left.trans hIs, hJ⟩
      have k₄ := OuterChartRefTame.const (J := J) (lam := 1) (tau := ε) (M := n)
        (q := (r, (θ, (v : Space)))) zero_le_one (0 : ℝ)
      refine k₁.tame_of_eq k₃ (Good.const A 0) ⟨hr, hr₂⟩ (k₄.mono zero_le_one ?_)
      rwa [abs_zero]
    · have hrB : r ∈ 𝓡 := by
        change |r| ≤ _
        rw [abs_le]
        rw [not_lt] at hr₂
        exact ⟨by linarith only [hr₂, le_max_left 2 |hi|], hrh.le.trans ((le_abs_self hi).trans (le_max_right _ _))⟩
      have k₁ := (tpM i h₆ I J f₆ r₆ r hr hrB θ v).mono zero_le_one (le_abs_self (Cp n))
      have k₂ := (tpM' i h₇ I J f₇ r₇ r hr hrB θ v).mono zero_le_one (le_abs_self (Cp n))
      exact (b₃'.weaken hε₁).mul (k₁.add ((b₂'.weaken hε₁).mul k₂ one_pos hε zero_le_one le_rfl) one_pos hε)
        one_pos hε zero_le_one le_rfl
  have bR' : OuterChartRefTame J 1 ε ε n KR (fun z ↦ ε * R z) (r, (θ, (v : Space))) :=
    bR.small_mul (by rwa [abs_of_pos hε]) (by rw [abs_of_pos hε, mul_one])
  have hsum := (((b₁'.add b₂' one_pos hε).add b₄' one_pos hε).add bR' one_pos hε).add b₅' one_pos hε
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδc : δ ≤ c / 8 := min_le_right _ _
  refine ⟨hsum.mono hε.le (by linarith only [hδ₁]), ?_⟩
  -- The lower bound.
  obtain ⟨k, hk, q, hq, -, hq₁⟩ := (r₁.add r₂).exists_word_eq (C.gap_good.add C.root_good) hr θ v
  have hlow : c ≤ f₁ (r, (θ, (v : Space))) + f₂ (r, (θ, (v : Space))) := by
    have k₁ : f₁ (r, (θ, (v : Space))) + f₂ (r, (θ, (v : Space))) = C.gap k q + C.root k q := hq₁ []
    have k₂ := hroot' k hk q hq
    rw [k₁]
    linarith only [k₂.1.1, k₂.1.2.1]
  have k₄ := (abs_le.mp b₄'.value).1
  have k₅ := (abs_le.mp b₅'.value).1
  have k₆ : -(c / 8) ≤ ε * R (r, (θ, (v : Space))) := by
    have k₇ : |ε * R (r, (θ, (v : Space)))| ≤ ε * KR := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left bR.value hε.le
    have k₈ : ε * KR ≤ c / 8 := by
      have k₉ : ε * (8 * (KR + 1)) ≤ c := (le_div_iff₀ (by positivity)).mp h₈
      linarith only [k₉, hε]
    exact (neg_le_neg k₈).trans (abs_le.mp k₇).1
  change c / 2 ≤ (f₁ (r, (θ, (v : Space))) + f₂ (r, (θ, (v : Space)))) + ε * f₄ (r, (θ, (v : Space))) +
    ε * R (r, (θ, (v : Space))) + ε * (ε * f₅ (r, (θ, (v : Space))))
  linarith only [hlow, k₄, k₅, k₆, hδc, hc]

end SeedTaperTraces

end NLW
