module

public import NLW.Acoustic.SeedInnerBackWords
public import NLW.Acoustic.SeedInnerChoice
public import NLW.Acoustic.SeedInnerHeight
public import NLW.Acoustic.OuterExactLocalize
import all NLW.Acoustic.BaseFamilyOuterFlux
import all NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.OuterDampingRadius
import NLW.Acoustic.OuterExactOverlap
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison through the transition

Proposition 4.3, and Section 6.3, (6.9) in the transition normalization. For an actual inward
history, the comparison potential is the inward potential plus the layer potential, and the graphs
are those of (4.8) with an additional small correction for `r < 0`. The coefficient bounds of
`OuterExactComparison` hold on the logarithmic interval. The constants, the lower bound of the time
matrix and the exponent of the polynomial bounds are fixed before the accuracy, the history and the
length of the interval. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

open SeedTaperAtlas

/-- The bounds at a point with larger constants. -/
private theorem pointBounds_mono {M : ℕ} {C C' m Λ lam tau θ r σ s₀ Cr Cr' ε α ℓ J : ℝ} {Ω : Angles}
    {b : List MixedLetter → FiniteAcousticBackground} {mode : FiniteGraphNormalization}
    (h : OuterExactPointBounds mode M C m Λ lam tau θ r σ s₀ Cr ε α ℓ J Ω b) (hC : C ≤ C') (hCr : Cr ≤ Cr')
    (hl : 0 ≤ lam) (ht : 0 ≤ tau) : OuterExactPointBounds mode M C' m Λ lam tau θ r σ s₀ Cr' ε α ℓ J Ω b :=
  ⟨h.background_le, fun p h₀ hp ↦ (h.mass p h₀ hp).trans (mul_le_mul_of_nonneg_right hC ht),
    fun j p h₀ hp ↦ (h.flux j p h₀ hp).trans (mul_le_mul_of_nonneg_right hC hl), fun p hp ↦ (h.reaction p hp).trans hC,
    fun j ↦ (h.rotation j).trans hC, fun j ↦ (h.angular j).trans hC, h.residual, h.domain, h.derivative_le, h.mass_lower,
    fun v u hv hu ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.principal v u hv hu
      exact ⟨h₁, h₂, h₃, h₄, h₅, fun u ↦ (h₆ u).trans (mul_le_mul_of_nonneg_right hCr (Real.sqrt_nonneg _))⟩⟩

/-- The rate of the height in the parameter `r = s / ε²`. -/
private theorem outerExactTransitionHeight_rate {ε : ℝ} {height : Phys → ℝ} (hh : ContDiff ℝ ∞ height) (x : Phys) :
    fderiv ℝ (outerExactTransitionHeight ε height) x (1, (0, 0), 0) =
      ε ^ 2 * fderiv ℝ height (ε ^ 2 * x.1, x.2) (1, (0, 0), 0) := by
  have h₁ : HasFDerivAt (fun x : Phys ↦ ((ε ^ 2 * x.1, x.2) : Phys)) ((ε ^ 2 • ContinuousLinearMap.fst ℝ ℝ (Angles × Space)).prod
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) x := ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul _).prodMk hasFDerivAt_snd
  have h₂ := ((hh.differentiable (by simp)) (ε ^ 2 * x.1, x.2)).hasFDerivAt.comp x h₁
  refine (DFunLike.congr_fun h₂.fderiv (1, (0, 0), 0)).trans ?_
  have h₃ : ((ε ^ 2 • ContinuousLinearMap.fst ℝ ℝ (Angles × Space)).prod
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) ((1, (0, 0), 0) : Phys) = ε ^ 2 • ((1, (0, 0), 0) : Phys) :=
    Prod.ext rfl (smul_zero _).symm
  refine (congrArg (fun v : Phys ↦ fderiv ℝ height (ε ^ 2 * x.1, x.2) v) h₃).trans ?_
  beta_reduce
  rw [map_smul, smul_eq_mul]

/-- A positive lower bound of finitely many positive numbers. -/
private theorem exists_pos_le {n : ℕ} (f : Fin n → ℝ) (hf : ∀ j, 0 < f j) : ∃ δ > (0 : ℝ), ∀ j, δ ≤ f j := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1, one_pos, fun j ↦ (h.false j).elim⟩
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty f, (Finset.lt_inf'_iff _).mpr fun j _ ↦ hf j,
      fun j ↦ Finset.inf'_le f (Finset.mem_univ j)⟩

/-- The frequencies in the angles of period one. -/
private theorem clock_eq (N : ℕ) : (2 * Real.pi) • outerGlobalClock N =
    (1 / ((10 * N : ℕ) : ℝ), Real.sqrt 2 / ((10 * N : ℕ) : ℝ)) := by
  have h : 2 * Real.pi ≠ 0 := by positivity
  rw [outerGlobalClock, smul_smul, mul_inv_cancel₀ h, one_smul, Nat.cast_mul, Nat.cast_ofNat]
  rfl

/-- The velocity of the transition approximation is at least `3 / 4` for small `ε`. -/
theorem SeedTaperTraces.Small.exists_seedInner_velocity_ge {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ}
    {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (S.layer M hi ε₀ hM hhi hε₀).Good w) : ∃ t > (0 : ℝ), ∀ k : {k // S.eps (S.base k) ≤ ε₀}, S.eps (S.base k.1) ≤ t →
      ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, 3 / 4 ≤ hs.graph.outerChartVel w k q := by
  let A := S.layer M hi ε₀ hM hhi hε₀
  let v : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦ hs.coeff.velocity k q -
    A.eps (A.base k) * (hs.coeff.root k q * A.one w k q)
  have hv : A.Good v := hs.coeff.velocity_good.sub ((Good.eps A).mul (hs.coeff.root_good.mul hw.one))
  obtain ⟨C, hC, b, hb⟩ := (hv.1 0).exists_abs_le
  obtain ⟨t, ht, hsmall⟩ := exists_seedInner_eps_wt_le S M hi ε₀ hM hhi hε₀ (4 * C) b
  refine ⟨t, ht, fun k hk q hq ↦ ?_⟩
  have h₁ := hsmall (A.base k) hk q.1.1 (by rw [← A.lo_eq]; exact hq.1.1.1) hq.1.1.2
  have h₂ := mul_le_mul_of_nonneg_left (hb k q hq) (A.eps_pos (A.base k)).le
  have h₃ : hs.graph.outerChartVel w k q = 1 + A.eps (A.base k) * v k q := by
    change 1 + _ * _ - _ ^ 2 * _ = 1 + _ * (_ - _ * _)
    ring
  have h₄ : |A.eps (A.base k) * v k q| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (A.eps_pos _)]
    refine h₂.trans ?_
    change S.eps (S.base k.1) * (4 * C * (1 + hi - q.1.1) ^ b) ≤ 1 at h₁
    change S.eps (S.base k.1) * (C * (1 + hi - q.1.1) ^ b) ≤ 1 / 4
    linarith only [h₁]
  rw [h₃]
  linarith only [(abs_le.mp h₄).1]

/-- Proposition 4.3, and Section 6.3, (6.9) for the transition. Let a net of caps, `N ≥ 1` and the
order `m` be given. Order of the constants: the least exponent `p₀`; for the bounds `B`, `c > 0` of
the traces and the right end `hi` the constants `C`, `Cr` and the lower bound `μ` of the time
matrix; the exponent `p ≥ p₀` and the accuracy `N₁`. Then follow a history `H` with `ℓ > 0`, traces
`T` with the inward and the outgoing potential of `H` and the bounds `B`, `c`, whose inward residual
has the order `m' ≥ N₁ + m + 5`; a logarithmic interval of any length with the right end `hi` on
which the moving graphs satisfy `Small`; and a relative velocity `w` with residual of order `J' ≥ m'
- 2`, `J' ≥ 1`. There are a small change `d` of the radius and corrections `e` of the graphs, one
for each pair of `ε` and an exponent, with bounds `ε⁻¹` over the sphere; and for every extension `η`
of the outgoing profile a threshold for `ε`, below which the following holds. Let `ε J` be the
radius of the sphere, and let `Hs` be linked to the correction of the traces by
`OuterExactQuietLink`. If a smooth periodic height with nonzero rate is, over the sphere and for
`left + 5 / 2 < r < hi - 5 / 2`, the graph height with the correction `e`, then it is read there
from the moving graphs at the radius `r + ε² d`, and the comparison potential of `w` and this height
satisfy `OuterExactComparison` on every closed interval in this range, with residual `ε^N₁`. -/
theorem exists_seedInner_comparison {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ)
    {N : ℕ} (hN₁ : 1 ≤ N) (m : ℕ) : ∃ p₀ : ℕ, ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∀ hi : ℝ,
      ∃ C ≥ (0 : ℝ), ∃ Cr ≥ (0 : ℝ), ∃ μ > (0 : ℝ), μ ≤ 1 / 4 ∧ ∀ p ≥ p₀, ∀ N₁ : ℕ,
      ∀ {Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀),
        0 < seedTaperEll N Λ aStar → ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential →
        T.outgoing = H.family.outgoing → T.SeedInnerBounds B c → ∀ {m' : ℕ}, N₁ + m + 5 ≤ m' →
        OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' → ∀ {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
        (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
        (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {J' : ℕ}, 1 ≤ J' → m' ≤ J' + 2 →
      let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
      (∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k, hs.coeff.res w k q = A.eps (A.base k) ^ J' * G k q) →
      ∃ d, A.SeedInnerSmall d ∧ ∃ e : {u : H.Index // H.family.atlas.eps u ≤ ε₀} → Phys → ℝ,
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
          A.SeedInnerReading i (Ioo (A.left i + 5 / 2) (hi - 5 / 2)) J
            (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * A.seedInnerShift d (T.rise ε₀) k q) (outerExactTransitionHeight i.1.eps height) ∧
          ∀ a b : ℝ, A.left i + 5 / 2 < a → b < hi - 5 / 2 →
            OuterExactComparison .transition m C (fun _ ↦ μ) 1 i.1.eps 1 p (i.1.eps ^ N₁) i.1.eps i.1.alpha
              (i.1.eps ^ 2 * seedTaperEll N Λ aStar) J (outerGlobalClock N) (outerExactTransitionHeight i.1.eps height)
              (H.seedInnerReference hs hw i) a b μ μ Cr pole ρ := by
  let Ω := outerGlobalClock N
  choose qb hback using fun j ↦ exists_seedInner_background_le (hnet.smooth j) (hnet.mem j) Ω m
  choose p₁ hcapj using fun j ↦ exists_seedInner_cap_pointBounds.{0, 0} (hnet.smooth j) (hnet.mem j) Ω m (qb j)
  refine ⟨∑ j, p₁ j, fun B c hc hi ↦ ?_⟩
  obtain ⟨C₁, hC₁, hfun⟩ := SeedTaperTraces.exists_seedInner_functions.{0, 0} B hc hi m
  choose C hC Cr hCr hcapj using fun j ↦ hcapj j C₁ hC₁
  let μ := min (c / 4) (1 / 4)
  have hμ : 0 < μ := by positivity
  have hμ₁ : μ ≤ 1 / 4 := min_le_right _ _
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ ↦ hC j, ∑ j, Cr j, Finset.sum_nonneg fun j _ ↦ hCr j, μ, hμ, hμ₁, fun p hp N₁ ↦ ?_⟩
  have hpj (j : Fin n) : p₁ j ≤ p := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (p₁ j)) (Finset.mem_univ j)).trans hp
  choose Na ea hea hcapj using fun j ↦ hcapj j μ hμ hμ₁ p (hpj j) N₁
  intro Λ hN hΛ aStar d₀ r₀ H hℓ T hT hTo hB m' hm' hin M ε₀ hM hhi hε₀ hs w hw J' hJ'₁ hJ' A hres
  -- The velocity and the residual on the moving graphs.
  obtain ⟨t, ht₀, ht⟩ := hs.exists_seedInner_velocity_ge hw
  have ht₄ : ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, 1 / 4 ≤ hs.graph.outerChartVel w k q := fun k hk q hq ↦
    (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4).trans (ht k hk q hq)
  obtain ⟨E, hE, hEe⟩ := hs.exists_seedInner_model hw hin hJ' hres ht₄
  obtain ⟨d, hd, hd₀, hfun⟩ := hfun hB hs w J' t hw hJ'₁ hres ht₀ ht₄
  obtain ⟨e₂, he₂, hfun⟩ := hfun E hE m' (N₁ + m + 4) (by omega)
  obtain ⟨e, hes, hee, e₃, he₃, heb⟩ := exists_seedInner_height_correction hs.rise_good hd hd₀
  choose e₄ he₄ hback using fun j ↦ hback j H hℓ hs hw hd
  obtain ⟨e₅, he₅, hrange⟩ := H.exists_seedInner_range
  -- The exponents and the radius.
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ j, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter (seedTaperEll N Λ aStar) ε| ≤ 1 →
      2 / ((p : ℝ) - 1) ≤ ε ^ Na j / 100) ∧ (∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter (seedTaperEll N Λ aStar) ε| ≤ 1 →
        ∀ J : ℝ, nullSphereRadius (2 / ((p : ℝ) - 1) * (ε ^ 2 * seedTaperEll N Λ aStar)) = ε * J → 0 < 2 / ((p : ℝ) - 1) →
          (ε ^ 1)⁻¹ ≤ J) ∧ ε ^ 2 * seedTaperEll N Λ aStar ≤ 1 := by
    refine (eventually_all.mpr fun j ↦ eventually_roundedOddExponent_le_pow_div_hundred hℓ (Na j)).and
      ((eventually_pow_inv_le_dampingRadius hℓ 1).and ?_)
    have h₁ : Tendsto (fun ε : ℝ ↦ ε ^ 2 * seedTaperEll N Λ aStar) (𝓝[>] 0) (𝓝 (0 ^ 2 * seedTaperEll N Λ aStar)) :=
      ((continuous_id.pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h₁.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨e₆, he₆, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have he₆ : (0 : ℝ) < e₆ := he₆
  refine ⟨d, hd, e, hes, ⟨e₃, he₃, fun i hi' ↦ heb i hi'⟩, fun {η} hη ↦ ?_⟩
  obtain ⟨e₇, he₇, hgraph⟩ := H.exists_seedInner_graphHeight_eq hN₁ (by omega) hTo hs hη
  obtain ⟨e₈, he₈, hea⟩ := exists_pos_le ea hea
  obtain ⟨e₉, he₉, he₄⟩ := exists_pos_le e₄ he₄
  refine ⟨min (min (min t e₂) (min e₅ (e₆ / 2))) (min e₇ (min (e₈ / 2) e₉)), by positivity, ?_⟩
  intro i hi' Hs hlink J hJ height hh hhp hrate heq
  have k₀ := hi'.trans (min_le_left _ _)
  have hit := k₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hi₂ := k₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hi₅ := k₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hi₆ := k₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have k₁ := hi'.trans (min_le_right _ _)
  have hi₇ := k₁.trans (min_le_left _ _)
  have hi₈ := k₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hi₉ := k₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε : 0 < i.1.eps := i.1.eps_pos
  have hε₁ : i.1.eps ≤ 1 := A.eps_le_one i
  -- The exponent and the radius.
  obtain ⟨hα, hrad, hL⟩ := hev ⟨hε, by linarith only [hi₆, he₆]⟩
  have hα₀ : 0 < i.1.alpha := (H.scales i.1).alpha_pos
  have hα₁ (j : Fin n) : |i.1.alpha| ≤ i.1.eps ^ Na j := by
    rw [abs_of_pos hα₀]
    refine (hα j i.1.exponent i.1.odd_exponent i.1.abs_exponent_sub_le).trans ?_
    have := pow_pos hε (Na j)
    linarith only [this]
  have hJε : (i.1.eps)⁻¹ ≤ J := by
    have := hrad i.1.exponent i.1.odd_exponent i.1.abs_exponent_sub_le J hJ.symm hα₀
    rwa [pow_one] at this
  have hJ₁ : 1 ≤ J := ((one_le_inv₀ hε).mpr hε₁).trans hJε
  have hL₁ : |i.1.eps ^ 2 * seedTaperEll N Λ aStar| ≤ 1 := by
    rw [abs_of_pos (mul_pos (pow_pos hε 2) hℓ)]
    exact hL
  -- The height is read from the graphs at the radius `r + ε² d`.
  let I : Set ℝ := Ioo (A.left i + 5 / 2) (hi - 5 / 2)
  have hIs : I ⊆ Ioo (A.left i + 1) (hi - 1) := fun r hr ↦ ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hread : A.SeedInnerReading i I J (fun k q ↦ 1 + A.eps (A.base k) ^ 2 * A.seedInnerShift d (T.rise ε₀) k q)
      (outerExactTransitionHeight i.1.eps height) := by
    refine ⟨fun k hk z hz hz₁ ↦ ?_, contDiff_outerExactTransitionHeight i.1.eps hh, periodic_outerExactTransitionHeight hhp, isOpen_Ioo, hIs, hJ⟩
    have hz' : z ∈ A.seedInnerDom k (Ioo (A.left i + 1) (hi - 1)) := ⟨hIs hz.1, hz.2⟩
    have h₁ := heq z.1 hz.1 z.2.1 ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz₁⟩
    have h₂ := hgraph i hi₇ hlink (e i) k hk z hz' hz₁
    have h₃ := hee i k hk z hz' hz₁
    refine h₁.trans (h₂.trans ?_)
    beta_reduce
    rw [h₃, hk]
    rfl
  have hP := H.seedInner_profile hs hw hT hℓ hd (clock_eq N) (hrange i.1 hi₅) hread
    (fun r hr ↦ hr) hit (m := m') hEe
  obtain ⟨fs, fa, fr, fx, fb, fw, hF⟩ := hfun i hi₂ I J isOpen_Ioo hIs hJ fun r hr ↦ by linarith only [hr.1]
  have hR : ∀ k, A.base k = i → ∀ q ∈ A.dom k, q.1.1 ∈ I → 3 / 4 ≤ A.seedInnerShift d (hs.graph.outerChartVel w) k q :=
    fun k hk q hq _ ↦ ht k (by
      change A.eps (A.base k) ≤ t
      rw [hk]
      exact hit) _ (hd.graph_mem hq)
  have hGs := H.contDiff_seedInnerReference hs hw hℓ i
  refine ⟨hread, fun a b ha hb ↦ ?_⟩
  refine outerExactComparison_of_pointBounds hε hnet hread.smooth hread.periodic (fun x ↦ ?_) hGs
    (H.seedInnerReference_periodic hs hw i) (fun _ _ ↦ le_rfl) fun j r hr θ y ↦ ?_
  · rw [outerExactTransitionHeight_rate hh]
    exact mul_ne_zero (pow_ne_zero 2 hε.ne') (hrate _)
  · have hrI : r ∈ I := ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩
    have h₁ := hcapj j A (i := i) (by
      change i.1.eps < ea j
      linarith only [hi₈, he₈, hea j]) (hα₁ j) hL₁ hJε hP hh hrate hGs hR hrI (hF μ (min_le_left _ _) r hrI θ (ρ j (y : Space)))
        (hback j i (hi₉.trans (he₄ j)) I J height hJ₁ hread hh hrate r hrI θ y)
    exact pointBounds_mono h₁ (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ j))
      (Finset.single_le_sum (fun j _ ↦ hCr j) (Finset.mem_univ j)) zero_le_one hε.le

end NLW
