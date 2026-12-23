module

public import NLW.Acoustic.FinalAssemblyFamily
public import NLW.Acoustic.JoinedLinearSeedSolver
public import NLW.Acoustic.SeedLinearizedActual
public import NLW.Acoustic.SeedSourceActualBase
import NLW.Acoustic.FinalAssemblyApprox
import NLW.Acoustic.GraphFullConeMargin
import NLW.Acoustic.RaySeedActualVelocity
import NLW.Acoustic.SeedTrialOpActual
import NLW.Angular.ConeSurface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two operator identities at the fields of the solver

Section 6.5, (2.12), Theorem 3. The fields which are read from the trial ball of the solver of the
seed are limits of smooth joined fields with small localized norms. So the two identities of
`SeedLinearizedActual` apply to the graphs of these fields, under the hypotheses of that module on
the approximation. The radius of the trial ball is `ε ^ Br`, and the exponent `Br` exceeds the
orders `Bs` and `Bl` of the required sizes by a number which depends only on the order `M` and on
the exponent `a` of the bounds of the approximation.

* `seedFixedPoint_trialBase_congr`: the glued base depends only on the values of the approximation
on the unit sphere;
* `seedFixedPoint_sourceCover_apply`: the values of the approximation `seedSourceCover U` at unit
directions;
* `exists_seedFixedPoint_identity_line`: the two identities.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Outer" => ℝ × Slow
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

/-- The glued base of a function on the ball depends only on the values of the approximation at unit
directions. -/
theorem seedFixedPoint_trialBase_congr (α L K ε : ℝ) (g : ℝ → ℝ) {P P' : Cover → ℝ}
    (h : ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), P (θ, κ, (y : Space)) = P' (θ, κ, (y : Space))) (f : Slow → ℝ) :
    seedTrialBase α L K ε g P f = seedTrialBase α L K ε g P' f := by
  funext z
  simp only [seedTrialBase, graphTrialGluedBase, seedSimilarityGraph, outerSimilarityGraph, dampingSeed, h]

/-- At unit directions the function `seedSourceCover U` is `U` in angles of period one. -/
theorem seedFixedPoint_sourceCover_apply (U : Cover → ℝ) (θ : Angles) (κ : ℝ) (y : UnitSphere) :
    seedSourceCover U (θ, κ, (y : Space)) = U ((2 * Real.pi) • θ, κ, (y : Space)) := by
  have h : sphereNormalize (y : Space) = y := by simpa only [one_smul] using sphereNormalize_pos_smul y one_pos
  rw [seedSourceCover, h]

/-- The limit of smooth fields above one height is the limit above every greater height. -/
private theorem approx_mono {q : JoinedParams} {m : ℕ} {i₀ : Option UnitSphere} {low low' r : ℝ}
    {z : ℕ → q.fieldSpace} {f : Slow → ℝ} (h : SeedLinearizedApprox q m i₀ low r z f) (hl : low ≤ low') {r' : ℝ}
    (hr : r ≤ r') : SeedLinearizedApprox q m i₀ low' r' z f :=
  ⟨fun k y => (h.le k y).trans hr, h.cauchy, fun y hy => h.tendsto y (hl.trans_lt hy)⟩

/-- The radius `2 ε ^ Br` is at most `ε ^ (B + c + 2)`. -/
private theorem radius_le {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε ≤ 1 / 2) {B c Br : ℕ} (h : B + (c + 3) ≤ Br) :
    2 * ε ^ Br ≤ ε ^ (B + c + 2) := by
  have h₂ : ε ^ Br ≤ ε ^ (B + c + 2 + 1) :=
    pow_le_pow_of_le_one h₀.le (h₁.trans (by norm_num)) (by omega)
  rw [pow_succ] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg h₀.le (B + c + 2))
  linarith only [h₂, h₃]

/-- Section 6.5, (2.12) and Theorem 3(ii), at the fields of the solver of the seed. Let `M ≥ 10` and
`a ≥ 2`. There is a number `c`, which depends only on `M` and `a`, such that for all `Bs, Bl, Br`
with `Bs + c ≤ Br` and `Bl + c ≤ Br`, all `N ≥ 1`, every wave class, every `ℓ > 0` and all small `ε`
the following holds for the odd `p` of the rounding interval and the parameters `q` with `Ω = (2
π)⁻¹ angularTime N`.

Let `g` be the smooth even radial potential with `g' = v` (`SeedTrialOpProfile`). Let `U` be an
inward correction with the outer representation `A` of order `m + 3` with the exponent `a`, let
`P₁`, in the wave class of order `m`, be its large coefficient on the unit sphere, where `M + 8 ≤ m`
and `57 ≤ m`, and let the approximation `P` be `U` at unit directions, in angles of period one. Let
`1 - ε ^ (1/8) / 2 ≤ low < K`. Assume the hypotheses `SeedTheory` of the solver, with the radius
`ε ^ Br` of the trial ball, and for the readout `rd` its values on the smooth fields above the
height `low`, the regularity `C²` and the bound of the derivatives of order at most two. Then:

* for all small `δ > 0`, every field `f` of the trial ball and all orders `3 ≤ n ≤ 200`, the shifted
operator with the shift   `(n - 1) δ` at the graph of `f` satisfies `ShiftedOperatorIdentity` of
order `M` with small parts of size `ε ^ Bs`, for `κ > low`;
* for every field `f` of a fixed point of the undamped contraction and every height `k'` with
`low ≤ k' < K` above which the   glued base of `f` solves the undamped equation with positive
denominators (`SeedLinearizedSolution`, a hypothesis here),   the data `LineExtensionData` of size
`ε ^ Bl / 2` exist for every radius `0 < S` less than that of `k'`;
* a direction which is transverse to the direction of the clock exists. -/
theorem exists_seedFixedPoint_identity_line (M a : ℕ) (hM : 10 ≤ M) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ Bs Bl Br : ℕ, Bs + c ≤ Br → Bl + c ≤ Br → ∀ {N : ℕ}, 0 < N → ∀ (cW : ℝ) (W : JoinedWaveClass N) (ℓ : ℝ),
    0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
      ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ {m mid c' : ℕ}, M + 8 ≤ m → 57 ≤ m →
      ∀ (U P : Cover → ℝ) (A P₁ : Smooth), SeedTrialOpCorrection (m + 3) a q A → SeedTrialOpRepresents q U A →
        q.IsWave m cW W P₁ → (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z =
          waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K U z) →
        (∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), P (θ, κ, (y : Space)) = U ((2 * Real.pi) • θ, κ, (y : Space))) →
      ∀ low : ℝ, 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low → low < q.K → ∀ {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d b : ℝ}
        (h : JoinedParams.SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d b)
        (rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)),
        (∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low) →
          graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z =
            (q.readBall (v : Ball × Smooth) : Slow → ℝ) z) →
        (∀ u, ContDiff ℝ 2 (graphTrialSeedLift (rd u))) →
        (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) →
        (∃ cap' > (0 : ℝ), ∀ δ ∈ Ioc 0 cap', ∀ f ∈ dampingTrialFields h.solver rd, ∀ (n : Order) (r : ℕ),
          q.ShiftedOperatorIdentity P₁ M r (q.ε ^ Bs) (hyperboloidRadiusOf (levelRadius (q.α * q.L) low)) q.α δ
            (((n.val - 1 : ℕ) : ℝ) * δ) stdBasis (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f))) ∧
        (∀ (e : ℝ × ℝ), ∀ f ∈ finalAssemblyFixedFields h.solver rd, ∀ k', low ≤ k' → k' < q.K →
          SeedLinearizedSolution q k' g P f → ∀ S, 0 < S → S < levelRadius (q.α * q.L) k' →
          LineExtensionData q P₁ e q.α S (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
            (fun s : ST => seedTrialBase q.α q.L q.K q.ε g P f (s.1 • q.ε⁻¹ • q.Ω, s.2)) (q.ε ^ Bl / 2)) ∧
        ∃ e : ℝ × ℝ, planarDet q.lineDirection e ≠ 0 := by
  obtain ⟨c₁, h₁⟩ := exists_seedLinearized_shiftedOperatorIdentity_actual M a hM ha
  obtain ⟨c₂, h₂⟩ := exists_seedLinearized_lineExtensionData_actual a ha
  refine ⟨max c₁ c₂ + 3, fun Bs Bl Br hBs hBl {N} hN cW W ℓ hℓ => ?_⟩
  have hc₁ : Bs + (c₁ + 3) ≤ Br := (by omega : Bs + (c₁ + 3) ≤ Bs + (max c₁ c₂ + 3)).trans hBs
  have hc₂ : Bl + (c₂ + 3) ≤ Br := (by omega : Bl + (c₂ + 3) ≤ Bl + (max c₁ c₂ + 3)).trans hBl
  filter_upwards [h₁ Bs cW W ℓ 1 hℓ, h₂ Bl cW W ℓ 1 hℓ, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with ε h₁ h₂ hε p hp hpε q hεq hℓq hα hΩ g hg m mid c' hm hm' U P A P₁ hA hU hwave hP₁ hP low hlow hlowK y₀ Ev Ed
      src chirp cap t t' d b h rd hval hsm hbound
  obtain ⟨-, hΩ₀, hΩ₁⟩ := raySeed_velocity hN hΩ
  have hl : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hK := q.K_pos
  have hl₁ : q.α * q.L < 1 := by
    have h₃ := q.mul_L_mul_lt (κ := 1) (by linarith only [q.one_le_K])
    rwa [mul_one] at h₃
  have hlow₀ : 0 < low := by
    have h₃ : ε ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.1.le (hε.2.trans (by norm_num)) (by norm_num)
    linarith only [h₃, hlow]
  have hbase (f : Slow → ℝ) := seedFixedPoint_trialBase_congr q.α q.L q.K q.ε g
    (P' := fun x => U ((2 * Real.pi) • x.1, x.2)) hP f
  have hradius : 2 * q.ε ^ Br = 2 * ε ^ Br := by rw [hεq]
  refine ⟨⟨ε ^ (Bs + c₁ + 2) / 200, by have := hε.1; positivity, ?_⟩, ?_, ?_⟩
  · rintro δ hδ f ⟨v, hv, rfl⟩ n r
    obtain ⟨z, hz⟩ := h.exists_seedLinearizedApprox hm hlow₀ hval hbound hv
    rw [hbase, show q.ε ^ Bs = ε ^ Bs by rw [hεq]]
    exact h₁ p hp hpε q hεq hℓq hα hΩ₀ g hg U A P₁ (hA.of_le (by omega)) hU (hwave.seedTrialOp_of_le (by omega)) hP₁
      low hlow hlowK _ z _ (approx_mono hz le_rfl (hradius.trans_le (radius_le hε.1 hε.2 hc₁))) (hsm _) δ hδ n r
  · rintro e f ⟨v, hv, -, rfl⟩ k' hk hkK hsol S hS hSk
    obtain ⟨z, hz⟩ := h.exists_seedLinearizedApprox hm' hlow₀ hval hbound hv
    have hsol' : SeedLinearizedSolution q k' g (fun x => U ((2 * Real.pi) • x.1, x.2)) _ :=
      ⟨by rw [← hbase]; exact hsol.spacelike, by rw [← hbase]; exact hsol.slope,
        by rw [← hbase]; exact hsol.equation⟩
    rw [hbase, show q.ε ^ Bl = ε ^ Bl by rw [hεq]]
    exact h₂ p hp hpε q hεq hℓq hα hΩ₀ hΩ₁ g hg U A P₁ (hA.of_le (by omega)) hU (hwave.seedTrialOp_of_le (by omega)) hP₁
      k' (hlow.trans hk) hkK _ z _ (approx_mono hz hk (hradius.trans_le (radius_le hε.1 hε.2 hc₂))) (hsm _) hsol' e S _
        hS.le hSk (one_lt_conditionalBlowupRadius (one_lt_fullConeSimilarityRadius q.alpha_pos q.L_pos hl₁)).le
  · refine ⟨(0, 1), ?_⟩
    have h₃ : planarDet q.lineDirection (0, 1) = 2 * Real.pi * (q.ε⁻¹ * q.Ω.1) := by
      simp only [planarDet, JoinedParams.lineDirection, Prod.smul_fst, smul_eq_mul]
      ring
    rw [h₃]
    exact mul_ne_zero (by positivity) (mul_ne_zero (inv_ne_zero q.eps_pos.ne') hΩ₁)

end NLW
