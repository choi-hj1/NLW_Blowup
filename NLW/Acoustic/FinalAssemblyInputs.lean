module

public import NLW.Acoustic.FinalAssemblyBase
public import NLW.Acoustic.JoinedLinearSeedRead
public import NLW.Acoustic.JoinedLinearSeedTrial
public import NLW.Acoustic.ShiftedSolvesActual
public import NLW.Radial.JoinedLinearBasicEstimate
import NLW.Acoustic.FinalAssemblySolver
import NLW.Acoustic.JoinedLinearSeedLocalBounds
import NLW.Radial.JoinedLinearMainExists
import NLW.Radial.PrincipalSmallBallFinal
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Inputs 1 and 2 of `GraphJoinFourInputs`, with the order of the parameters of the paper

Proposition 6.1, Corollary 6.4 and Theorem 3(i). The base family with its base inputs and the
shifted solves are obtained together, in the form which the final assembly needs.

* The thresholds for `N₀` and `N` and the exponents of the linear theory come before `N`, `ℓ`
  and all constants of the comparisons, which may depend on `N`, `ℓ` and `R₀`.
* The class of waves `w` is chosen after the accuracies `N₁, N₂, N₃`, since the number of
  terms of the expansion of `P₁` depends on them.
* The exponent `Br` of the radius of the trial ball may be any number above a threshold `Br₀`, chosen
  after `N₁, N₂, N₃`, since the fields of the ball have to be smaller than `ε ^ N₃`.
* The radius `ε ^ Br` of the trial ball is smaller than any prescribed power, since the
  operators of the trial fields occur in Inputs 2 and 3, and the jets of the fields in Input 4.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

universe u₁ u₂

open JoinedParams in
/-- Section 3.2, (2.5), Proposition 6.1, Corollary 6.4 and Theorem 3(i): Inputs 1 and 2 of
`GraphJoinFourInputs` for one base family with the properties `FinalAssemblyFamily`.

The orders `32 ≤ mid ≤ m`, `trialPhaseBallOrder 2 + 14 ≤ M ≤ m`, the constant `cW`, the loss `c'` of
the trial operators and a number `B'` are fixed first. Then there are exponents
`c, Br₀, c'', Bs` and thresholds `N₀min`, `Nmin`, with `c' + Bs + B' < Br₀`. After them come `N₀`, `N`, `ℓ`, the
net of caps, the orders `n₁`, `k'` and all constants of the comparisons and of the bounds;
then the exponents `N₁, N₂, N₃` of the comparisons; then any `Br ≥ Br₀`; then the class of waves `w`; and then
`ε` and the rounded odd exponent `p`. For every normalized radial background `g` and all
parameters `q` the following is assumed:

* `P₁` is in the wave class of order `m`; `SeedTrialBounds` for the operators of the trial
  fields of size `ε ^ Br`, with the loss `ε ^ (-c')`, and a source of size at most
  `ε ^ (Br + c + 1)`;
* `9 / 10 ≤ low < K / 2`; the approximation `P` has `k'` derivatives off the polar axis for
  `low < κ < K` and period one, and its seed has radial derivative at least
  `c₃ / max 1 κ` and first jet at most `T / ε ^ N₄` for `low < κ < 3K/2`;
* for the readout `rd`: the residual slots `SeedCoreResidualSlots`; for the seed of every
  fixed point of the undamped contraction, `FinalAssemblyComparison` with a given property
  `Φ` of the undamped graph; and, for all
  small damping, all trial fields and all orders `3 ≤ n ≤ 200`, the identity
  `ShiftedOperatorIdentity` with small parts of order `M` and size `ε ^ Bs` at the points of null
  height above `low`.

Then there is one family `seedDampingBase` with the limit in `C⁴⁸` and the properties
`FinalAssemblyFamily` and `FinalAssemblyPassage`, and for all small `δ > 0` it has the base inputs with one margin
and the shifted solves. -/
theorem exists_eventually_finalAssembly_inputs {m mid M : ℕ} (h₃₂ : 32 ≤ mid) (hmid : mid ≤ m)
    (hM : trialPhaseBallOrder 2 + 14 ≤ M) (hMm : M ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) (c' B' : ℕ) :
    ∃ c Br₀ c'' Bs N₀min Nmin : ℕ, c' + Bs + B' + 1 ≤ Br₀ ∧
      ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ ℓ : ℝ, 0 < ℓ →
      ∀ {n : ℕ} {pole : Fin n → UnitSphere} {η : Fin n → Space → UnitSphere}, OuterExactNet pole η →
      ∀ {n₁ k' : ℕ}, 12 ≤ n₁ → dampingCoreOrder ≤ 2 * (n₁ - 1) → 4 * n₁ + 20 ≤ k' → k' + 3 ≤ mid →
      ∀ {C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ : ℝ}, 0 < C₁ → 0 < C₂ → 0 < μ₁ → 0 < μ₂ → 1 ≤ R₀ → R₀ < R₁ →
      ∀ {e : ℕ}, 1 ≤ e → ∀ {Hg B Bo c₃ T c₀ C₀ A₀ : ℝ} (N₄ : ℕ), 0 ≤ Hg → 0 < B → 0 < Bo → 0 < c₃ →
        0 ≤ T → 0 < c₀ → 0 ≤ C₀ →
      ∃ N₁ N₂ N₃ : ℕ, ∀ Br ≥ Br₀, ∀ w : JoinedWaveClass N, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
        |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        ∀ g : ℝ → ℝ, FinalAssemblyRadial (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) g →
          ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
          ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ (y₀ : UnitSphere)
            (Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀))
            (src chirp : q.SupSource m y₀) (Md d b : ℝ),
            SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp (q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) Md
              (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) d b → ‖src‖ ≤ q.ε ^ (Br + c + 1) →
          ∃ cap > (0 : ℝ), ∃ h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp (q.ε ^ Br) cap
              (q.ε⁻¹ ^ c'' * q.ε ^ Br) (q.ε⁻¹ ^ c'' * q.ε ^ Br) d b,
          ∀ (low : ℝ) (P : Cover → ℝ), 9 / 10 ≤ low → low < q.K / 2 →
            (∀ x : Cover, x.2.1 ∈ Ioo low q.K → x.2.2 ≠ 0 → ContDiffAt ℝ k' P x) →
            (∀ i : Fin 2, ∀ x : Cover,
              P (x.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, x.2) = P x) →
            (∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * q.K), ∀ (y : UnitSphere)
              (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
              let a := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L))
                (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P θ) 0 κ y e)
              c₃ / max 1 κ ≤ a.1 ∧ ‖a‖ ≤ T / q.ε ^ N₄) →
            ∀ {J : Type u₁} (Y : J → Type u₂) [∀ j, TopologicalSpace (Y j)]
              [∀ j, MeasurableSpace (Y j)] [∀ j, OpensMeasurableSpace (Y j)]
              (mY : (j : J) → Measure (Y j)) [∀ j, (mY j).IsOpenPosMeasure]
              (Φ : (ℝ × Angles × Space → ℝ) → Prop),
            ∃ rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus[1,1] × Space → ℝ),
              (∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low) →
                graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z =
                  (q.readBall v.1 : Slow → ℝ) z) ∧
              (∀ u, ContDiff ℝ k' (graphTrialSeedLift (rd u))) ∧
              (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
                ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) ∧
              (SeedCoreResidualSlots h.solver (q.fieldJet m (some y₀)) rd q.α q.L q.K q.ε low q.Ω g P Y
                  mY →
                (∀ u₀ ∈ h.solver.ball, h.solver.operator 0 u₀ u₀ = h.solver.inject h.solver.source →
                  FinalAssemblyComparison pole η n₁ e N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ Hg
                    q.ε q.α q.L q.K low c₀ C₀ A₀ q.Ω Φ (dampingSeed q.α q.L q.K q.ε (seedRadialPotential q.α q.L g)
                      P (graphTrialSeedLift (rd (h.solver.mid u₀))))) →
                ∀ e₀ : OrthonormalBasis (Fin 3) ℝ Space,
                (∃ cap > (0 : ℝ), ∀ δ ∈ Ioc 0 cap, ∀ f ∈ dampingTrialFields h.solver rd, ∀ n : Order,
                  q.ShiftedOperatorIdentity P₁ M (trialPhaseBallOrder (n.val - 1) + 14) (q.ε ^ Bs)
                    (hyperboloidRadiusOf (levelRadius (q.α * q.L) low)) q.α δ
                      (((n.val - 1 : ℕ) : ℝ) * δ) e₀
                        (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f))) →
                ∃ (cap : ℝ) (fb : ℝ → Slow → ℝ) (Gc : ℝ → Cover → ℝ),
                  1 < fullConeSimilarityRadius q.α q.L ∧
                  GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω)
                    (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
                    (seedDampingBase q.α q.L q.K q.ε g fb Gc) ∧
                  (∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
                    GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ (fullConeSimilarityRadius q.α q.L) η
                        (seedDampingBase q.α q.L q.K q.ε g fb Gc δ) ∧
                      GraphJoinShiftedSolves p (q.ε⁻¹ • q.Ω) 1 1 δ (fullConeSimilarityRadius q.α q.L)
                        (seedDampingBase q.α q.L q.K q.ε g fb Gc δ)) ∧
                  FinalAssemblyFamily q.ε q.α q.L q.K low c₀ C₀ A₀ cap q.Ω g P fb Gc
                    (dampingTrialFields h.solver rd) (finalAssemblyFixedFields h.solver rd) ∧
                  FinalAssemblyPassage Φ q.K cap Gc) := by
  obtain ⟨c₄, hloc⟩ := exists_eventually_seedLocalBounds
  have hap : SeedLinearTheory m cW := exists_joinedLinearAt basicBallPart m (h₃₂.trans hmid) hcW
  obtain ⟨Bs, N₀min', Nmin', hshift⟩ := exists_eventually_graphJoinShiftedSolves basicBallPart hM hcW
  obtain ⟨c, Br₀, N₀min, Nmin, hBr, h⟩ := exists_eventually_finalAssembly_seedTheory h₃₂ hmid hap
    (max c' (c₄ + 1) + Bs + B')
  refine ⟨c, Br₀, max c' (c₄ + 1) + Bs + B', Bs, max N₀min N₀min', max Nmin Nmin',
    le_trans (by have := le_max_left c' (c₄ + 1); omega) hBr, fun N₀ hN₀ N hN ℓ hℓ => ?_⟩
  intro n pole η hnet n₁ k' hn₁ hk hkk hkm C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ hC₁ hC₂ hμ₁ hμ₂ hR₀ hR₁ e he Hg B Bo
    c₃ T c₀ C₀ A₀ N₄ hHg hB hBo hc₃ hT hc₀ hC₀
  have hkc : dampingCoreOrder ≤ k' := hk.trans (by omega)
  obtain ⟨N₁, N₂, N₃, hbase⟩ := eventually_finalAssembly_family_of_comparison
    (A := A₀) (M₁ := M₁) hnet hn₁ hk hkk hC₁ hC₂ hμ₁ hμ₂ hR₀ hR₁ he hHg zero_le_one N₄ hℓ hB.le hBo.le hc₃
      hT hc₀ hC₀
  refine ⟨N₁, N₂, N₃, fun Br hBr' w => ?_⟩
  have hBr₄ : c₄ + 2 ≤ Br := by
    have := le_max_right c' (c₄ + 1)
    omega
  filter_upwards [h N₀ ((le_max_left _ _).trans hN₀) N ((le_max_left _ _).trans hN) Br hBr' w ℓ hℓ, hbase,
    eventually_seedCoreEstimatesOrder hB hBo, hloc k' 2 hℓ,
    hshift N₀ ((le_max_right _ _).trans hN₀) N ((le_max_right _ _).trans hN) w ℓ hℓ]
    with ε hε hbase hcore hloc hshift
  intro p hp hpr g hg
  rintro q rfl rfl hα hqN P₁ hP y₀ Ev Ed src chirp Md d b hb hsrc
  have hε₀ : 0 < q.ε⁻¹ := inv_pos.2 q.eps_pos
  have hr₀ : 0 ≤ q.ε ^ Br := pow_nonneg q.eps_pos.le Br
  have hexp : q.ε⁻¹ ^ c' * q.ε ^ Br ≤ q.ε⁻¹ ^ (max c' (c₄ + 1) + Bs + B') * q.ε ^ Br :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ((one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le)
      (((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))) hr₀
  obtain ⟨cap, hcap, hth⟩ := hε p hp hpr q rfl rfl hα hqN P₁ hP y₀ Ev Ed src chirp Md d b
    (hb.mono (mul_nonneg (pow_nonneg hε₀.le _) hr₀) hexp hexp hexp) hsrc
  refine ⟨cap, hcap, hth, fun low P hlow hlow' hPs hPp hjet J Y _ _ _ mY _ Φ => ?_⟩
  have hv := finalAssembly_velocity_le N
  rw [← hP.velocity] at hv
  have hΩ : ‖q.Ω‖ ≤ 1 := max_le hv.1 hv.2
  have hlow₀ : 0 < low := by linarith
  have hρ : Real.sinh (radialXi q.α q.L low) < q.seedCoreRadius :=
    Real.sinh_lt_sinh.2 (radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos (by norm_num) (by linarith))
  have hbounds := hloc p hp hpr q rfl rfl hα (by linarith [hv.1, hv.2]) (m := m) (mid := mid)
    (by omega) hkm y₀
  have hest := hcore q rfl hΩ hBr₄ hkc hth (by linarith) (by linarith [q.K_pos]) hρ.le hbounds hPs hPp
  have hfin := hbase p hp hpr g hg (q.fieldJet m (some y₀)) hth.solver low q.seedCoreRadius q.Ω P q.seedValue hv.1 hv.2
  rw [← hα] at hfin
  obtain ⟨rd, h₁, h₂, hrdb, h₃⟩ := hfin hlow₀ hlow' hρ hest hjet Y mY Φ
  refine ⟨rd, fun v z hz => (h₁ v z hz).trans (congrFun (q.lift_seedValue v) z), h₂, hrdb,
    fun slots hout e₀ hid => ?_⟩
  obtain ⟨cap', fb, Gc, hR, hlim, hinputs, hfam, hpass⟩ := h₃ slots hout
  obtain ⟨δ₁, hδ₁, hsolves⟩ := hshift p hp hpr q rfl rfl hα hqN P₁ (hP.finalAssembly_of_le hMm)
    low g P fb Gc (dampingTrialFields hth.solver rd) e₀ hlow₀ hlim hinputs hfam.shiftedSolvesBaseData hid
  obtain ⟨η', hη', δ₂, hδ₂, hinputs⟩ := hinputs
  exact ⟨cap', fb, Gc, hR, hlim, ⟨η', hη', min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ =>
    ⟨hinputs δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩,
      hsolves δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩⟩⟩, hfam, hpass⟩

end NLW
