module

public import NLW.Acoustic.FinalAssemblyData
public import NLW.Acoustic.SeedResidualFinalInstance
public import NLW.Acoustic.SeedSourceActualFinal
public import NLW.Acoustic.SeedTrialOpTotal
import NLW.Acoustic.BaseFamilySeedEstSource
import NLW.Acoustic.SeedChirpSourceActual
import NLW.Acoustic.SeedLinearizedLevel
import NLW.Acoustic.SeedLinearizedOuterPoint
import NLW.Acoustic.SeedTrialOpActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The operators and the sources of the seed for the actual histories

Section 6.1 and Section 6.5. For one inward history with its layer, one correction `U`, one outer
representation of `U` and one large coefficient `P₁`, this file collects the wave class of `P₁`, the
operators of the trial fields with their bounds, the source of the seed and the source of the
damping, with their values, and the regularity and the first jet of the approximation.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The data of the seed at fixed parameters for a correction `U` of the radial background, a height
`low` and a center `y₀`: the outer representation of `U`, the large coefficient `P₁` of `U` in the wave
class `w`, the operators of the trial fields as limits of those of smooth fields, with their bounds in
the trial ball of radius `ε ^ Br`, the source of size `ε ^ A` and the source of the damping with the
values of the two prescriptions above `low`, and the regularity, the periods and the first jet of the
approximation `seedSourceCover U`. This is a definition, not an assertion. -/
structure FinalAssemblyCore (o : FinalAssemblyOrders) {N : ℕ} (w : JoinedWaveClass N) (a Br A : ℕ)
    (g : ℝ → ℝ) (q : JoinedParams) (U : Cover → ℝ) (low : ℝ) (y₀ : UnitSphere) where
  outer : Smooth
  P₁ : Smooth
  correction : SeedTrialOpCorrection (o.m + 3) a q outer
  represents : SeedTrialOpRepresents q U outer
  value : ∀ z : Outer, ‖z.2.2‖ = 1 →
    (P₁ : Outer → ℝ) z = waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K U z
  wave : q.IsWave o.m joinedConePrincipalConstant w P₁
  wave_base : SeedTrialOpWaveBase (o.m + 2) a q outer P₁
  trialOp : q.FieldSlots o.m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)
  dampingOp : q.FieldSlots o.m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)
  trial_limit : SeedTrialOpIsLimit q o.m y₀ (q.ε ^ Br) (seedTrialOpTotal q g outer P₁) trialOp
  damping_limit : SeedTrialOpIsLimit q o.m y₀ (q.ε ^ Br) (seedTrialOpTotalDamping q g outer) dampingOp
  source : q.sourceSpace
  chirp : q.sourceSpace
  source_value : SeedResidualFinalSourceValue q low source (seedInputsBallSource q.α q.ε 0 g stdBasis)
    (seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω (seedRadialPotential q.α q.L g) (seedSourceCover U))
  chirp_value : SeedResidualFinalSourceValue q low chirp (seedEstBallChirp q.α q.ε g stdBasis)
    (seedEstOuterChirp q.α q.L q.K q.ε q.Ω (seedRadialPotential q.α q.L g) (seedSourceCover U))
  source_le : ‖q.seedSourceOf o.m y₀ source‖ ≤ q.ε ^ A
  size : ℝ
  lip : ℝ
  bound : ℝ
  trial : JoinedParams.SeedTrialBounds q o.le_mid o.mid_le y₀ trialOp dampingOp
    (q.seedSourceOf o.m y₀ chirp) (q.ε ^ Br) (q.ε⁻¹ ^ o.loss * q.ε ^ Br) size
      (q.ε⁻¹ ^ o.loss * q.ε ^ Br) (q.ε⁻¹ ^ o.loss * q.ε ^ Br) lip bound
  approx_smooth : ∀ x : Cover, x.2.1 ∈ Ioo low q.K → x.2.2 ≠ 0 → ContDiffAt ℝ o.k (seedSourceCover U) x
  approx_periodic : ∀ i : Fin 2, ∀ x : Cover,
    seedSourceCover U (x.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, x.2) = seedSourceCover U x
  approx_jet : ∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * q.K), ∀ (y : UnitSphere)
    (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
    let a := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L))
      (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) (seedSourceCover U) θ) 0 κ y e)
    1 / 2 / max 1 κ ≤ a.1 ∧ ‖a‖ ≤ 517

namespace SeedTaperHistory

/-- Section 6.1 and Section 6.5: the data `FinalAssemblyCore` exist for every inward history `H`
with a layer `Q` which have the properties `SeedSourceData` of order `m`, for the normalized radial
background `g` and every height `low` above `1 + ε² (M₁ log (1/ε) + C₀ + 1)`. The exponents `a` and
`c'` depend only on the orders `m` and `mid`, and it is assumed that `c' ≤ o.loss`. The wave class
depends on the history and on the family `Bd` of its bounds, but not on `Br`, `A`, `M₁`, `C₀`.
-/
theorem exists_finalAssemblyCore {m mid : ℕ} (h₁ : 32 ≤ mid) (h₂ : mid + 7 ≤ m) : ∃ a c' : ℕ, 2 ≤ a ∧
    ∀ o : FinalAssemblyOrders, o.m = m → o.mid = mid → c' ≤ o.loss → ∀ {N Λ : ℕ}, 56033280 ≤ N → ∀ {hN₀ : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
      (H : SeedTaperHistory hN₀ hΛ aStar d r), 0 < d → 0 < seedTaperEll N Λ aStar →
      ∀ {Bd : ℕ → ℕ → ℕ → ℕ → ℝ}, (∀ n j b s, 0 ≤ Bd n j b s) → ∃ w : JoinedWaveClass N,
      ∀ Br : ℕ, o.loss + 1 ≤ Br → ∀ (N₀ A : ℕ) (W : JoinedWaveClass N) {M₁ C₀ : ℝ}, 0 ≤ M₁ → 0 ≤ C₀ →
      ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ Q : Cover → ℝ,
        H.SeedSourceData o.m a N₀ A Bd W M₁ C₀ u Q → ∀ q : JoinedParams, H.SeedSourceMatch u q →
        q.N₀ = N₀ → ∀ g : ℝ → ℝ, FinalAssemblyRadial q.α q.L q.K g → q.v = deriv g →
        ∀ low : ℝ, 1 + u.eps ^ 2 * (M₁ * Real.log u.eps⁻¹ + C₀ + 1) ≤ low → low < q.K →
        ∀ y₀ : UnitSphere, Nonempty (FinalAssemblyCore o w a Br A g q (H.seedSourceSum u Q) low y₀) := by
  obtain ⟨a, c', ha, hsd⟩ := exists_eventually_seedTrialBounds_of_history (m := m) h₁ (by omega) h₂
  refine ⟨a, c', ha, fun o hom homid hc {N Λ} hN {hN₀ hΛ aStar d r} H hd hℓ {Bd} hBd ↦ ?_⟩
  subst hom homid
  obtain ⟨w, hw⟩ := hsd hN hΛ hN₀ r hBd (zero_le_one (α := ℝ))
  refine ⟨w, fun Br hBr N₀ A W {M₁ C₀} hM₁ hC₀ ↦ ?_⟩
  obtain ⟨η₁, hη₁, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hw Br (by omega) _ hℓ)
  obtain ⟨η₂, hη₂, hch⟩ := H.exists_seedChirpSource hℓ a
  replace hη₁ : 0 < η₁ := hη₁
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun u hu Q hdat q hm hN₀' g hg hv low hlow hlowK y₀ ↦ ?_⟩
  have hprof : SeedTrialOpProfile q g := ⟨hg.smooth, hg.even, hv.symm⟩
  have hε := q.eps_pos
  have hε₁ := q.eps_lt_one
  have hα := q.alpha_pos
  have hL := q.L_pos
  have hα₁ : q.α < 1 := q.alpha_lt.trans (by norm_num)
  have hαL : q.α * q.L < 1 := by
    have h := q.mul_L_mul_lt (κ := 1) (by linarith only [q.one_le_K])
    rwa [mul_one] at h
  have hrad : q.S * u.eps = u.radius := by
    rw [← hm.radius, seedLinearized_nullSphereRadius_eq q, hm.eps, mul_comm]
  have hS : 1 ≤ q.S := by
    refine le_of_mul_le_mul_right ?_ u.eps_pos
    rw [one_mul, hrad]
    exact (H.scales u).eps_le_one.trans (H.one_le_radius u)
  have hlow₁ : 1 ≤ low := by
    refine le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ?_)) hlow
    have h : 0 ≤ Real.log u.eps⁻¹ := Real.log_nonneg ((one_le_inv₀ u.eps_pos).2 (hm.eps ▸ hε₁.le))
    positivity
  have hu₁ : u.eps ∈ Ioo 0 η₁ := ⟨u.eps_pos, hu.trans_le (min_le_left _ _)⟩
  have hev' := hev hu₁
  obtain ⟨Ao, P₁, hA, hU, hP, hwave, hwbase, hlast⟩ := hev' u.exponent u.odd_exponent
    u.abs_exponent_sub_le q hm.eps hm.ell hm.alpha hm.omega (a := u.start) (aStar := aStar)
    (J := u.radius) (D := u.packetScale) (d := d) rfl (by rw [hm.alpha]; rfl) rfl hd (H.packet u)
    (H.profile u) (H.stage u) u.lossScale H.coeff _ (H.history u) hdat.history r le_rfl Q
    (hdat.layer hS hrad)
  obtain ⟨Ev, Ed, hEv, hEd, hbd⟩ := hlast g hprof y₀
  obtain ⟨hs₀, hle, hval⟩ := hdat.source q hm hN₀' Ao hA hU low hlow
  obtain ⟨s₁, hs₁, hball, hout⟩ := hch u (hu.trans_le (min_le_right _ _)) Q hdat.smooth q hm
    (k := o.m + 3) (by omega) Ao hA hU g hprof
  obtain ⟨b, hb⟩ := hbd (q.seedSourceOf o.m y₀ ⟨s₁, hs₁⟩)
  have hgap := hyperboloidReferenceHeight_spacelike (hg.smooth.of_le (by simp)) hg.even
    (W₀ := q.α) fun t ht ↦ radial_slope_gap hα hα₁ (by
      have h := hg.slope.odd 0
      rw [neg_zero] at h
      linarith only [h]) hg.range ht
  have hpow : q.ε⁻¹ ^ c' * q.ε ^ Br ≤ q.ε⁻¹ ^ o.loss * q.ε ^ Br :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ((one_le_inv₀ hε).2 hε₁.le) hc) (pow_nonneg hε.le _)
  have hstart : u.start ≤ low := ((H.start_mem u).2.le).trans hlow₁
  exact ⟨{
    outer := Ao
    P₁ := P₁
    correction := hA
    represents := hU
    value := hP
    wave := hwave
    wave_base := hwbase
    trialOp := Ev
    dampingOp := Ed
    trial_limit := hEv
    damping_limit := hEd
    source := ⟨_, hs₀⟩
    chirp := ⟨s₁, hs₁⟩
    source_value := ⟨fun y hy _ ↦ (seedInputsBallSource_zero_eq_zero hα hα₁ hL hαL hg.smooth hg.even
      hg.ode hgap stdBasis hy).symm, fun y h₁ h₂ e he ↦ by
        rw [← mul_comm q.ε]
        exact hval g hprof y h₁.le h₂ e he⟩
    chirp_value := ⟨fun y _ _ ↦ hball y, fun y h₁ h₂ e he ↦ hout y (hlow₁.trans_lt h₁) h₂ e he⟩
    source_le := hle y₀
    size := _
    lip := _
    bound := b
    trial := hb.mono (by positivity) hpow hpow hpow
    approx_smooth := fun x hx hx' ↦ (hdat.smooth x (hstart.trans_lt hx.1) hx').of_le (by simp)
    approx_periodic := hdat.periodic
    approx_jet := hdat.first q hm g hprof low hstart }⟩

end SeedTaperHistory

end NLW
