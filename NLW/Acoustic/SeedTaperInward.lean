module

public import NLW.Acoustic.SeedTaperSlowParts
public import NLW.Acoustic.SeedTaperRadialJets
public import NLW.Acoustic.SeedTaperPhysical
public import NLW.Acoustic.BaseFamilySeedEstInward
public import NLW.Angular.InwardRadialReplacement
import all NLW.Acoustic.SeedTaperPhysical
import all NLW.Angular.InwardSpherePatch
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward potential of a history in the charts

Section 3.4, (3.31), Proposition 3.9. The potential `G^in` of the last stage of a history on the
cover of the outer chart, before the radial taper: the radial potential plus the patched correction.
In the scaled variable `x = (κ - 1)/ε` it is the radial potential plus `ε²` times the sum of the
coefficients, and its null velocity is computed from this formula.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The radial potential `G_b`, zero at `κ = 1`. -/
@[expose] def radialPotential (u : H.Index) : ℝ → ℝ :=
  inwardRadialPotential u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) (H.slope u)

/-- The inward potential on the cover of the outer chart, before the radial taper. -/
@[expose] def inward (u : H.Index) (q : Cover) : ℝ :=
  H.radialPotential u q.2.1 +
    seedInwardCorrection (H.packet u) (H.stage u r) (incidentLabels hN hΛ) r u.eps q

/-- The sum of the fast coefficients in a packet chart. -/
@[expose] def fastSum (u : H.Index) (k : Fin (H.packet u).count) (q : Lift) : ℝ :=
  ∑ m ∈ Finset.range (r + 3), u.eps ^ m * H.fastPart m u k q

/-- The sum of the slow coefficients. -/
@[expose] def slowSum (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  ∑ m ∈ Finset.range (r + 1), k.1.eps ^ m * H.slowPart m k q

/-- The correction of the radial potential divided by `ε²`, in the scaled variable. -/
@[expose] def correction (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  H.slowSum k q + H.family.taper k q * H.family.onPackets H.fastSum k q

/-- The inward potential in a chart as a function of `κ`. -/
@[expose] def potential (k : H.family.ChartIndex) (p : Lift) : ℝ :=
  H.family.atlas.coverPull H.inward k p

/-- (3.31): the inward potential in the scaled variable. -/
theorem potential_eq {k : H.family.ChartIndex} {q : Lift} (hy : q.1.2 ∈ H.family.atlas.disk k) :
    H.potential k ((1 + k.1.eps * q.1.1, q.1.2), q.2) =
      H.radialPotential k.1 (1 + k.1.eps * q.1.1) + k.1.eps ^ 2 * H.correction k q := by
  have he := k.1.eps_pos.ne'
  have hP : ((incidentLabels hN hΛ).P : ℝ) = 10 * (N : ℝ) := by
    rw [(incidentLabels hN hΛ).P_eq]
    push_cast
    ring
  let v := H.family.atlas.point k q.1.2
  let θ := q.2 - ((Λ : ℝ) / (10 * (N : ℝ)) / k.1.eps) • q.1.2
  change H.radialPotential k.1 (1 + k.1.eps * q.1.1) +
    seedInwardCorrection (H.packet k.1) (H.stage k.1 r) (incidentLabels hN hΛ) r k.1.eps
      (θ, 1 + k.1.eps * q.1.1, (v : Space)) = _
  refine congrArg (H.radialPotential k.1 (1 + k.1.eps * q.1.1) + ·) ?_
  have h1 : seedInwardCorrection (H.packet k.1) (H.stage k.1 r) (incidentLabels hN hΛ) r k.1.eps
      (θ, 1 + k.1.eps * q.1.1, (v : Space)) = (H.stage k.1 r).sphereCorrection (H.packet k.1)
        (incidentLabels hN hΛ) r k.1.eps (1 + k.1.eps * q.1.1, (v : Space), θ) :=
    physicalCorrection_smul _ _ _ _ _ _ _ _
  have hx : (1 + k.1.eps * q.1.1 - 1) / k.1.eps = q.1.1 := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ he]
  rw [h1, correction, ← H.family.patchSum_eq H.fastSum hy, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [sphereSlow, slowSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change k.1.eps ^ (m + 2) * H.slowPart m k q = _
    ring
  · simp only [SeedTaperPacketFamily.patchSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [sphereTaperedFast, sphereChartFast, fastSum, hP, hx]
    refine Eq.trans ?_ (mul_left_comm _ _ _)
    refine congrArg₂ (· * ·) rfl ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, ← pow_add, add_comm 2 m]
    rfl

/-- Smoothness of the inward potential on the cover over the inward slab. -/
theorem inward_contDiffAt (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) {q : Cover}
    (hq : u.start < q.2.1) : ContDiffAt ℝ ∞ (H.inward u) q := by
  have ha : 0 < u.start := lt_of_lt_of_le (by norm_num) (H.start_mem u).1
  have hκ : 0 < q.2.1 := ha.trans hq
  have h1 : ContDiffAt ℝ ∞ (H.radialPotential u) q.2.1 :=
    (contDiffOn_inwardRadialPotential (H.scales u).alpha_pos
      (mul_pos (pow_pos u.eps_pos 2) hℓ) (H.slope_smooth u).1).contDiffAt (Ioi_mem_nhds hκ)
  have h2 : ContDiffOn ℝ ∞ ((H.stage u r).physicalCorrection (H.packet u) (incidentLabels hN hΛ)
      r u.eps) (inwardSphereDomain u.start) :=
    (H.stage u r).contDiffOn_physicalCorrection _ _ _ _ fun k j hj ↦
      ((H.history u).bounds r le_rfl).rapid_sphere_fast (H.packet u) (H.stage u r) ha.le k hj
  have hc : ContDiff ℝ ∞ (seedInwardCoordinates u.radius) := by
    unfold seedInwardCoordinates
    fun_prop
  have h3 := (h2.contDiffAt (x := seedInwardCoordinates u.radius q)
    (prod_mem_nhds (Ici_mem_nhds hq) univ_mem)).comp q hc.contDiffAt
  exact (h1.comp (f := fun q : Cover ↦ q.2.1) q contDiffAt_snd.fst).add h3

theorem potential_contDiffAt (hℓ : 0 < seedTaperEll N Λ aStar) {k : H.family.ChartIndex}
    {p : Lift} (hy : p.1.2 ∈ H.family.atlas.disk k) (hp : k.1.start < p.1.1) :
    ContDiffAt ℝ ∞ (H.potential k) p :=
  (H.inward_contDiffAt hℓ k.1 (q := H.family.atlas.coverBack k p) hp).comp p
    (SeedTaperAtlas.contDiffAt_back hy)

/-- The null velocity of the inward potential in terms of the scaled derivative of
the correction. -/
theorem velocity_eq (hℓ : 0 < seedTaperEll N Λ aStar) {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) (hd : DifferentiableAt ℝ (H.correction k) q) :
    2 * fderiv ℝ (H.potential k) ((1 + k.1.eps * q.1.1, q.1.2), q.2) ((1, 0), 0) =
      H.radialVelocity k.1 (1 + k.1.eps * q.1.1) +
        2 * k.1.eps * seedTaperDir ((1, 0), 0) H.correction k q := by
  have he := k.1.eps_pos.ne'
  have hs := H.slab_mem hq
  have hκ : 0 < 1 + k.1.eps * q.1.1 := lt_of_lt_of_le (by norm_num) hs.2.2
  let e : ℝ → Lift := fun s ↦ ((s, q.1.2), q.2)
  have hline : HasDerivAt e ((1, 0), 0) q.1.1 :=
    ((hasDerivAt_id' q.1.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have hκd : HasDerivAt (fun s : ℝ ↦ 1 + k.1.eps * s) k.1.eps q.1.1 := by
    have h5 := ((hasDerivAt_id' q.1.1).const_mul k.1.eps).const_add 1
    rwa [mul_one] at h5
  have hline' : HasDerivAt (fun s : ℝ ↦ (((1 + k.1.eps * s, q.1.2), q.2) : Lift))
      ((k.1.eps, 0), 0) q.1.1 :=
    (hκd.prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have h1 := ((H.potential_contDiffAt hℓ (p := ((1 + k.1.eps * q.1.1, q.1.2), q.2)) hq.1.2
    hs.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1.1 hline'
  have h2 := (hasDerivAt_inwardRadialPotential (H.scales k.1).alpha_pos
    (mul_pos (pow_pos k.1.eps_pos 2) hℓ) (H.slope_smooth k.1).1 hκ).comp q.1.1 hκd
  have h3 := (hd.hasFDerivAt.comp_hasDerivAt q.1.1 hline).const_mul (k.1.eps ^ 2)
  have h4 := h1.unique ((h2.add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ H.potential_eq (q := e s) hq.1.2))
  have h5 : (((k.1.eps, 0), 0) : Lift) = k.1.eps • ((1, 0), 0) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact (mul_one _).symm
    · exact (smul_zero _).symm
    · exact (smul_zero _).symm
  rw [h5, map_smul, smul_eq_mul] at h4
  apply mul_left_cancel₀ he
  change k.1.eps * fderiv ℝ (H.potential k) ((1 + k.1.eps * q.1.1, q.1.2), q.2) ((1, 0), 0) =
    H.radialVelocity k.1 (1 + k.1.eps * q.1.1) / 2 * k.1.eps +
      k.1.eps ^ 2 * seedTaperDir ((1, 0), 0) H.correction k q at h4
  linear_combination 2 * h4

end SeedTaperHistory

end NLW
