module

public import NLW.Acoustic.OutgoingBulkComparison

/-! # Outgoing commuted matrix estimates

Section 4.4, (4.29), (4.30): coercivity and signed-damping estimates for the symmetric part of the
commuted mass and damping matrices appearing in the outgoing energy. For a commuted perturbation of
the identity of size `ε`, the symmetric part keeps the coercivity of the uncommuted matrix up to an
error proportional to `ε`, and the outgoing damping term retains its favorable negative sign for `m
≥ 1` once combined with `finiteAcoustic_outgoing_corrected_velocity_bulk_le_of_model` and the
comparisons of `OutgoingBulkComparison`.
-/

public section

namespace NLW

open Set
open scoped BigOperators Matrix

/-- Symmetric part of a real square matrix. -/
noncomputable def outgoingSymPart {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (M i j + M j i) / 2

/-- Real quadratic form associated with a finite square matrix. -/
def outgoingQuad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * M i j * v j

theorem outgoingSymPart_isSymm {ι : Type*} (M : Matrix ι ι ℝ) :
    (outgoingSymPart M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, outgoingSymPart, Matrix.of_apply]
  ring

theorem outgoingQuad_symPart {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    outgoingQuad (outgoingSymPart M) v = outgoingQuad M v := by
  unfold outgoingQuad outgoingSymPart
  simp only [Matrix.of_apply]
  have hsplit : (∑ i, ∑ j, v i * ((M i j + M j i) / 2) * v j) =
      ((∑ i, ∑ j, v i * M i j * v j) + (∑ i, ∑ j, v i * M j i * v j)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : (∑ i, ∑ j, v i * M j i * v j) = ∑ i, ∑ j, v i * M i j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hswap]
  ring

theorem outgoingQuad_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    outgoingQuad (1 : Matrix ι ι ℝ) v = ∑ i, v i ^ 2 := by
  simp only [outgoingQuad, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, pow_two]

theorem outgoingQuad_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    outgoingQuad (A + B) v = outgoingQuad A v + outgoingQuad B v := by
  unfold outgoingQuad
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem outgoingQuad_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    outgoingQuad (c • A) v = c * outgoingQuad A v := by
  unfold outgoingQuad
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem outgoingQuad_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (K : Matrix ι ι ℝ) (v : ι → ℝ) :
    outgoingQuad (1 + ε • K) v = (∑ i, v i ^ 2) + ε * outgoingQuad K v := by
  rw [outgoingQuad_add, outgoingQuad_one, outgoingQuad_smul]

/-- Section 4.4, (4.30): the symmetric part of a commuted mass matrix `1 + ε • K` keeps the
coercivity of the identity up to an error of size `ε`. -/
theorem outgoing_commuted_mass_coercivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε C_K : ℝ} (hε : 0 ≤ ε) (K : Matrix ι ι ℝ) (v : ι → ℝ)
    (hK : |outgoingQuad K v| ≤ C_K * ∑ i, v i ^ 2) :
    (1 - ε * C_K) * (∑ i, v i ^ 2) ≤ outgoingQuad (outgoingSymPart (1 + ε • K)) v ∧
      outgoingQuad (outgoingSymPart (1 + ε • K)) v ≤ (1 + ε * C_K) * (∑ i, v i ^ 2) := by
  rw [outgoingQuad_symPart, outgoingQuad_one_add_smul]
  have hb := abs_le.mp hK
  have h1 := mul_le_mul_of_nonneg_left hb.1 hε
  have h2 := mul_le_mul_of_nonneg_left hb.2 hε
  constructor <;> linarith only [h1, h2]

/-- Section 4.4, (4.30): when `ε * C_K ≤ 1 / 2`, the symmetric part of `1 + ε • K` has quadratic
form bounded between `1 / 2` and `2` times `∑ v_i^2`. -/
theorem outgoing_commuted_mass_half_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε C_K : ℝ} (hε : 0 ≤ ε) (hsmall : ε * C_K ≤ 1 / 2)
    (K : Matrix ι ι ℝ) (v : ι → ℝ)
    (hK : |outgoingQuad K v| ≤ C_K * ∑ i, v i ^ 2) :
    (1 / 2 : ℝ) * (∑ i, v i ^ 2) ≤ outgoingQuad (outgoingSymPart (1 + ε • K)) v ∧
      outgoingQuad (outgoingSymPart (1 + ε • K)) v ≤ 2 * (∑ i, v i ^ 2) := by
  have ⟨hl, hu⟩ := outgoing_commuted_mass_coercivity hε K v hK
  have hvn : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hvn).trans hl
  · exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hvn)

/-- Section 4.4, (4.30): for all sufficiently small `ε > 0`, the symmetric part of `1 + ε • K`
satisfies the `[1/2, 2]` coercivity bounds. -/
theorem eventually_outgoing_commuted_mass_half_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C_K : ℝ} (hCK : 0 ≤ C_K) (K : Matrix ι ι ℝ)
    (hK : ∀ v : ι → ℝ, |outgoingQuad K v| ≤ C_K * ∑ i, v i ^ 2) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ v : ι → ℝ,
      (1 / 2 : ℝ) * (∑ i, v i ^ 2) ≤ outgoingQuad (outgoingSymPart (1 + ε • K)) v ∧
        outgoingQuad (outgoingSymPart (1 + ε • K)) v ≤ 2 * (∑ i, v i ^ 2) := by
  have hpos : 0 < C_K + 1 := by linarith only [hCK]
  filter_upwards [Ioo_mem_nhdsGT (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hpos)] with ε hε v
  have hsmall : ε * C_K ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only) hε.1.le).trans
      ((mul_le_mul_of_nonneg_right hε.2.le hpos.le).trans_eq (div_mul_cancel₀ _ hpos.ne'))
  exact outgoing_commuted_mass_half_two hε.1.le hsmall K v (hK v)

/-- Section 4.4, (4.30): the symmetric part of a commuted damping matrix `d₀ • 1 + ε • E` deviates
from the uncommuted scalar damping `d₀` by at most `ε * C_E`. -/
theorem outgoing_commuted_damping_sub_lead_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε d₀ C_E : ℝ} (hε : 0 ≤ ε) (E : Matrix ι ι ℝ) (v : ι → ℝ)
    (hE : |outgoingQuad E v| ≤ C_E * ∑ i, v i ^ 2) :
    |outgoingQuad (outgoingSymPart (d₀ • (1 : Matrix ι ι ℝ) + ε • E)) v -
      d₀ * ∑ i, v i ^ 2| ≤ ε * C_E * ∑ i, v i ^ 2 := by
  rw [outgoingQuad_symPart, outgoingQuad_add, outgoingQuad_smul, outgoingQuad_one,
    outgoingQuad_smul, add_sub_cancel_left, abs_mul, abs_of_nonneg hε]
  calc
    ε * |outgoingQuad E v| ≤ ε * (C_E * ∑ i, v i ^ 2) :=
      mul_le_mul_of_nonneg_left hE hε
    _ = ε * C_E * ∑ i, v i ^ 2 := by ring

/-- Section 4.4, (4.30): coercivity of the symmetric part of a commuted damping matrix `d₀ • 1 + ε •
E` up to an error of size `ε`. -/
theorem outgoing_commuted_damping_coercivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε d₀ C_E : ℝ} (hε : 0 ≤ ε) (E : Matrix ι ι ℝ) (v : ι → ℝ)
    (hE : |outgoingQuad E v| ≤ C_E * ∑ i, v i ^ 2) :
    (d₀ - ε * C_E) * (∑ i, v i ^ 2) ≤
      outgoingQuad (outgoingSymPart (d₀ • (1 : Matrix ι ι ℝ) + ε • E)) v := by
  have h := abs_le.mp (outgoing_commuted_damping_sub_lead_le (d₀ := d₀) hε E v hE)
  linarith only [h.1]

/-- Section 4.4, (4.30): for all sufficiently small `ε > 0`, a positive uncommuted damping
coefficient `d₀ > 0` yields positive coercivity `d₀ / 2` for the symmetric part of `d₀ • 1 + ε • E`.
-/
theorem eventually_outgoing_commuted_damping_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d₀ C_E : ℝ} (hd₀ : 0 < d₀) (hCE : 0 ≤ C_E) (E : Matrix ι ι ℝ)
    (hE : ∀ v : ι → ℝ, |outgoingQuad E v| ≤ C_E * ∑ i, v i ^ 2) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ v : ι → ℝ,
      (d₀ / 2) * (∑ i, v i ^ 2) ≤
        outgoingQuad (outgoingSymPart (d₀ • (1 : Matrix ι ι ℝ) + ε • E)) v := by
  have hpos : 0 < C_E + 1 := by linarith only [hCE]
  filter_upwards [Ioo_mem_nhdsGT (div_pos (half_pos hd₀) hpos)] with ε hε v
  have hsmall : ε * C_E ≤ d₀ / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only) hε.1.le).trans
      ((mul_le_mul_of_nonneg_right hε.2.le hpos.le).trans_eq (div_mul_cancel₀ _ hpos.ne'))
  have hvn : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hvn).trans
    (outgoing_commuted_damping_coercivity hε.1.le E v (hE v))

/-- Section 4.4, (4.30): signed damping inequality for the leading outgoing energy term `(1 - 2m)
A_s Wᵀ (I + ε K) W` when `m ≥ 1`. -/
theorem outgoing_signed_damping_term_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 1 ≤ m) {ε A_s c_A C_K : ℝ}
    (hε : 0 ≤ ε) (hcA : 0 ≤ c_A) (hAs : c_A ≤ A_s) (hsmall : ε * C_K ≤ 1 / 2)
    (K : Matrix ι ι ℝ) (v : ι → ℝ)
    (hK : |outgoingQuad K v| ≤ C_K * ∑ i, v i ^ 2) :
    (1 - 2 * (m : ℝ)) * A_s * outgoingQuad (outgoingSymPart (1 + ε • K)) v ≤
      -(c_A / 2) * (∑ i, v i ^ 2) := by
  have ⟨hl, _⟩ := outgoing_commuted_mass_half_two hε hsmall K v hK
  have hvn : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hneg : 1 - 2 * (m : ℝ) ≤ -1 := by linarith only [hm_real]
  have hpos_prod : (c_A / 2) * (∑ i, v i ^ 2) ≤
      A_s * outgoingQuad (outgoingSymPart (1 + ε • K)) v := by
    calc
      (c_A / 2) * (∑ i, v i ^ 2) = c_A * ((1 / 2 : ℝ) * ∑ i, v i ^ 2) := by ring
      _ ≤ A_s * outgoingQuad (outgoingSymPart (1 + ε • K)) v :=
        mul_le_mul hAs hl (by positivity) (hcA.trans hAs)
  have h0 : 0 ≤ A_s * outgoingQuad (outgoingSymPart (1 + ε • K)) v :=
    (by positivity : 0 ≤ (c_A / 2) * ∑ i, v i ^ 2).trans hpos_prod
  calc
    (1 - 2 * (m : ℝ)) * A_s * outgoingQuad (outgoingSymPart (1 + ε • K)) v
        = (1 - 2 * (m : ℝ)) * (A_s * outgoingQuad (outgoingSymPart (1 + ε • K)) v) := by ring
    _ ≤ (-1 : ℝ) * (A_s * outgoingQuad (outgoingSymPart (1 + ε • K)) v) :=
        mul_le_mul_of_nonneg_right hneg h0
    _ = -(A_s * outgoingQuad (outgoingSymPart (1 + ε • K)) v) := by ring
    _ ≤ -((c_A / 2) * (∑ i, v i ^ 2)) := neg_le_neg hpos_prod
    _ = -(c_A / 2) * (∑ i, v i ^ 2) := by ring

/-- Section 4.4, (4.30) and (4.20): combine the commuted mass coercivity and signed damping
inequality with the bulk cancellation bound from
`finiteAcoustic_outgoing_corrected_velocity_bulk_le_of_model` to obtain the negative damping
estimate for commuted words with `m ≥ 1`. -/
theorem finiteAcoustic_outgoing_commuted_damping_le_of_model
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℝ} {S : Set (ℝ × ℝ)} {P : ℕ} (hP : 0 < P) {ε : ℝ} (hε : 0 < ε)
    {M : ProfilePoint → WaveLattice → ℂ} (hM : RapidProfile a S M)
    (α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) (Ω : ℝ × ℝ)
    (dS dK : ShiftedAcousticTangentialLetter → ℝ)
    {m : ℕ} (hm : 1 ≤ m) {A_s c_A C_K : ℝ} (hcA : 0 ≤ c_A) (hAs : c_A ≤ A_s)
    (hsmall : ε * C_K ≤ 1 / 2) (Km : Matrix ι ι ℝ) (W : ι → ℝ)
    (hKm : |outgoingQuad Km W| ≤ C_K * ∑ i, W i ^ 2) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ {z : ProfilePoint} (_hz : z ∈ profileDomain a) (θ : ℝ × ℝ)
        (T_model T_fast : ShiftedAcousticTangentialLetter → ℝ)
        {η ρ κ : ShiftedAcousticTangentialLetter → ℝ}
        {lead rest : ℝ × ℝ → ℝ} {C₀ : ℝ}
        {divT d₁ L R z_rad k q u v : ℝ}
        {Cdiv Cc Cd Cz Cz₀ Ck Cq Cu Cv cR : ℝ},
        let coeff := finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p.1, 0)
        let T j := finiteAcousticGeneratorFlux Ω coeff.2.1 j 1 1
        let K := outgoingEnergyCorrection P (fun (_ _ : Fin 1) ↦ M) z θ 0 0
        let V := (∑ j, dS j) + 2 * coeff.2.2.1 1 1
        let L_tr := ∑ j, T j * (ε * dK j)
        let C₁ := ∑ j, (η j + ρ j) * κ j
        let C_react := Cd * Cz + (1 + ε * Cd) *
          (Cv / cR ^ 2 + Cz₀ * ((Cq + ε * Cu) * (2 + ε * Cq + ε ^ 2 * Cu)) / cR ^ 2 + Ck / 4)
        let C₂ := Cdiv + 2 * (Cc + C_react)
        let C₄ := ε * C₂ + (2 * Cz + |divT|)
        Continuous lead → Continuous rest →
        angularMean lead = 0 →
        (∀ β, |rest β| ≤ C₀) →
        (angularMeanComplex fun β ↦ latticeReconstruct 1 (M z) β 0).re =
          angularMean (fun β ↦ lead β + ε * rest β) →
        (∑ j, T_fast j * (ε * dK j)) =
          deriv (fun t : ℝ ↦ ε * outgoingEnergyCorrection P (fun (_ _ : Fin 1) ↦ M) z
            (θ + (t / ε) • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) 0 0) 0 →
        (∀ j, |T j - T_model j| ≤ η j) →
        (∀ j, |T_model j - T_fast j| ≤ ρ j) →
        (∀ j, |dK j| ≤ κ j) →
        0 < cR →
        R = 1 + ε * q + ε ^ 2 * u →
        cR ≤ |R| →
        |(∑ j, dS j) - divT| ≤ ε * Cdiv →
        |coeff.2.2.1 1 1 +
          outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z_rad + ε * v)| ≤ ε * Cc →
        |d₁| ≤ Cd → |z_rad - L / 4| ≤ Cz → |z_rad| ≤ Cz₀ → |k| ≤ Ck →
        |q| ≤ Cq → |u| ≤ Cu → |v| ≤ Cv →
        (latticeReconstruct 1 (M z) θ 0).re = 2 * (z_rad - L / 4) - divT →
        (1 - 2 * (m : ℝ)) * A_s * outgoingQuad (outgoingSymPart (1 + ε • Km)) W +
          (L_tr + (1 + ε * K) * V) * (∑ i, W i ^ 2) ≤
          (-(c_A / 2) + ε * (C₀ + C₁ + C₂ + C₃ * C₄)) * (∑ i, W i ^ 2) := by
  obtain ⟨C₃, hC₃, hbulk⟩ :=
    finiteAcoustic_outgoing_corrected_velocity_bulk_le_of_model
      hP hε hM α ℓ δ γ p Ω dS dK
  refine ⟨C₃, hC₃, ?_⟩
  intro z hz θ T_model T_fast η ρ κ lead rest C₀
    divT d₁ L R z_rad k q u v Cdiv Cc Cd Cz Cz₀ Ck Cq Cu Cv cR
    coeff T K V L_tr C₁ C_react C₂ C₄
    hleadc hrestc hlead0 hrestb hmean_eq hfast hη hρ hκ hcR hR hRlow
    hdiv hc hd₁ hzL hz_abs hk hq hu hv hF_eq
  have hb := hbulk hz θ T_model T_fast hleadc hrestc hlead0 hrestb hmean_eq hfast hη hρ hκ
    hcR hR hRlow hdiv hc hd₁ hzL hz_abs hk hq hu hv hF_eq
  have hdamp := outgoing_signed_damping_term_le hm hε.le hcA hAs hsmall Km W hKm
  have hvn : 0 ≤ ∑ i, W i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (W i)
  have hbl : (L_tr + (1 + ε * K) * V) * (∑ i, W i ^ 2) ≤
      ε * (C₀ + C₁ + C₂ + C₃ * C₄) * (∑ i, W i ^ 2) :=
    mul_le_mul_of_nonneg_right (le_of_abs_le hb) hvn
  linarith only [hdamp, hbl]

/-- Section 4.4, (4.30): time-weighted bulk error bound for the zero-time-letter (`m = 0`) commuted
energy, using `outgoing_time_weight_div_bulk_le`. -/
theorem outgoing_commuted_zero_mode_bulk_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε s A w bulk C_A C_bulk C_K : ℝ}
    (hε : 0 ≤ ε) (hs : 0 < s) (hsmall : ε * C_K ≤ 1 / 2)
    (hbulk : |bulk| ≤ ε * C_bulk) (hA : |A - s| ≤ C_A * (ε ^ 2 + |w|))
    (K : Matrix ι ι ℝ) (v : ι → ℝ)
    (hK : |outgoingQuad K v| ≤ C_K * ∑ i, v i ^ 2) :
    |(A / s) * bulk * outgoingQuad (outgoingSymPart (1 + ε • K)) v| ≤
      2 * (1 + C_A * (ε ^ 2 + |w|) / s) * (ε * C_bulk) * (∑ i, v i ^ 2) := by
  have ⟨hl, hu⟩ := outgoing_commuted_mass_half_two hε hsmall K v hK
  have hvn : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  have hqn : 0 ≤ outgoingQuad (outgoingSymPart (1 + ε • K)) v :=
    (mul_nonneg (by norm_num) hvn).trans hl
  have htb := outgoing_time_weight_div_bulk_le hs hbulk hA
  rw [abs_mul, abs_of_nonneg hqn]
  calc
    |(A / s) * bulk| * outgoingQuad (outgoingSymPart (1 + ε • K)) v
        ≤ (1 + C_A * (ε ^ 2 + |w|) / s) * (ε * C_bulk) * (2 * ∑ i, v i ^ 2) :=
          mul_le_mul htb hu hqn ((abs_nonneg _).trans htb)
    _ = 2 * (1 + C_A * (ε ^ 2 + |w|) / s) * (ε * C_bulk) * (∑ i, v i ^ 2) := by ring

end NLW
