module

public import NLW.Acoustic.SeedTaperTraceMean
import all NLW.Acoustic.SeedTaperInwardValue
import all NLW.Acoustic.SeedTaperInwardSlope
import NLW.Acoustic.SeedTaperGram
import NLW.Angular.CubicMean
import NLW.Angular.Determinant
import NLW.Angular.TiltStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cubic mean of the outgoing primitive

Section 3.3, (3.23) and the proof of Lemma 3.10. The angular mean of the cubic density of the traces
at `κ = 1` is the angular functional of the envelope, up to a multiple of `ε`. This assumes
`56033280 ≤ N` and that the outgoing primitive belongs to the class.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

/-- A function of the algebra on the slices `|x| < 2` is bounded. -/
theorem SeedTaperPacketFamily.exists_abs_le {ι : Type*} {N Λ : ℕ} {aStar : ℝ}
    (P : SeedTaperPacketFamily ι N Λ aStar) {F : P.ChartIndex → Lift → ℝ}
    (hF : SeedTaperClass P.atlas.toSeedTaperWindow F) :
    ∃ B ≥ (0 : ℝ), ∀ k, ∀ q ∈ P.atlas.dom k, |F k q| ≤ B := by
  obtain ⟨C, hC, b, h⟩ := (hF 0).exists_abs_le
  refine ⟨C * 5 ^ b, by positivity, fun k q hq ↦ (h k q hq).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (P.atlas.one_le_wt hq)) ?_ b) hC)⟩
  have h1 : -2 < q.1.1 := hq.1.1.1
  change 1 + 2 - q.1.1 ≤ 5
  linarith only [h1]

/-- The chart positions are small compared with the radius of the sphere. -/
theorem SeedTaperPacketFamily.sq_div_radius_le {ι : Type*} {N Λ : ℕ} {aStar : ℝ}
    (P : SeedTaperPacketFamily ι N Λ aStar) {k : P.ChartIndex} {y : ℝ × ℝ}
    (hy : y ∈ P.atlas.disk k) :
    y.1 ^ 2 / P.J k.1 ^ 2 ≤ 25 * P.eps k.1 ∧ y.2 ^ 2 / P.J k.1 ^ 2 ≤ 25 * P.eps k.1 ∧
      |y.1 * y.2 / P.J k.1 ^ 2| ≤ 25 * P.eps k.1 := by
  have hJ : 0 < P.J k.1 ^ 2 := pow_pos (P.J_pos k.1) 2
  have h1 : frameChartPlanarNorm y < 5 * P.D k.1 :=
    lt_of_lt_of_le hy (P.chartRadius_le k)
  have h2 : frameChartPlanarNorm y ^ 2 = y.1 ^ 2 + y.2 ^ 2 := frameChart_pair_norm_sq y
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
  change frameChartPlanarNorm y ^ 2 ≤ _ at h3
  have h4 := P.D_sq_le k.1
  have h5 : y.1 ^ 2 + y.2 ^ 2 ≤ 25 * P.eps k.1 * P.J k.1 ^ 2 := by
    rw [← h2]
    linarith only [h3, h4]
  refine ⟨(div_le_iff₀ hJ).2 (by linarith only [h5, sq_nonneg y.2]),
    (div_le_iff₀ hJ).2 (by linarith only [h5, sq_nonneg y.1]), ?_⟩
  rw [abs_div, abs_of_pos hJ, div_le_iff₀ hJ, abs_le]
  constructor <;> nlinarith only [h5, sq_nonneg (y.1 + y.2), sq_nonneg (y.1 - y.2)]

/-- The squares of the scaled rotations in scalar form. -/
private theorem abs_half_sum_sq_sub_le {f₁ f₂ s : Plane → ℝ} {gx gy e B a b c : ℝ} (he : 0 ≤ e)
    (he₁ : e ≤ 1) (h₁ : 1 / 2 * ∑ p, f₁ p * f₁ p = 1 - a)
    (h₂ : 1 / 2 * ∑ p, f₁ p * f₂ p = -c) (h₃ : 1 / 2 * ∑ p, f₂ p * f₂ p = 1 - b)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ≤ 25 * e) (hb : b ≤ 25 * e) (hc : |c| ≤ 25 * e)
    (hx : |gx| ≤ B) (hy : |gy| ≤ B) (hs : ∀ p, |s p| ≤ B) :
    |1 / 2 * ∑ p, (e * s p + (f₁ p * gx + f₂ p * gy)) ^ 2 - (gx ^ 2 + gy ^ 2)| ≤
      200 * B ^ 2 * e := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hx
  have hf {f : Plane → ℝ} {t : ℝ} (h : 1 / 2 * ∑ p, f p * f p = 1 - t) (ht : 0 ≤ t) (p : Plane) :
      |f p| ≤ 2 := by
    have h4 : f p * f p ≤ ∑ p, f p * f p :=
      Finset.single_le_sum (f := fun p ↦ f p * f p) (fun p _ ↦ mul_self_nonneg _)
        (Finset.mem_univ p)
    exact abs_le_of_sq_le_sq (by linarith only [h4, h, ht]) (by norm_num)
  have hlead (p : Plane) : |f₁ p * gx + f₂ p * gy| ≤ 4 * B := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h4 := mul_le_mul (hf h₁ ha₀ p) hx (abs_nonneg _) (by norm_num)
    have h5 := mul_le_mul (hf h₃ hb₀ p) hy (abs_nonneg _) (by norm_num)
    linarith only [h4, h5]
  have hexp : 1 / 2 * ∑ p, (e * s p + (f₁ p * gx + f₂ p * gy)) ^ 2 =
      (gx ^ 2 * (1 / 2 * ∑ p, f₁ p * f₁ p) + 2 * (gx * gy) * (1 / 2 * ∑ p, f₁ p * f₂ p) +
        gy ^ 2 * (1 / 2 * ∑ p, f₂ p * f₂ p)) +
        ∑ p, e * (s p * (f₁ p * gx + f₂ p * gy) + 1 / 2 * (e * s p ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hrest : |∑ p, e * (s p * (f₁ p * gx + f₂ p * gy) + 1 / 2 * (e * s p ^ 2))| ≤
      9 * (e * (5 * B ^ 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ e * (5 * B ^ 2)) fun p _ ↦ ?_).trans_eq (by simp))
    rw [abs_mul, abs_of_nonneg he]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) he
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * (e * s p ^ 2))]
    have h4 := mul_le_mul (hs p) (hlead p) (abs_nonneg _) hB
    have h5 : s p ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs p) 2
    have h6 : e * s p ^ 2 ≤ 1 * B ^ 2 := mul_le_mul he₁ h5 (sq_nonneg _) zero_le_one
    linarith only [h4, h6, sq_nonneg B]
  have hx2 : gx ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 : gy ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hxy : |gx * gy * c| ≤ B ^ 2 * (25 * e) := by
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hB) hc (abs_nonneg _) (by positivity)
  have h4 : gx ^ 2 * a ≤ B ^ 2 * (25 * e) := mul_le_mul hx2 ha ha₀ (sq_nonneg B)
  have h5 : gy ^ 2 * b ≤ B ^ 2 * (25 * e) := mul_le_mul hy2 hb hb₀ (sq_nonneg B)
  have h6 : 0 ≤ gx ^ 2 * a := by positivity
  have h7 : 0 ≤ gy ^ 2 * b := by positivity
  rw [hexp, h₁, h₂, h₃]
  have h8 := abs_le.1 hrest
  have h9 := abs_le.1 hxy
  have h10 : 0 ≤ B ^ 2 * e := by positivity
  exact abs_le.2 ⟨by linarith only [h4, h5, h8.1, h9.1, h9.2, h10],
    by linarith only [h6, h7, h8.2, h9.1, h9.2, h10]⟩

private theorem abs_cubic_sub_le {X q S G K t e B : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (hB : 1 ≤ B)
    (hX : |X| ≤ B) (hq : |q| ≤ B) (hK : |K| ≤ 8 * B) (ht : |t| ≤ B) (hG₀ : 0 ≤ G)
    (hG : G ≤ 2 * B ^ 2) (hS : |S - G| ≤ 200 * B ^ 2 * e) :
    |(X + 1 / 4 * S - q ^ 2) * (-K / 4 + e * t) - 1 / 4 * ((q ^ 2 - X - G / 4) * K)| ≤
      160 * B ^ 3 * e := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have h1 : (X + 1 / 4 * S - q ^ 2) * (-K / 4 + e * t) - 1 / 4 * ((q ^ 2 - X - G / 4) * K) =
      -(K / 16 * (S - G)) + e * (t * (X + 1 / 4 * S - q ^ 2)) := by ring
  have h2 : |K / 16 * (S - G)| ≤ 8 * B / 16 * (200 * B ^ 2 * e) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact mul_le_mul (div_le_div_of_nonneg_right hK (by norm_num)) hS (abs_nonneg _) (by positivity)
  have hq2 : q ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hq 2
  have h3 : |X + 1 / 4 * S - q ^ 2| ≤ 53 * B ^ 2 := by
    have h4 := abs_le.1 hS
    have h5 := abs_le.1 hX
    have h6 : 200 * B ^ 2 * e ≤ 200 * B ^ 2 := mul_le_of_le_one_right (by positivity) he₁
    have h7 : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
    exact abs_le.2 ⟨by linarith only [h4.1, h5.1, h6, h7, hG₀, hq2, sq_nonneg B],
      by linarith only [h4.2, h5.2, h6, h7, hG, sq_nonneg q, sq_nonneg B]⟩
  have h4 : |e * (t * (X + 1 / 4 * S - q ^ 2))| ≤ e * (B * (53 * B ^ 2)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ht h3 (abs_nonneg _) hB₀) he
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have h5 : 0 ≤ B ^ 3 * e := by positivity
  linarith only [h2, h4, h5]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

private theorem incoming_eq (k : H.family.ChartIndex) (y : ℝ × ℝ) :
    H.incoming k y =
      angularPotential N (245760 * H.family.chartEnvelope k y / ((Λ : ℝ) ^ 2 * N)) := by
  rw [← H.outgoing_zero]
  have hΛ₀ : 0 < Λ := zero_lt_four.trans_le hΛ
  obtain ⟨u, k | e⟩ := k
  · funext θ
    exact (layer_actual_outgoing_primitive_zero hN hΛ₀ _ _ _ _).symm
  · rfl

/-- The angular derivatives of the outgoing primitive at `κ = 1`. -/
theorem outgoing_dir_fast (ho : SeedTaperReg H.family.atlas.toSeedTaperWindow H.family.outgoing)
    (v : Angles) {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    seedTaperZero (seedTaperDir (0, v) H.family.outgoing) k q =
      fderiv ℝ (fun θ : Angles ↦ H.family.outgoing k ((0, q.1.2), θ)) q.2 v := by
  have h0 := H.zero_mem_dom hq
  have h1 : HasFDerivAt (fun θ : Angles ↦ (((0, q.1.2), θ) : Lift))
      (ContinuousLinearMap.inr ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)) q.2 := hasFDerivAt_prodMk_right _ _
  exact (DFunLike.congr_fun ((ho.differentiableAt h0).hasFDerivAt.comp q.2 h1).fderiv v).symm

/-- The density of (3.23) for the traces of the outgoing primitive at `κ = 1`. -/
@[expose] def cubicDensity (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  (seedTaperZero H.family.outgoing k q +
      1 / 4 * (1 / 2 * ∑ a, seedTaperZero (H.family.atlas.rot a H.family.outgoing) k q ^ 2) -
        seedTaperZero (seedTaperDir (seedTaperTimeDir H.family.atlas.time) H.family.outgoing) k q
          ^ 2) * seedTaperCharge H.family.atlas H.family.outgoing k q

theorem cubicDensity_good (ho : H.family.atlas.Good H.family.outgoing) :
    H.family.atlas.Good H.cubicDensity := by
  have hc := SeedTaperAtlas.Good.const H.family.atlas
  have hsq {F : H.family.ChartIndex → Lift → ℝ} (hF : H.family.atlas.Good F) :
      H.family.atlas.Good fun k q ↦ F k q ^ 2 := (hF.mul hF).congr fun _ _ _ ↦ sq _
  exact ((ho.zero_slice.add ((hc (1 / 4)).mul ((hc (1 / 2)).mul (SeedTaperAtlas.Good.sum _
    fun a _ ↦ hsq (ho.rot a).zero_slice)))).sub (hsq ho.dirT.zero_slice)).mul
      (seedTaperCharge_good ho)

/-- Section 3.3, (3.23): the angular mean of the cubic density is the functional of the envelope up
to a multiple of `ε`, uniformly on all charts. -/
theorem exists_cubicMean_le (hNl : 56033280 ≤ N) (ho : H.family.atlas.Good H.family.outgoing) :
    ∃ C ≥ (0 : ℝ), ∀ k, ∀ q ∈ H.family.atlas.dom k,
      |seedTaperMean H.cubicDensity k q -
        angularEnvelopeFunctional N Λ (H.family.chartEnvelope k q.1.2)| ≤ C * k.1.eps := by
  let S := H.family.atlas
  obtain ⟨Bv, hBv, henv⟩ := H.envelope_bound
  have hsm (k : H.family.ChartIndex) : ContDiff ℝ ∞ (H.family.chartEnvelope k) := by
    obtain ⟨u, k | e⟩ := k
    · exact (H.packet u).envelope_smooth k
    · exact contDiff_const
  have hjet (k : H.family.ChartIndex) (j : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ j (H.family.chartEnvelope k) y‖ ≤ Bv j := by
    obtain ⟨u, k | e⟩ := k
    · exact henv u k j y
    · change ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ ↦ (0 : ℝ)) y‖ ≤ Bv j
      rw [iteratedFDeriv_fun_zero]
      exact norm_zero.trans_le (hBv j)
  obtain ⟨b₁, hb₁, h₁⟩ := H.family.exists_abs_le ho.zero_slice.1
  obtain ⟨b₂, hb₂, h₂⟩ := H.family.exists_abs_le ho.dirT.zero_slice.1
  obtain ⟨b₃, hb₃, h₃⟩ := H.family.exists_abs_le ((ho.1.dir (0, (1, 0))).const_mul
    (c := fun _ ↦ S.shear) (C := |S.shear|) fun _ ↦ le_rfl)
  obtain ⟨b₄, hb₄, h₄⟩ := H.family.exists_abs_le ((ho.1.dir (0, (0, 1))).const_mul
    (c := fun _ ↦ S.shear) (C := |S.shear|) fun _ ↦ le_rfl)
  choose b₅ hb₅ h₅ using fun a : Plane ↦ H.family.exists_abs_le
    (SeedTaperAtlas.slowRot_class ho.1 a)
  obtain ⟨b₆, hb₆, h₆⟩ := H.family.exists_abs_le
    (seedTaperClass_slowTrace (W := S.toSeedTaperWindow) N Λ hsm hjet hBv)
  obtain ⟨b₇, hb₇, h₇⟩ := H.family.exists_abs_le (seedTaperCharge_good ho).1
  let B := 1 + b₁ + b₂ + b₃ + b₄ + ∑ a, b₅ a + b₆ + b₇
  have hsum : 0 ≤ ∑ a, b₅ a := Finset.sum_nonneg fun a _ ↦ hb₅ a
  have hB : 1 ≤ B := by
    change 1 ≤ 1 + b₁ + b₂ + b₃ + b₄ + ∑ a, b₅ a + b₆ + b₇
    linarith only [hb₁, hb₂, hb₃, hb₄, hsum, hb₆, hb₇]
  have hBdef : B = 1 + b₁ + b₂ + b₃ + b₄ + ∑ a, b₅ a + b₆ + b₇ := rfl
  refine ⟨160 * B ^ 3, by positivity, fun k q hq ↦ ?_⟩
  have hε := k.1.eps_pos
  have hε₁ := (H.scales k.1).eps_le_one
  let P : Angles → ℝ := H.incoming k q.1.2
  have hP : ContDiff ℝ ∞ P := by
    change ContDiff ℝ ∞ (H.incoming k q.1.2)
    rw [H.incoming_eq]
    exact contDiff_angularPotential _ _
  have hPo : (fun θ : Angles ↦ H.family.outgoing k ((0, q.1.2), θ)) = P := by
    rw [H.outgoing_zero]
    exact (H.incoming_eq k q.1.2).symm
  let gx : Angles → ℝ := fun θ ↦ fderiv ℝ P θ (angularX N Λ)
  let gy : Angles → ℝ := fun θ ↦ fderiv ℝ P θ (angularY N Λ)
  let K₂ : Angles → ℝ := fun θ ↦ graphSecond P θ (angularX N Λ) + graphSecond P θ (angularY N Λ)
  let g : Angles → ℝ := fun θ ↦ 1 / 4 * ((fderiv ℝ P θ (angularTime N) ^ 2 - P θ -
    (gx θ ^ 2 + gy θ ^ 2) / 4) * K₂ θ)
  -- The pointwise comparison.
  have hpt (θ : Angles) : |H.cubicDensity k (q.1, θ) - g θ| ≤ 160 * B ^ 3 * k.1.eps := by
    have hq' : ((q.1, θ) : Lift) ∈ S.dom k := ⟨hq.1, mem_univ _⟩
    let p : Lift := ((0, q.1.2), θ)
    have hp : p ∈ S.dom k := H.zero_mem_dom hq'
    have hX : seedTaperZero H.family.outgoing k (q.1, θ) = P θ := congrFun hPo θ
    have hdir (v : Angles) : seedTaperDir (0, v) H.family.outgoing k p = fderiv ℝ P θ v := by
      have h1 := H.outgoing_dir_fast ho.1.reg v hq'
      change _ = fderiv ℝ (fun θ : Angles ↦ H.family.outgoing k ((0, q.1.2), θ)) θ v at h1
      rw [hPo] at h1
      exact h1
    have hT : seedTaperZero (seedTaperDir (seedTaperTimeDir S.time) H.family.outgoing) k (q.1, θ) =
        fderiv ℝ P θ (angularTime N) := H.outgoing_time k ho.1.reg hq'
    have hgx : gx θ = S.shear * seedTaperDir (0, (1, 0)) H.family.outgoing k p := by
      have h1 : angularX N Λ = S.shear • ((1, 0) : Angles) := by
        refine Prod.ext ?_ ?_
        · exact (mul_one _).symm
        · exact (mul_zero _).symm
      rw [hdir]
      change fderiv ℝ P θ (angularX N Λ) = _
      rw [h1, map_smul, smul_eq_mul]
    have hgy : gy θ = S.shear * seedTaperDir (0, (0, 1)) H.family.outgoing k p := by
      have h1 : angularY N Λ = S.shear • ((0, 1) : Angles) := by
        refine Prod.ext ?_ ?_
        · exact (mul_zero _).symm
        · exact (mul_one _).symm
      rw [hdir]
      change fderiv ℝ P θ (angularY N Λ) = _
      rw [h1, map_smul, smul_eq_mul]
    have hrot (a : Plane) : seedTaperZero (S.rot a H.family.outgoing) k (q.1, θ) =
        k.1.eps * S.slowRot a H.family.outgoing k p +
          ((S.frame a k p).1 * gx θ + (S.frame a k p).2 * gy θ) := by
      have h1 := S.rot_eq a H.family.outgoing k p
      refine h1.trans ?_
      rw [hgx, hgy, SeedTaperAtlas.fastRot]
      change k.1.eps * _ + _ = _
      ring
    have hZ : seedTaperCharge S H.family.outgoing k (q.1, θ) =
        -K₂ θ / 4 + k.1.eps * qOutSlowTrace N Λ (H.family.chartEnvelope k) q.1.2 θ :=
      H.charge_eq_incoming hNl ho.1.reg hq'
    have hKb : |K₂ θ| ≤ 8 * B := by
      have h1 := abs_le.1 (h₇ k (q.1, θ) hq')
      have h2 := h₆ k (q.1, θ) hq'
      rw [hZ] at h1
      have h3 : |k.1.eps * qOutSlowTrace N Λ (H.family.chartEnvelope k) q.1.2 θ| ≤ b₆ := by
        rw [abs_mul, abs_of_pos hε]
        exact (mul_le_of_le_one_left (abs_nonneg _) hε₁).trans h2
      have h4 := abs_le.1 h3
      have h5 : b₆ + b₇ ≤ B := by linarith only [hBdef, hb₁, hb₂, hb₃, hb₄, hsum]
      exact abs_le.2 ⟨by linarith only [h1.2, h4.1, h5, hb₆, hb₇],
        by linarith only [h1.1, h4.2, h5, hb₆, hb₇]⟩
    have hgxb : |gx θ| ≤ B := by
      rw [hgx]
      exact (h₃ k p hp).trans (by linarith only [hBdef, hb₁, hb₂, hb₄, hsum, hb₆, hb₇])
    have hgyb : |gy θ| ≤ B := by
      rw [hgy]
      exact (h₄ k p hp).trans (by linarith only [hBdef, hb₁, hb₂, hb₃, hsum, hb₆, hb₇])
    have hsb (a : Plane) : |S.slowRot a H.family.outgoing k p| ≤ B := by
      refine (h₅ a k p hp).trans ((Finset.single_le_sum (f := b₅) (fun a _ ↦ hb₅ a)
        (Finset.mem_univ a)).trans ?_)
      linarith only [hBdef, hb₁, hb₂, hb₃, hb₄, hb₆, hb₇]
    have hgram := SeedTaperAtlas.half_sum_frame_mul (A := S) (k := k) (q := p) hq.1.2
    have hsmall := H.family.sq_div_radius_le (k := k) (y := q.1.2) hq.1.2
    have hS := abs_half_sum_sq_sub_le hε.le hε₁ hgram.1 hgram.2.1 hgram.2.2 (by positivity)
      (by positivity) hsmall.1 hsmall.2.1 hsmall.2.2 hgxb hgyb hsb
    have hG : gx θ ^ 2 + gy θ ^ 2 ≤ 2 * B ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hgxb 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hgyb 2
      rw [sq_abs] at h1 h2
      linarith only [h1, h2]
    have hXb : |P θ| ≤ B := by
      rw [← hX]
      exact (h₁ k (q.1, θ) hq').trans (by linarith only [hBdef, hb₂, hb₃, hb₄, hsum, hb₆, hb₇])
    have hTb : |fderiv ℝ P θ (angularTime N)| ≤ B := by
      rw [← hT]
      exact (h₂ k (q.1, θ) hq').trans (by linarith only [hBdef, hb₁, hb₃, hb₄, hsum, hb₆, hb₇])
    have htb : |qOutSlowTrace N Λ (H.family.chartEnvelope k) q.1.2 θ| ≤ B :=
      (h₆ k (q.1, θ) hq').trans (by linarith only [hBdef, hb₁, hb₂, hb₃, hb₄, hsum, hb₇])
    have h1 := abs_cubic_sub_le (X := P θ) (q := fderiv ℝ P θ (angularTime N)) hε.le hε₁ hB hXb hTb
      hKb htb (by positivity) hG hS
    refine (le_of_eq (congrArg abs ?_)).trans h1
    change (seedTaperZero H.family.outgoing k (q.1, θ) + 1 / 4 * (1 / 2 * ∑ a,
      seedTaperZero (S.rot a H.family.outgoing) k (q.1, θ) ^ 2) - seedTaperZero (seedTaperDir
        (seedTaperTimeDir S.time) H.family.outgoing) k (q.1, θ) ^ 2) *
          seedTaperCharge S H.family.outgoing k (q.1, θ) - g θ = _
    rw [hX, hT, hZ, Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) (hrot a)]
  -- The mean of the second function is the angular functional.
  have hgc : Continuous g := by
    have h1 (v : Angles) : ContDiff ℝ ∞ fun θ ↦ fderiv ℝ P θ v :=
      (hP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h2 (v : Angles) : Continuous fun θ ↦ graphSecond P θ v :=
      (((h1 v).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact continuous_const.mul (((((h1 _).continuous.pow 2).sub hP.continuous).sub
      (((((h1 _).continuous).pow 2).add (((h1 _).continuous).pow 2)).div_const 4)).mul
        ((h2 _).add (h2 _)))
  have hgm : angularMean g = angularEnvelopeFunctional N Λ (H.family.chartEnvelope k q.1.2) := by
    have h1 := angularMean_cubic_coefficient_eq_angularFunctional N Λ 0 (Q := P)
      (B₁ := fun _ ↦ 0) (hP.of_le (by simp)) contDiff_const
      (fun x y ↦ by
        rw [← hPo]
        exact ho.1.reg.per₁ k (0, q.1.2) (H.zero_mem_dom hq).1 y x)
      (fun x y ↦ by
        rw [← hPo]
        exact ho.1.reg.per₂ k (0, q.1.2) (H.zero_mem_dom hq).1 x y) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have h2 : angularFunctional N Λ P =
        angularEnvelopeFunctional N Λ (H.family.chartEnvelope k q.1.2) :=
      congrArg (angularFunctional N Λ) (H.incoming_eq k q.1.2)
    rw [← h2, ← h1, ← angularMean_const_mul]
    refine congrArg angularMean (funext fun θ ↦ ?_)
    have h3 (v : Angles) : fderiv ℝ (fun _ : Angles ↦ (0 : ℝ)) θ v = 0 := by
      rw [fderiv_fun_const]
      rfl
    have h4 (v : Angles) : graphSecond (fun _ : Angles ↦ (0 : ℝ)) θ v = 0 := by
      unfold graphSecond
      have h5 : (fun θ ↦ fderiv ℝ (fun _ : Angles ↦ (0 : ℝ)) θ v) = fun _ ↦ 0 := by
        funext θ
        rw [fderiv_fun_const]
        rfl
      rw [h5, fderiv_fun_const]
      rfl
    simp only [h3, h4, planarNormSq, add_zero, mul_zero]
    rfl
  have hfc : Continuous fun θ : Angles ↦ H.cubicDensity k (q.1, θ) :=
    (H.cubicDensity_good ho).1.reg.continuous_angles hq
  rw [← hgm]
  change |angularMean (fun θ : Angles ↦ H.cubicDensity k (q.1, θ)) - angularMean g| ≤ _
  rw [← angularMean_sub hfc hgc]
  refine (abs_angularMean_le (hfc.sub hgc)).trans ?_
  exact (angularMean_mono (hfc.sub hgc).abs continuous_const hpt).trans_eq (angularMean_const _)

end SeedTaperHistory

end NLW
