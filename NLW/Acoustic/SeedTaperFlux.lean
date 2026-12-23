module

public import NLW.Acoustic.SeedTaperCubicMean
import all NLW.Acoustic.SeedTaperInwardValue
import all NLW.Acoustic.SeedTaperCubicMean
import all NLW.Angular.ProjectionLaplacian
import NLW.Acoustic.SeedTaperGram
import NLW.Acoustic.SeedTaperPhysical
import NLW.Angular.FluxDivergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The divergence of the angular flux

Section 3.4, (3.35) and the proof of Lemma 3.10. The spherical divergence of the mean flux of the
outgoing primitive at `κ = 1` is the planar divergence of the flux of the envelope, up to a multiple
of `ε`. This assumes that the outgoing primitive belongs to the class.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

theorem frameProjection_point {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    frameProjection (A.center k) (A.radius (A.base k) • (A.point k y : Space)) = y := by
  have hJ : A.radius (A.base k) ≠ 0 := (A.radius_pos (A.base k)).ne'
  have h1 : A.radius (A.base k) • (A.point k y : Space) =
      frameChart (A.center k) (A.radius (A.base k)) y := by
    rw [A.coe_point hy, smul_smul, mul_inv_cancel₀ hJ, one_smul]
  rw [h1, frameProjection_frameChart]

/-- A linear function of the chart position. -/
private theorem half_sum_rot_rot_linear (ℓ : ℝ × ℝ →L[ℝ] ℝ) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    1 / 2 * ∑ a, A.rot a (A.rot a fun _ q ↦ ℓ q.1.2) k q =
      A.eps (A.base k) ^ 2 * (-2 * ℓ q.1.2 / A.radius (A.base k) ^ 2) := by
  have hJ : A.radius (A.base k) ≠ 0 := (A.radius_pos (A.base k)).ne'
  let c := A.center k
  let P : Space →L[ℝ] ℝ := ℓ.comp ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (𝕜 := ℝ) 0).prod
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (𝕜 := ℝ) 1))
  let G : ι → Cover → ℝ := fun i z ↦ P (sphereFrame c (A.radius i • z.2.2))
  have hG (i : ι) : ContDiff ℝ ∞ (G i) :=
    P.contDiff.comp ((sphereFrame c).toContinuousLinearEquiv.contDiff.comp
      (contDiff_snd.snd.const_smul _))
  have h1 := half_sum_rot_rot_coverPull (A := A) (G := G) (k := k) (p := q) hq.1.2
    (Eventually.of_forall fun _ ↦ (hG _).contDiffAt)
  have hval : ∀ p ∈ A.dom k, A.coverPull G k p = ℓ p.1.2 := by
    intro p hp
    change ℓ (frameProjection c (A.radius (A.base k) • (A.point k p.1.2 : Space))) = _
    rw [A.frameProjection_point hp.1.2]
  have h2 (a : Plane) : A.rot a (A.rot a (A.coverPull G)) k q =
      A.rot a (A.rot a fun _ q ↦ ℓ q.1.2) k q := by
    have h3 : A.rot a (A.coverPull G) k =ᶠ[𝓝 q] A.rot a (fun _ q ↦ ℓ q.1.2) k := by
      filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp
      have h4 : A.coverPull G k =ᶠ[𝓝 p] fun q ↦ ℓ q.1.2 := by
        filter_upwards [(A.isOpen_dom k).mem_nhds hp] with p' hp' using hval p' hp'
      exact DFunLike.congr_fun h4.fderiv_eq (A.rotDir a k p)
    exact DFunLike.congr_fun h3.fderiv_eq (A.rotDir a k q)
  rw [Finset.sum_congr rfl fun a _ ↦ h2 a] at h1
  rw [h1]
  have h3 := inv_sq_mul_sphericalLaplaceAt_linear P (sphereFrame c) (f := fun x : ℝ ↦ x)
    contDiff_id hJ (A.point k q.1.2 : Space)
  have h4 : P (sphereFrame c (A.radius (A.base k) • (A.point k q.1.2 : Space))) = ℓ q.1.2 :=
    hval q hq
  have h5 (v : Fin 2 → ℝ) (y : ℝ) : iteratedFDeriv ℝ 2 (fun x : ℝ ↦ x) y v = 0 := by
    rw [iteratedFDeriv_two_apply]
    have h6 : fderiv ℝ (fun x : ℝ ↦ x) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ :=
      funext fun x ↦ (hasFDerivAt_id x).fderiv
    rw [h6, fderiv_fun_const]
    rfl
  have h6 (y : ℝ) : fderiv ℝ (fun x : ℝ ↦ x) y y = y := by
    rw [show fderiv ℝ (fun x : ℝ ↦ x) y = _ from (hasFDerivAt_id y).fderiv]
    rfl
  simp only [h5, h6, h4, Finset.sum_const_zero, zero_add, zero_sub] at h3
  have h7 : (A.eps (A.base k) / A.radius (A.base k)) ^ 2 * sphericalLaplaceAt
      (fun x ↦ G (A.base k) (q.2 - (A.shear / A.eps (A.base k)) • q.1.2, q.1.1, x))
        (A.point k q.1.2 : Space) = A.eps (A.base k) ^ 2 * ((A.radius (A.base k) ^ 2)⁻¹ *
          sphericalLaplaceAt (fun z ↦ P (sphereFrame c (A.radius (A.base k) • z)))
            (A.point k q.1.2 : Space)) := by
    rw [div_pow, div_eq_mul_inv, mul_assoc]
  rw [h7, h3]
  field_simp

/-- The divergence of the rotation fields in a chart. -/
theorem half_sum_slowRot_frame {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    1 / 2 * ∑ a, A.slowRot a (fun k q ↦ (A.frame a k q).1) k q =
        -2 * q.1.2.1 / A.radius (A.base k) ^ 2 ∧
      1 / 2 * ∑ a, A.slowRot a (fun k q ↦ (A.frame a k q).2) k q =
        -2 * q.1.2.2 / A.radius (A.base k) ^ 2 := by
  have he := (A.eps_pos (A.base k)).ne'
  have key (ℓ : ℝ × ℝ →L[ℝ] ℝ) (hr : ∀ a, SeedTaperReg A.toSeedTaperWindow
      fun k q ↦ ℓ (A.frame a k q)) :
      1 / 2 * ∑ a, A.slowRot a (fun k q ↦ ℓ (A.frame a k q)) k q =
        -2 * ℓ q.1.2 / A.radius (A.base k) ^ 2 := by
    have h1 := A.half_sum_rot_rot_linear ℓ hq
    have h2 (a : Plane) : A.rot a (A.rot a fun _ q ↦ ℓ q.1.2) k q =
        A.eps (A.base k) ^ 2 * A.slowRot a (fun k q ↦ ℓ (A.frame a k q)) k q := by
      have h3 : A.rot a (fun _ q ↦ ℓ q.1.2) =
          fun k q ↦ A.eps (A.base k) * ℓ (A.frame a k q) := by
        funext k q
        let L : Lift →L[ℝ] ℝ := ℓ.comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))
        have h4 : A.rot a (fun _ q ↦ ℓ q.1.2) k q = L (A.rotDir a k q) :=
          DFunLike.congr_fun (L.hasFDerivAt (x := q)).fderiv (A.rotDir a k q)
        rw [h4]
        change ℓ (A.eps (A.base k) • A.frame a k q) = _
        rw [map_smul, smul_eq_mul]
      rw [h3, rot_const_mul (hr a) (fun k ↦ A.eps (A.base k)) a hq,
        rot_eq_of_slow (fun _ _ _ _ _ ↦ rfl) (hr a) a hq]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ h2 a, ← Finset.mul_sum] at h1
    refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
    linear_combination h1
  exact ⟨key (ContinuousLinearMap.fst ℝ ℝ ℝ) fun a ↦ (A.frame_class a).1.reg,
    key (ContinuousLinearMap.snd ℝ ℝ ℝ) fun a ↦ (A.frame_class a).2.reg⟩

variable {A} {F : K → Lift → ℝ}

/-- The slice at zero commutes with the derivatives which fix the first variable. -/
theorem zero_dir (hF : SeedTaperReg A.toSeedTaperWindow F) (hlo : ∀ k, A.lo k < 0) {d : Lift}
    (hd : d.1.1 = 0) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir d (seedTaperZero F) k q = seedTaperZero (seedTaperDir d F) k q := by
  let Z : Lift →L[ℝ] Lift := ((0 : Lift →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have h0 : Z q ∈ A.dom k := ⟨⟨⟨hlo k, A.hi_pos⟩, hq.1.2⟩, mem_univ _⟩
  have h1 := DFunLike.congr_fun ((hF.differentiableAt h0).hasFDerivAt.comp q
    (Z.hasFDerivAt (x := q))).fderiv d
  refine h1.trans ?_
  change fderiv ℝ (F k) (Z q) (Z d) = fderiv ℝ (F k) (Z q) d
  refine congrArg (fderiv ℝ (F k) (Z q)) ?_
  exact Prod.ext (Prod.ext hd.symm rfl) rfl

private theorem rot_eq_dir (a : Plane) (G : K → Lift → ℝ) (k : K) (q : Lift) :
    A.rot a G k q = seedTaperDir (A.rotDir a k q) G k q := rfl

private theorem zero_eq_graph (G : K → Lift → ℝ) (k : K) (q : Lift) :
    seedTaperZero G k q = G k (seedTaperGraphMap (fun _ ↦ 0) q) := rfl

theorem zero_rot (hF : SeedTaperReg A.toSeedTaperWindow F) (hlo : ∀ k, A.lo k < 0) (a : Plane)
    {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (seedTaperZero F) k q = seedTaperZero (A.rot a F) k q := by
  have h1 : (A.rotDir a k q).1.1 = 0 := rfl
  rw [rot_eq_dir, zero_dir hF hlo h1 hq, zero_eq_graph, zero_eq_graph, rot_eq_dir, rotDir_graph]

theorem slowRot_add {G : K → Lift → ℝ} (hF : SeedTaperReg A.toSeedTaperWindow F)
    (hG : SeedTaperReg A.toSeedTaperWindow G) (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.slowRot a (fun k q ↦ F k q + G k q) k q = A.slowRot a F k q + A.slowRot a G k q := by
  rw [slowRot_eq, slowRot_eq, slowRot_eq]
  exact seedTaperDir_add hF hG _ hq

theorem slowRot_mul {G : K → Lift → ℝ} (hF : SeedTaperReg A.toSeedTaperWindow F)
    (hG : SeedTaperReg A.toSeedTaperWindow G) (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.slowRot a (fun k q ↦ F k q * G k q) k q =
      A.slowRot a F k q * G k q + F k q * A.slowRot a G k q := by
  rw [slowRot_eq, slowRot_eq, slowRot_eq]
  exact seedTaperDir_mul hF hG _ hq

end SeedTaperAtlas

/-- The chart positions divided by the square of the radius. -/
private theorem abs_div_radius_sq_le {ι : Type*} {N Λ : ℕ} {aStar : ℝ}
    (P : SeedTaperPacketFamily ι N Λ aStar) {k : P.ChartIndex} {y : ℝ × ℝ}
    (hy : y ∈ P.atlas.disk k) :
    |y.1 / P.J k.1 ^ 2| ≤ P.eps k.1 ∧ |y.2 / P.J k.1 ^ 2| ≤ P.eps k.1 := by
  have hJ : 0 < P.J k.1 ^ 2 := pow_pos (P.J_pos k.1) 2
  have h1 : frameChartPlanarNorm y < 5 * P.D k.1 := lt_of_lt_of_le hy (P.chartRadius_le k)
  have h2 : frameChartPlanarNorm y ^ 2 = y.1 ^ 2 + y.2 ^ 2 := frameChart_pair_norm_sq y
  have hD := P.D_ge k.1
  have h3 := P.D_sq_le k.1
  have h4 : 5 * P.D k.1 ≤ P.eps k.1 * P.J k.1 ^ 2 := by nlinarith only [hD, h3]
  have h5 : 0 ≤ frameChartPlanarNorm y := norm_nonneg _
  have key {x : ℝ} (hx : x ^ 2 ≤ frameChartPlanarNorm y ^ 2) :
      |x / P.J k.1 ^ 2| ≤ P.eps k.1 := by
    rw [abs_div, abs_of_pos hJ, div_le_iff₀ hJ]
    exact ((abs_le_of_sq_le_sq hx h5).trans h1.le).trans h4
  exact ⟨key (by linarith only [h2, sq_nonneg y.2]), key (by linarith only [h2, sq_nonneg y.1])⟩

private theorem abs_flux_error_le {e R a₁ a₂ g₁₁ g₁₂ g₂₂ Φ₁ Φ₂ p₁₁ p₂₁ p₁₂ p₂₂ B : ℝ} (he : 0 ≤ e)
    (hR : |R| ≤ B) (h₁ : |a₁| ≤ e) (h₂ : |a₂| ≤ e) (g₁ : |g₁₁| ≤ 25 * e) (g₂ : |g₁₂| ≤ 25 * e)
    (g₃ : |g₂₂| ≤ 25 * e) (f₁ : |Φ₁| ≤ B) (f₂ : |Φ₂| ≤ B) (b₁ : |p₁₁| ≤ B) (b₂ : |p₂₁| ≤ B)
    (b₃ : |p₁₂| ≤ B) (b₄ : |p₂₂| ≤ B) :
    |e * R + -2 * a₁ * Φ₁ + -2 * a₂ * Φ₂ - g₁₁ * p₁₁ - g₁₂ * p₂₁ - g₁₂ * p₁₂ - g₂₂ * p₂₂| ≤
      105 * B * e := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hR
  have key {x y c : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ c) (hy : |y| ≤ B) :
      -(c * B) ≤ x * y ∧ x * y ≤ c * B := by
    rw [← abs_le, abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hc
  have h25 : 0 ≤ 25 * e := by positivity
  have k₀ := key he ((abs_of_nonneg he).le) hR
  have k₁ := key he h₁ f₁
  have k₂ := key he h₂ f₂
  have k₃ := key h25 g₁ b₁
  have k₄ := key h25 g₂ b₂
  have k₅ := key h25 g₂ b₃
  have k₆ := key h25 g₃ b₄
  exact abs_le.2 ⟨by linarith only [k₀.1, k₁.2, k₂.2, k₃.2, k₄.2, k₅.2, k₆.2],
    by linarith only [k₀.2, k₁.1, k₂.1, k₃.1, k₄.1, k₅.1, k₆.1]⟩

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The density of the flux of the outgoing primitive at `κ = 1`. -/
@[expose] def fluxDensity (a : Plane) (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  seedTaperZero (seedTaperDir (seedTaperTimeDir H.family.atlas.time) H.family.outgoing) k q *
    seedTaperZero (H.family.atlas.rot a H.family.outgoing) k q

/-- Section 3.4, (3.35): the divergence of the mean flux in a chart is the planar divergence of the
flux of the envelope up to a multiple of `ε`. -/
theorem exists_fluxMean_le (ho : H.family.atlas.Good H.family.outgoing) :
    ∃ C ≥ (0 : ℝ), ∀ k, ∀ q ∈ H.family.atlas.dom k,
      |1 / 2 * ∑ a, H.family.atlas.slowRot a (seedTaperMean (H.fluxDensity a)) k q -
        (fderiv ℝ (angularFluxX N Λ (H.family.chartEnvelope k)) q.1.2 (1, 0) +
          fderiv ℝ (angularFluxY N Λ (H.family.chartEnvelope k)) q.1.2 (0, 1))| ≤ C * k.1.eps := by
  let S := H.family.atlas
  have hlo (k : H.family.ChartIndex) : S.lo k < 0 := by change (-2 : ℝ) < 0; norm_num
  let Q : H.family.ChartIndex → Lift → ℝ := seedTaperZero H.family.outgoing
  have hQ : S.Good Q := ho.zero_slice
  let D : H.family.ChartIndex → Lift → ℝ :=
    seedTaperZero (seedTaperDir (seedTaperTimeDir S.time) H.family.outgoing)
  have hD : S.Good D := ho.dirT.zero_slice
  let g (v : Angles) : H.family.ChartIndex → Lift → ℝ := fun k q ↦
    S.shear * seedTaperDir (0, v) Q k q
  have hg (v : Angles) : SeedTaperClass S.toSeedTaperWindow (g v) :=
    (hQ.1.dir (0, v)).const_mul (c := fun _ ↦ S.shear) (C := |S.shear|) fun _ ↦ le_rfl
  let Φ (v : Angles) : H.family.ChartIndex → Lift → ℝ := seedTaperMean fun k q ↦ D k q * g v k q
  have hΦ (v : Angles) : SeedTaperClass S.toSeedTaperWindow (Φ v) := (hD.1.mul (hg v)).mean
  let Ψ (a : Plane) : H.family.ChartIndex → Lift → ℝ :=
    seedTaperMean fun k q ↦ D k q * S.slowRot a Q k q
  have hs (a : Plane) : SeedTaperClass S.toSeedTaperWindow (S.slowRot a Q) :=
    SeedTaperAtlas.slowRot_class hQ.1 a
  have hΨ (a : Plane) : SeedTaperClass S.toSeedTaperWindow (Ψ a) := (hD.1.mul (hs a)).mean
  let f₁ (a : Plane) : H.family.ChartIndex → Lift → ℝ := fun k q ↦ (S.frame a k q).1
  let f₂ (a : Plane) : H.family.ChartIndex → Lift → ℝ := fun k q ↦ (S.frame a k q).2
  have hf (a : Plane) := S.frame_class a
  have hcst (c : H.family.ChartIndex → ℝ) : SeedTaperReg S.toSeedTaperWindow fun k _ ↦ c k :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  -- The mean flux in terms of the fluxes in the chart.
  have hM (a : Plane) : ∀ k, EqOn (seedTaperMean (H.fluxDensity a) k)
      (fun q ↦ k.1.eps * Ψ a k q + (f₁ a k q * Φ (1, 0) k q + f₂ a k q * Φ (0, 1) k q))
        (S.dom k) := by
    intro k q hq
    have h1 : seedTaperMean (H.fluxDensity a) k q = seedTaperMean (fun k q ↦
        k.1.eps * (D k q * S.slowRot a Q k q) + (f₁ a k q * (D k q * g (1, 0) k q) +
          f₂ a k q * (D k q * g (0, 1) k q))) k q := by
      refine seedTaperMean_congr (W := S.toSeedTaperWindow) (fun k q hq ↦ ?_) hq
      have h2 : seedTaperZero (S.rot a H.family.outgoing) k q = S.rot a Q k q :=
        (SeedTaperAtlas.zero_rot ho.1.reg hlo a hq).symm
      change D k q * seedTaperZero (S.rot a H.family.outgoing) k q = _
      rw [h2, S.rot_eq, SeedTaperAtlas.fastRot]
      change _ * (k.1.eps * _ + _) = _
      simp only [f₁, f₂, g]
      ring
    have r₁ := (hD.1.mul (hs a)).reg
    have r₂ := (hD.1.mul (hg (1, 0))).reg
    have r₃ := (hD.1.mul (hg (0, 1))).reg
    refine h1.trans ((seedTaperMean_add ((hcst fun k ↦ k.1.eps).mul r₁)
      (((hf a).1.reg.mul r₂).add ((hf a).2.reg.mul r₃)) hq).trans ?_)
    refine congrArg₂ (· + ·) (seedTaperMean_const_mul (fun k ↦ k.1.eps) _ k q) ?_
    refine (seedTaperMean_add ((hf a).1.reg.mul r₂) ((hf a).2.reg.mul r₃) hq).trans ?_
    exact congrArg₂ (· + ·) (seedTaperMean_slow_mul (W := S.toSeedTaperWindow)
      (fun _ _ _ _ _ ↦ rfl) _ hq) (seedTaperMean_slow_mul (W := S.toSeedTaperWindow)
        (fun _ _ _ _ _ ↦ rfl) _ hq)
  -- The derivatives of the fluxes in the chart.
  have hflux {X : ℝ × ℝ → ℝ} {v : Angles} {k : H.family.ChartIndex}
      (hX : ∀ q ∈ S.dom k, Φ v k q = X q.1.2) (w : ℝ × ℝ) {q : Lift} (hq : q ∈ S.dom k) :
      fderiv ℝ X q.1.2 w = seedTaperDir ((0, w), 0) (Φ v) k q := by
    let sec : ℝ × ℝ → Lift := fun y ↦ ((q.1.1, y), q.2)
    have h1 : HasFDerivAt sec (((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).prod 0) q.1.2 :=
      (hasFDerivAt_prodMk_right q.1.1 q.1.2).prodMk (hasFDerivAt_const q.2 q.1.2)
    have h2 : X =ᶠ[𝓝 q.1.2] Φ v k ∘ sec := by
      filter_upwards [h1.continuousAt.preimage_mem_nhds ((S.isOpen_dom k).mem_nhds hq)] with y hy
      exact (hX (sec y) hy).symm
    rw [h2.fderiv_eq]
    have h3 : HasFDerivAt (Φ v k) (fderiv ℝ (Φ v k) q) (sec q.1.2) :=
      ((hΦ v).reg.differentiableAt hq).hasFDerivAt
    exact DFunLike.congr_fun (h3.comp q.1.2 h1).fderiv w
  have hP (k : H.family.ChartIndex) (y : ℝ × ℝ) :
      (fun θ : Angles ↦ H.family.outgoing k ((0, y), θ)) = H.incoming k y := by
    rw [H.outgoing_zero]
    exact (H.incoming_eq k y).symm
  have hdg (v : Angles) {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ S.dom k) :
      g v k q = fderiv ℝ (H.incoming k q.1.2) q.2 (S.shear • v) := by
    have h1 := H.outgoing_dir_fast ho.1.reg v hq
    rw [hP] at h1
    change S.shear * seedTaperDir (0, v) (seedTaperZero H.family.outgoing) k q = _
    rw [SeedTaperAtlas.zero_dir ho.1.reg hlo rfl hq, map_smul, smul_eq_mul]
    exact congrArg (S.shear * ·) h1
  have hX (k : H.family.ChartIndex) : ∀ q ∈ S.dom k,
      Φ (1, 0) k q = angularFluxX N Λ (H.family.chartEnvelope k) q.1.2 := by
    intro q hq
    unfold angularFluxX
    rw [← H.incoming_eq]
    refine congrArg angularMean (funext fun θ ↦ ?_)
    have hq' : ((q.1, θ) : Lift) ∈ S.dom k := ⟨hq.1, mem_univ _⟩
    refine congrArg₂ (· * ·) (H.outgoing_time k ho.1.reg hq') ((hdg (1, 0) hq').trans ?_)
    refine congrArg (fderiv ℝ (H.incoming k q.1.2) θ) (Prod.ext ?_ ?_)
    · exact mul_one _
    · exact mul_zero _
  have hY (k : H.family.ChartIndex) : ∀ q ∈ S.dom k,
      Φ (0, 1) k q = angularFluxY N Λ (H.family.chartEnvelope k) q.1.2 := by
    intro q hq
    unfold angularFluxY
    rw [← H.incoming_eq]
    refine congrArg angularMean (funext fun θ ↦ ?_)
    have hq' : ((q.1, θ) : Lift) ∈ S.dom k := ⟨hq.1, mem_univ _⟩
    refine congrArg₂ (· * ·) (H.outgoing_time k ho.1.reg hq') ((hdg (0, 1) hq').trans ?_)
    refine congrArg (fderiv ℝ (H.incoming k q.1.2) θ) (Prod.ext ?_ ?_)
    · exact mul_zero _
    · exact mul_one _
  -- The bounds.
  obtain ⟨b₀, hb₀, h₀⟩ := H.family.exists_abs_le ((seedTaperClass_const (c := fun _ ↦ 1 / 2)
    (C := 1) fun _ ↦ by norm_num).mul (SeedTaperClass.sum Finset.univ
      (F := fun a ↦ S.slowRot a (Ψ a)) fun a _ ↦ SeedTaperAtlas.slowRot_class (hΨ a) a))
  obtain ⟨b₁, hb₁, h₁⟩ := H.family.exists_abs_le (hΦ (1, 0))
  obtain ⟨b₂, hb₂, h₂⟩ := H.family.exists_abs_le (hΦ (0, 1))
  obtain ⟨b₃, hb₃, h₃⟩ := H.family.exists_abs_le ((hΦ (1, 0)).dir ((0, (1, 0)), 0))
  obtain ⟨b₄, hb₄, h₄⟩ := H.family.exists_abs_le ((hΦ (1, 0)).dir ((0, (0, 1)), 0))
  obtain ⟨b₅, hb₅, h₅⟩ := H.family.exists_abs_le ((hΦ (0, 1)).dir ((0, (1, 0)), 0))
  obtain ⟨b₆, hb₆, h₆⟩ := H.family.exists_abs_le ((hΦ (0, 1)).dir ((0, (0, 1)), 0))
  let B := b₀ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆
  have hBdef : B = b₀ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := rfl
  refine ⟨105 * B, by positivity, fun k q hq ↦ ?_⟩
  rw [hflux (hX k) (1, 0) hq, hflux (hY k) (0, 1) hq]
  have hsplit (a : Plane) : S.slowRot a (seedTaperMean (H.fluxDensity a)) k q =
      k.1.eps * S.slowRot a (Ψ a) k q +
        ((S.slowRot a (f₁ a) k q * Φ (1, 0) k q + f₁ a k q *
            (f₁ a k q * seedTaperDir ((0, (1, 0)), 0) (Φ (1, 0)) k q +
              f₂ a k q * seedTaperDir ((0, (0, 1)), 0) (Φ (1, 0)) k q)) +
          (S.slowRot a (f₂ a) k q * Φ (0, 1) k q + f₂ a k q *
            (f₁ a k q * seedTaperDir ((0, (1, 0)), 0) (Φ (0, 1)) k q +
              f₂ a k q * seedTaperDir ((0, (0, 1)), 0) (Φ (0, 1)) k q))) := by
    rw [SeedTaperAtlas.slowRot_congr (hM a) a hq, SeedTaperAtlas.slowRot_add
      ((hcst fun k ↦ k.1.eps).mul (hΨ a).reg) (((hf a).1.reg.mul (hΦ (1, 0)).reg).add
        ((hf a).2.reg.mul (hΦ (0, 1)).reg)) a hq,
      SeedTaperAtlas.slowRot_const_mul (fun k ↦ k.1.eps) (hΨ a).reg a hq,
      SeedTaperAtlas.slowRot_add ((hf a).1.reg.mul (hΦ (1, 0)).reg)
        ((hf a).2.reg.mul (hΦ (0, 1)).reg) a hq,
      SeedTaperAtlas.slowRot_mul (hf a).1.reg (hΦ (1, 0)).reg a hq,
      SeedTaperAtlas.slowRot_mul (hf a).2.reg (hΦ (0, 1)).reg a hq]
    rfl
  have hgram := S.half_sum_frame_mul (k := k) (q := q) hq.1.2
  have hdiv := S.half_sum_slowRot_frame hq
  have hsmall := H.family.sq_div_radius_le (k := k) (y := q.1.2) hq.1.2
  have hlin := abs_div_radius_sq_le H.family (k := k) (y := q.1.2) hq.1.2
  have hsum : 1 / 2 * ∑ a, S.slowRot a (seedTaperMean (H.fluxDensity a)) k q =
      k.1.eps * (1 / 2 * ∑ a, S.slowRot a (Ψ a) k q) +
        (1 / 2 * ∑ a, S.slowRot a (f₁ a) k q) * Φ (1, 0) k q +
        (1 / 2 * ∑ a, S.slowRot a (f₂ a) k q) * Φ (0, 1) k q +
        (1 / 2 * ∑ a, f₁ a k q * f₁ a k q) * seedTaperDir ((0, (1, 0)), 0) (Φ (1, 0)) k q +
        (1 / 2 * ∑ a, f₁ a k q * f₂ a k q) * seedTaperDir ((0, (0, 1)), 0) (Φ (1, 0)) k q +
        (1 / 2 * ∑ a, f₁ a k q * f₂ a k q) * seedTaperDir ((0, (1, 0)), 0) (Φ (0, 1)) k q +
        (1 / 2 * ∑ a, f₂ a k q * f₂ a k q) * seedTaperDir ((0, (0, 1)), 0) (Φ (0, 1)) k q := by
    simp only [hsplit, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have g₁ := hgram.1
  have g₂ := hgram.2.1
  have g₃ := hgram.2.2
  have d₁ := hdiv.1
  have d₂ := hdiv.2
  have h7 := abs_flux_error_le (R := 1 / 2 * ∑ a, S.slowRot a (Ψ a) k q)
    (g₁₁ := q.1.2.1 ^ 2 / k.1.radius ^ 2) (g₁₂ := q.1.2.1 * q.1.2.2 / k.1.radius ^ 2)
    (g₂₂ := q.1.2.2 ^ 2 / k.1.radius ^ 2) (B := B) k.1.eps_pos.le
    ((h₀ k q hq).trans (by linarith only [hBdef, hb₁, hb₂, hb₃, hb₄, hb₅, hb₆]))
    hlin.1 hlin.2 ((abs_of_nonneg (by positivity)).trans_le hsmall.1) hsmall.2.2
    ((abs_of_nonneg (by positivity)).trans_le hsmall.2.1)
    ((h₁ k q hq).trans (by linarith only [hBdef, hb₀, hb₂, hb₃, hb₄, hb₅, hb₆]))
    ((h₂ k q hq).trans (by linarith only [hBdef, hb₀, hb₁, hb₃, hb₄, hb₅, hb₆]))
    ((h₃ k q hq).trans (by linarith only [hBdef, hb₀, hb₁, hb₂, hb₄, hb₅, hb₆]))
    ((h₄ k q hq).trans (by linarith only [hBdef, hb₀, hb₁, hb₂, hb₃, hb₅, hb₆]))
    ((h₅ k q hq).trans (by linarith only [hBdef, hb₀, hb₁, hb₂, hb₃, hb₄, hb₆]))
    ((h₆ k q hq).trans (by linarith only [hBdef, hb₀, hb₁, hb₂, hb₃, hb₄, hb₅]))
  refine (le_of_eq (congrArg abs ?_)).trans h7
  rw [hsum]
  change 1 / 2 * ∑ a, f₁ a k q * f₁ a k q = 1 - q.1.2.1 ^ 2 / k.1.radius ^ 2 at g₁
  change 1 / 2 * ∑ a, f₁ a k q * f₂ a k q = -(q.1.2.1 * q.1.2.2 / k.1.radius ^ 2) at g₂
  change 1 / 2 * ∑ a, f₂ a k q * f₂ a k q = 1 - q.1.2.2 ^ 2 / k.1.radius ^ 2 at g₃
  change 1 / 2 * ∑ a, S.slowRot a (f₁ a) k q = -2 * q.1.2.1 / k.1.radius ^ 2 at d₁
  change 1 / 2 * ∑ a, S.slowRot a (f₂ a) k q = -2 * q.1.2.2 / k.1.radius ^ 2 at d₂
  rw [g₁, g₂, g₃, d₁, d₂]
  change _ = k.1.eps * _ + -2 * (q.1.2.1 / k.1.radius ^ 2) * Φ (1, 0) k q +
    -2 * (q.1.2.2 / k.1.radius ^ 2) * Φ (0, 1) k q - _ - _ - _ - _
  ring

end SeedTaperHistory

end NLW
