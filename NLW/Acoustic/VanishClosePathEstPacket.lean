module

public import NLW.Scalar.PacketLargeMomentum

import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tangency exclusion at a packet for controls bounded by `V`

Lemma 7.5 and class (i) of Proposition 7.1. The controls of class (i) are bounded by a numerical
constant `C₀`, which is larger than two. The estimates of `NLW.Scalar.PacketRayTangency` and
`NLW.Scalar.PacketLargeMomentum` are for controls bounded by two; here they are proved for controls
bounded by any `V ≥ 0`, with explicit dependence of the budgets on `V`.

* `packet_ray_pointwise_bounds_of_control`: angular speed, angular force and radial error.
* `packet_ray_cosine_gt_of_control`: the exclusion on the round sphere.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace

namespace NLW

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial error, angular force and angular speed in a round frame, for a control bounded by `V`
(proof of Lemma 7.5). -/
theorem packet_ray_pointwise_bounds_of_control {α δ Λ B V v b C br : ℝ} {U Ur Cy byy : E}
    (Uy : E →L[ℝ] E) (p : ℝ × E)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΛ : 0 < Λ) (hB : 1 ≤ B) (hV : 0 ≤ V)
    (hδ : |δ| ≤ 1) (hv : |v| ≤ V) (hb : b ≤ 3 / 2) (hb₁ : |b - 1| ≤ B * α)
    (hC : 1 / B ≤ C) (hCB : C ≤ B) (hU : ‖U‖ ≤ B)
    (hCy : ‖Cy‖ ≤ B / Λ) (hby : ‖byy‖ ≤ B * α) (hUy : ‖Uy‖ ≤ B)
    (hbr : |br| ≤ B) (hUr : ‖Ur‖ ≤ B / α)
    (hk : 0 < rayFiberK α b C U p) :
    let k := rayFiberK α b C U p
    let n := rayFiberRho α b U p / k
    let Z := 2 * (1 + B ^ 2)
    let q := C / (√α * k)
    let drift := (n + v) • U
    let F := (-‖p.2‖ ^ 2 / (2 * √α * k)) • Cy +
      (n + v) • ((p.1 / √α) • byy + Uy p.2) + (δ * v) • p.2
    let err := (n + v) * (br * p.1 + √α * ⟪Ur, p.2⟫) + δ * v * p.1
    ‖p.2‖ ≤ B * k ∧ |p.1| ≤ Z * k ∧ ‖drift‖ ≤ (1 + V) * B ∧
    ‖q • p.2 - drift‖ ≤ (B ^ 2 + (1 + V) * B) / √α ∧
    ‖F‖ ≤ (B ^ 3 / (2 * Λ) + ((1 + V) * (B * Z + B ^ 2) + V * B) * √α) * k / √α ∧
    |err| ≤ ((1 + V) * (B * Z + B ^ 2) + V * Z) * k / √α := by
  dsimp only
  let k := rayFiberK α b C U p
  let Z := 2 * (1 + B ^ 2)
  let a := √α
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have ha₁ : a ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα₁
  have ha₂ : a ^ 2 = α := Real.sq_sqrt hα.le
  have hBp : 0 < B := by linarith only [hB]
  have hW : 0 ≤ 1 + V := by linarith only [hV]
  have hCp : 0 < C := (div_pos (by norm_num) hBp).trans_le hC
  have hb₂ : b < 2 := by linarith only [hb]
  have hCY : 1 ≤ C * B ^ 2 := by
    calc
      1 ≤ B := hB
      _ = (1 / B) * B ^ 2 := by field_simp
      _ ≤ C * B ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  obtain ⟨hη, hτ, _⟩ := outer_ray_momentum_bounds U p hCp hb₂ hb₁ hU hBp.le hCY
  have hZ : (1 + a * B * B) / (2 - b) ≤ Z := by
    apply (div_le_iff₀ (sub_pos.mpr hb₂)).2
    have h := mul_le_mul_of_nonneg_right ha₁ (sq_nonneg B)
    have hb' : 1 / 2 ≤ 2 - b := by linarith only [hb]
    have hz := mul_le_mul_of_nonneg_left hb' (show 0 ≤ Z by dsimp [Z]; positivity)
    dsimp [Z] at hz ⊢
    linarith only [h, hz]
  have hZ₀ : 0 ≤ Z := by dsimp [Z]; positivity
  have hτ' : |p.1| ≤ Z * k := hτ.trans (mul_le_mul_of_nonneg_right hZ hk.le)
  let n := rayFiberRho α b U p / k
  have hn : |n| ≤ 1 := by
    have hs : k ^ 2 = rayFiberRho α b U p ^ 2 + C * ‖p.2‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hr : |rayFiberRho α b U p| ≤ k := by
      apply (sq_le_sq₀ (abs_nonneg _) hk.le).mp
      rw [sq_abs, hs]
      exact le_add_of_nonneg_right (by positivity)
    dsimp [n]
    rw [abs_div, abs_of_pos hk, div_le_one hk]
    exact hr
  have hnv : |n + v| ≤ 1 + V := (abs_add_le _ _).trans (add_le_add hn hv)
  have hdv : |δ * v| ≤ V := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hδ hv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hDrift : ‖(n + v) • U‖ ≤ (1 + V) * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hnv hU (norm_nonneg _) hW
  have hVel : ‖(C / (a * k)) • p.2 - (n + v) • U‖ ≤ (B ^ 2 + (1 + V) * B) / a := by
    have hq : 0 ≤ C / (a * k) := by positivity
    have hmain : ‖(C / (a * k)) • p.2‖ ≤ B ^ 2 / a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
      calc
        _ ≤ (B / (a * k)) * (B * k) :=
          mul_le_mul (div_le_div_of_nonneg_right hCB (by positivity)) hη
            (norm_nonneg _) (by positivity)
        _ = _ := by field_simp [(show k ≠ 0 from hk.ne'), ha.ne']
    have hd : (1 + V) * B ≤ (1 + V) * B / a :=
      (le_div_iff₀ ha).2 (mul_le_of_le_one_right (by positivity) ha₁)
    exact (norm_sub_le _ _).trans
      (by linarith only [hmain, hDrift, hd, add_div (B ^ 2) ((1 + V) * B) a])
  have hCy' : ‖(-‖p.2‖ ^ 2 / (2 * a * k)) • Cy‖ ≤ B ^ 3 / (2 * Λ) * k / a := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (show 0 < 2 * a * k by positivity)]
    calc
      _ ≤ ((B * k) ^ 2 / (2 * a * k)) * (B / Λ) :=
        mul_le_mul (div_le_div_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hη) (by positivity)) hCy
          (by positivity) (by positivity)
      _ = _ := by field_simp [(show k ≠ 0 from hk.ne'), ha.ne']
  have hby' : ‖(p.1 / a) • byy‖ ≤ B * Z * k * a := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ha]
    calc
      _ ≤ (Z * k / a) * (B * α) :=
        mul_le_mul (div_le_div_of_nonneg_right hτ' ha.le) hby (norm_nonneg _) (by positivity)
      _ = _ := by rw [← ha₂]; field_simp
  have hUy' : ‖Uy p.2‖ ≤ B ^ 2 * k := calc
    _ ≤ ‖Uy‖ * ‖p.2‖ := Uy.le_opNorm _
    _ ≤ B * (B * k) := mul_le_mul hUy hη (norm_nonneg _) hBp.le
    _ = _ := by ring
  have hmid : ‖(n + v) • ((p.1 / a) • byy + Uy p.2)‖ ≤ (1 + V) * (B * Z + B ^ 2) * k := by
    rw [norm_smul, Real.norm_eq_abs]
    rw [mul_assoc (1 + V)]
    apply mul_le_mul hnv _ (norm_nonneg _) hW
    have hsmall := mul_le_of_le_one_right (show 0 ≤ B * Z * k by positivity) ha₁
    exact (norm_add_le _ _).trans (by linarith only [hby', hUy', hsmall])
  have hdη : ‖(δ * v) • p.2‖ ≤ V * B * k := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_assoc] using mul_le_mul hdv hη (norm_nonneg _) hV
  have hF := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hCy' hmid)) hdη)
  have hbr' : |br * p.1| ≤ B * Z * k := by
    rw [abs_mul, mul_assoc B Z k]
    exact mul_le_mul hbr hτ' (abs_nonneg _) hBp.le
  have hUr' : |a * ⟪Ur, p.2⟫| ≤ B ^ 2 * k / a := by
    rw [abs_mul, abs_of_pos ha]
    calc
      _ ≤ a * (B / α * (B * k)) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hUr hη (norm_nonneg _) (by positivity))) ha.le
      _ = _ := by rw [← ha₂]; field_simp
  have hrad : |(n + v) * (br * p.1 + a * ⟪Ur, p.2⟫)| ≤ (1 + V) * (B * Z + B ^ 2) * k / a := by
    rw [abs_mul]
    have hbrSmall : B * Z * k ≤ B * Z * k / a :=
      (le_div_iff₀ ha).2 (mul_le_of_le_one_right (by positivity) ha₁)
    have h := mul_le_mul hnv ((abs_add_le _ _).trans
      (add_le_add (hbr'.trans hbrSmall) hUr')) (abs_nonneg _) hW
    convert h using 1
    ring
  have hdτ : |δ * v * p.1| ≤ V * Z * k / a := by
    rw [abs_mul]
    have h := mul_le_mul hdv hτ' (abs_nonneg _) hV
    apply h.trans
    apply (le_div_iff₀ ha).2
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ha₁
  refine ⟨hη, hτ', hDrift, hVel, ?_, (abs_add_le _ _).trans ?_⟩
  · convert hF using 1
    field_simp
    ring
  · convert add_le_add hrad hdτ using 1
    ring

end Pointwise

section Round

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem vcPacket_ac_inner_left {f : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (u : E) :
    AbsolutelyContinuousOnInterval (fun s ↦ ⟪u, f s⟫) a b :=
  (innerSL ℝ u).lipschitzWith.comp_absolutelyContinuousOnInterval hf

private theorem vcPacket_ac_restrict {X : Type*} [PseudoMetricSpace X] {f : ℝ → X}
    {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) (hf : AbsolutelyContinuousOnInterval f a b)
    (h : Icc c e ⊆ Icc a b) : AbsolutelyContinuousOnInterval f c e := by
  apply hf.mono
  rwa [uIcc_of_le hce, uIcc_of_le hab]

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Lemma 7.5 on bounded magnitudes, for controls bounded by `V`. The point tested is time zero of
the ray, the ray is used on the forward window `[0, T]`, and the angular variable lies on the round
sphere of radius `J` with its great-circle distance. All bounds on the coefficients, the magnitude
and the force are used only in the slab `κ ≤ A`. The proof keeps a hypothetical near-tangent ray
(`|n(0)| ≤ n₀`) in the slab until it derives a contradiction; no confinement of other rays is
asserted. -/
theorem packet_ray_cosine_gt_of_control
    {α δ Λ J B V Cnear Cgrowth c₁ c₅ n₀ A kMax ε cA d T : ℝ}
    (jet : ℝ → PacketRayJet E) (τ κ v : ℝ → ℝ) (η : ℝ → E)
    (y : ℝ → Metric.sphere (0 : E) J) (center : ι → Metric.sphere (0 : E) J)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΛ : 0 < Λ) (hJ : 0 < J) (hB : 1 ≤ B) (hV : 0 ≤ V)
    (hδ : |δ| ≤ 1) (hc₁ : 0 < c₁) (hc₅ : 0 < c₅) (hkMax : 0 < kMax)
    (hcA : 0 < cA) (hd : 0 < d) (hT : 0 ≤ T) (hA : 2 < A)
    (hn₀ : n₀ ≤ 1 / 2) (hκ₀ : κ 0 ≤ 2)
    (hCnear : (jet 0).C ≤ Cnear) (hsize : Cnear * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4)
    (hκ : ContinuousOn κ (Icc 0 T))
    (hτ : AbsolutelyContinuousOnInterval τ 0 T)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hcenters : ∀ ⦃i j⦄, i ≠ j → d ≤ J * packetRoundAngle (center i) (center j))
    (hcontrol : ∀ᵐ s ∂volume.restrict (Icc 0 T), |v s| ≤ V)
    (hcoeff : ∀ s ∈ Icc 0 T, κ s ≤ A →
      let j := jet s
      j.b ≤ 3 / 2 ∧ |j.b - 1| ≤ B * α ∧
        1 / B ≤ j.C ∧ j.C ≤ B ∧ ‖j.U‖ ≤ B ∧
        ‖j.Cy‖ ≤ B / Λ ∧ ‖j.byy‖ ≤ B * α ∧ ‖j.Uy‖ ≤ B ∧
        |j.br| ≤ B ∧ ‖j.Ur‖ ≤ B / α)
    (hCgrowth : ∀ s ∈ Icc 0 T, κ s ≤ A →
      Cgrowth * (1 + max (κ s) 0) ≤ (jet s).C)
    (hAforce : kMax ^ 2 < Cgrowth * (1 + A) * c₁ ^ 2)
    (houtside : ∀ s ∈ Icc 0 T, κ s ≤ A →
      (∀ i, d / 4 ≤ J * packetRoundAngle (y s) (center i)) → (jet s).Cr ≤ -(cA * ε ^ 2 / α))
    (hmagnitude : ∀ s ∈ Icc 0 T, κ s ≤ A →
      0 < (jet s).magnitude α (τ s, η s) ∧ (jet s).magnitude α (τ s, η s) ≤ kMax)
    (hstart : c₅ ≤ (jet 0).magnitude α (τ 0, η 0))
    (hHamilton : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      let j := jet s
      let p := (τ s, η s)
      ∃ (dy dη : E) (dτ : ℝ),
        HasDerivAt (fun t ↦ (y t : E)) dy s ∧
        HasDerivAt τ dτ s ∧ HasDerivAt η dη s ∧
        (∀ w : E, ⟪dy, w⟫ =
          fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p (0, (√α)⁻¹ • w)) ∧
        (∀ (r : ℝ) (w : E),
          dτ * r + √α * ⟪dη + (⟪dy, η s⟫ / J ^ 2) • (y s : E), w⟫ =
            -deriv (j.baseHamiltonian α (v s) p r w) 0 +
            δ * v s * (τ s * r + √α * ⟪η s, w⟫)))
    (hposition : AbsolutelyContinuousOnInterval (fun t ↦ (y t : E)) 0 T) :
    let Z := 2 * (1 + B ^ 2)
    let speedMax := B ^ 2 + (1 + V) * B
    let errorBound := ((1 + V) * (B * Z + B ^ 2) + V * Z) * kMax
    let angularBound := (B ^ 3 / (2 * Λ) + ((1 + V) * (B * Z + B ^ 2) + V * B) * √α +
        speedMax * B / J) * kMax / √α
    2 * d ≤ c₁ / (2 * B * kMax * √α) * T →
    angularBound * T ≤ c₁ / 100 →
    (1 + V) * B ≤ c₁ / (100 * B * kMax * √α) →
    errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) →
    80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d →
    n₀ < |(jet 0).cosine α (τ 0, η 0)| := by
  dsimp only
  intro htime himpulse hdriftSmall herrorSmall hseparation
  by_contra! hn
  obtain ⟨arc, harc, harc₀, hspeed⟩ :=
    exists_absolutelyContinuousOnInterval_arclength hT hposition
  have hsphere (s : ℝ) : ‖(y s : E)‖ = J := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (y s).property
  let k (s : ℝ) := (jet s).magnitude α (τ s, η s)
  let vel (s : ℝ) := (jet s).velocity α (v s) (τ s, η s)
  let F (s : ℝ) := (jet s).angularForce α δ (v s) (τ s, η s)
  let err (s : ℝ) := (jet s).radialError α δ (v s) (τ s, η s)
  let Dη (s : ℝ) := F s - (⟪vel s, η s⟫ / J ^ 2) • (y s : E)
  let Z := 2 * (1 + B ^ 2)
  let speedMax := B ^ 2 + (1 + V) * B
  let errorBound := ((1 + V) * (B * Z + B ^ 2) + V * Z) * kMax
  let rate := (B ^ 3 / (2 * Λ) + ((1 + V) * (B * Z + B ^ 2) + V * B) * √α +
        speedMax * B / J) * kMax / √α
  have hBp : 0 < B := by linarith only [hB]
  have hW : 0 < 1 + V := by linarith only [hV]
  have hsqrt := Real.sqrt_pos.mpr hα
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hS : 0 < speedMax := by dsimp [speedMax]; positivity
  have hr : 0 ≤ rate := by dsimp [rate]; positivity
  have h0 : 0 ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hκ0A : κ 0 ≤ A := hκ₀.trans hA.le
  have hinitial : 2 * c₁ ≤ ‖η 0‖ := by
    obtain ⟨_, _, hC, _⟩ := hcoeff 0 h0 hκ0A
    exact packet_ray_initial_angular (jet 0).U (τ 0, η 0)
      ((div_pos (by norm_num) hBp).trans_le hC) hCnear hc₁ hc₅ hn₀ hstart hn hsize
  have hequations : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      HasDerivAt (fun t ↦ (y t : E)) (vel s) s ∧ HasDerivAt arc ‖vel s‖ s ∧
      HasDerivAt τ (-(jet s).Cr * ‖η s‖ ^ 2 / (2 * k s) + err s) s ∧
      HasDerivAt η (Dη s) s := by
    filter_upwards [hHamilton, hspeed, ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := 0) (b := T))] with s heq hsp hs hslab
    obtain ⟨dy, dη, dτ, hy, ht, hη', hm, hf⟩ := heq hslab
    obtain ⟨sp, hy', ha⟩ := hsp
    rw [hy'.unique hy] at ha
    obtain ⟨hvel, hforce, hrad⟩ := PacketRayJet.eq_of_hamiltonian_pairings hα
      (hmagnitude s hs hslab).1 hm hf
    change dy = vel s at hvel
    subst dy
    have hηeq : dη = Dη s := by
      change dη + (⟪vel s, η s⟫ / J ^ 2) • (y s : E) = F s at hforce
      exact eq_sub_of_add_eq hforce
    exact ⟨hy, ha, ht.congr_deriv hrad, hη'.congr_deriv hηeq⟩
  have hbounds (s : ℝ) (hs : s ∈ Icc 0 T) (hslab : κ s ≤ A) :
      ‖η s‖ ≤ B * k s ∧ |τ s| ≤ Z * kMax ∧ (|v s| ≤ V →
      ‖((jet s).cosine α (τ s, η s) + v s) • (jet s).U‖ ≤ (1 + V) * B ∧
      ‖vel s‖ ≤ speedMax / √α ∧ ‖Dη s‖ ≤ rate ∧ |err s| ≤ errorBound / √α) := by
    obtain ⟨hb, hb₁, hC, hCB, hU, hCy, hby, hUy, hbr, hUr⟩ := hcoeff s hs hslab
    obtain ⟨hk, hkMax'⟩ := hmagnitude s hs hslab
    have hAdj : ‖(jet s).Uy.adjoint‖ ≤ B := by rwa [ContinuousLinearMap.adjoint.norm_map]
    have key (w : ℝ) (hw : |w| ≤ V) := packet_ray_pointwise_bounds_of_control
      (jet s).Uy.adjoint (τ s, η s) hα hα₁ hΛ hB hV hδ hw hb hb₁
      hC hCB hU hCy hby hAdj hbr hUr hk
    obtain ⟨hηb, hτb, -⟩ := key 0 (by rwa [abs_zero])
    refine ⟨hηb, hτb.trans (mul_le_mul_of_nonneg_left hkMax' hZ), fun hv ↦ ?_⟩
    obtain ⟨-, -, hdb, hvb, hFb, heb⟩ := key (v s) hv
    have hein : ‖η s‖ ≤ B * kMax :=
      hηb.trans (mul_le_mul_of_nonneg_left hkMax' hBp.le)
    have hgeom : ‖(⟪vel s, η s⟫ / J ^ 2) • (y s : E)‖ ≤
        (speedMax * B / J) * kMax / √α := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hJ), hsphere s]
      calc
        _ ≤ ((speedMax / √α) * (B * kMax) / J ^ 2) * J :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul hvb hein (norm_nonneg _) (by positivity)))
            (sq_nonneg _)) hJ.le
        _ = _ := by field_simp
    refine ⟨hdb, hvb, ?_, ?_⟩
    · have hF : ‖F s‖ ≤
          (B ^ 3 / (2 * Λ) + ((1 + V) * (B * Z + B ^ 2) + V * B) * √α) * kMax / √α :=
        hFb.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkMax' (by positivity)) hsqrt.le)
      apply (norm_sub_le _ _).trans
      have hsum := add_le_add hF hgeom
      convert hsum using 1
      dsimp [rate]
      ring
    · exact heb.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkMax' (by positivity)) hsqrt.le)
  have hchange (t : ℝ) (ht : t ∈ Icc 0 T) (hstaying : ∀ s ∈ Icc 0 t, κ s ≤ A) :
      ‖η t - η 0‖ ≤ c₁ / 100 := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hh := ray_norm_sub_le_of_ae_hasDerivAt ht.1 hr
        (vcPacket_ac_restrict hT ht.1 hη hsub) (df := Dη) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hequations,
        ae_restrict_of_ae_restrict_of_subset hsub hcontrol,
        ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := t))] with s he hv hs
      exact ⟨(he (hstaying s hs)).2.2.2,
        ((hbounds s (hsub hs) (hstaying s hs)).2.2 hv).2.2.1⟩)
    rw [sub_zero] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left ht.2 hr).trans himpulse)
  have hetaLower (t : ℝ) (hh : ‖η t - η 0‖ ≤ c₁ / 100) : c₁ ≤ ‖η t‖ := by
    have h := norm_sub_le (η t) (η t - η 0)
    rw [sub_sub_cancel] at h
    linarith only [h, hinitial, hh, hc₁]
  have hstay : ∀ s ∈ Icc 0 T, κ s ≤ A := by
    by_contra! hex
    obtain ⟨t, ht, hAt⟩ := hex
    let reached := Icc (0 : ℝ) T ∩ κ ⁻¹' Ici A
    have hcompact : IsCompact reached :=
      hκ.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc A
    obtain ⟨s, hs, hsfirst⟩ := hcompact.exists_isLeast
      (show reached.Nonempty from ⟨t, ht, hAt.le⟩)
    have hsT : s ∈ Icc 0 T := hs.1
    have hsA : κ s = A := by
      have hIVT := intermediate_value_Icc hsT.1 (hκ.mono (Icc_subset_Icc le_rfl hsT.2))
      obtain ⟨z, hz, hzA⟩ := hIVT ⟨hκ0A, hs.2⟩
      have hzs := hsfirst (show z ∈ reached from ⟨⟨hz.1, hz.2.trans hsT.2⟩, hzA.ge⟩)
      rwa [le_antisymm hz.2 hzs] at hzA
    have hbefore : ∀ z ∈ Icc 0 s, κ z ≤ A := by
      intro z hz
      by_contra! hzA
      have hsz := hsfirst (show z ∈ reached from ⟨⟨hz.1, hz.2.trans hsT.2⟩, hzA.le⟩)
      rw [le_antisymm hz.2 hsz, hsA] at hzA
      exact (lt_irrefl A) hzA
    have hlower := hetaLower s (hchange s hsT hbefore)
    have hk := hmagnitude s hsT hsA.le
    obtain ⟨_, _, hCs, _⟩ := hcoeff s hsT hsA.le
    have hCs₀ : 0 ≤ (jet s).C := (div_pos (by norm_num) hBp).le.trans hCs
    have hksq : k s ^ 2 = (rayFiberRho α (jet s).b (jet s).U (τ s, η s)) ^ 2 +
        (jet s).C * ‖η s‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hle := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hc₁.le (norm_nonneg _)).2 hlower) hCs₀
    have hk' := (sq_le_sq₀ hk.1.le hkMax.le).2 hk.2
    have hCgrow := hCgrowth s hsT hsA.le
    rw [hsA, max_eq_left (show 0 ≤ A by linarith only [hA])] at hCgrow
    have hCg := mul_le_mul_of_nonneg_right hCgrow (sq_nonneg c₁)
    linarith only [hAforce, hCg, hksq, hle, hk', sq_nonneg
      (rayFiberRho α (jet s).b (jet s).U (τ s, η s))]
  have hclose (s : ℝ) (hs : s ∈ Icc 0 T) : ‖η s - η 0‖ ≤ c₁ / 100 :=
    hchange s hs fun t ht ↦ hstay t ⟨ht.1, ht.2.trans hs.2⟩
  have hnormalized (s : ℝ) (hs : s ∈ Icc 0 T) :
      c₁ / (B * kMax * √α) ≤ (jet s).C / (√α * k s) * c₁ := by
    have hC := (hcoeff s hs (hstay s hs)).2.2.1
    have hk := hmagnitude s hs (hstay s hs)
    calc
      _ = (1 / B) / (√α * kMax) * c₁ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div₀ ((div_nonneg (by norm_num) hBp.le).trans hC) hC
        (mul_pos hsqrt hk.1) (mul_le_mul_of_nonneg_left hk.2 hsqrt.le)) hc₁.le
  have hspeedLower (s : ℝ) (hs : s ∈ Icc 0 T) (hv' : |v s| ≤ V) :
      c₁ / (2 * B * kMax * √α) ≤ ‖vel s‖ := by
    let q := (jet s).C / (√α * k s)
    let drift := ((jet s).cosine α (τ s, η s) + v s) • (jet s).U
    have hq : 0 < q := div_pos ((div_pos (by norm_num) hBp).trans_le
      (hcoeff s hs (hstay s hs)).2.2.1) (mul_pos hsqrt (hmagnitude s hs (hstay s hs)).1)
    have hd := ((hbounds s hs (hstay s hs)).2.2 hv').1
    have hv := norm_add_le (vel s) drift
    change ‖q • η s - drift + drift‖ ≤ _ at hv
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hq] at hv
    have hηq := mul_le_mul_of_nonneg_left (hetaLower s (hclose s hs)) hq.le
    have hnormal := hnormalized s hs
    have hden : 0 < B * kMax * √α := by positivity
    have hd' : (1 + V) * B ≤ c₁ / (B * kMax * √α) / 100 := by
      convert hdriftSmall using 1
      ring
    have hhalf : c₁ / (2 * B * kMax * √α) = c₁ / (B * kMax * √α) / 2 := by ring
    change c₁ / (B * kMax * √α) ≤ q * c₁ at hnormal
    change ‖drift‖ ≤ (1 + V) * B at hd
    rw [hhalf]
    linarith only [hd, hd', hv, hηq, hnormal, div_nonneg hc₁.le hden.le]
  have hArcC : ContinuousOn arc (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using harc.continuousOn
  have hArcEnd : 2 * d ≤ arc T := by
    have hh := sub_ge_mul_of_ae_deriv_ge hT harc (rate := c₁ / (2 * B * kMax * √α)) (by
      filter_upwards [hequations, hcontrol, ae_restrict_mem (μ := volume)
        (measurableSet_Icc (a := 0) (b := T))] with s he hv hs
      rw [(he (hstay s hs)).2.1.deriv]
      exact hspeedLower s hs hv)
    exact htime.trans (by simpa only [harc₀, sub_zero] using hh)
  have hIVT := intermediate_value_Icc hT hArcC
  rw [harc₀] at hIVT
  obtain ⟨tEnd, hEnd, hArcEnd'⟩ := hIVT ⟨by positivity, hArcEnd⟩
  let e := ‖η 0‖⁻¹ • η 0
  have he : ‖e‖ = 1 := by
    have hp : 0 < ‖η 0‖ := by linarith only [hinitial, hc₁]
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hprojDeriv : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      0 ≤ deriv (fun t ↦ ⟪e, (y t : E)⟫ - 19 / 20 * arc t) s := by
    filter_upwards [hequations, hcontrol, ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := 0) (b := T))] with s heq hv hs
    obtain ⟨hy, ha, _, _⟩ := heq (hstay s hs)
    have hh := (((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s hy).sub
      (ha.const_mul (19 / 20))).deriv
    change 0 ≤ deriv (⇑(innerSL ℝ e) ∘ (fun t ↦ (y t : E)) - fun t ↦ 19 / 20 * arc t) s
    rw [hh]
    apply sub_nonneg.mpr
    apply packet_ray_projected_tangent hc₁
    · exact div_pos ((div_pos (by norm_num) hBp).trans_le
        (hcoeff s hs (hstay s hs)).2.2.1) (mul_pos hsqrt (hmagnitude s hs (hstay s hs)).1)
    · linarith only [hinitial, hc₁]
    · exact hclose s hs
    · refine ((hbounds s hs (hstay s hs)).2.2 hv).1.trans (hdriftSmall.trans ?_)
      have hh' := div_le_div_of_nonneg_right (hnormalized s hs) (by norm_num : (0 : ℝ) ≤ 100)
      convert hh' using 1
      ring
  have hEndSub : Icc 0 tEnd ⊆ Icc 0 T := Icc_subset_Icc le_rfl hEnd.2
  have hprojection ⦃s t⦄ (hs : s ∈ Icc 0 tEnd) (ht : t ∈ Icc 0 tEnd) (hst : s ≤ t) :
      19 / 20 * (arc t - arc s) ≤ ⟪e, (y t : E) - (y s : E)⟫ := by
    have hsub := Icc_subset_Icc hs.1 (ht.2.trans hEnd.2)
    have hAC := (vcPacket_ac_inner_left hposition e).fun_sub (harc.const_mul (19 / 20))
    have hh := sub_ge_mul_of_ae_deriv_ge hst (vcPacket_ac_restrict hT hst hAC hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hprojDeriv)
    rw [inner_sub_right]
    linarith only [hh]
  obtain ⟨a, b, ha, hb, hab, hlen, hout⟩ := @exists_packet_ray_outside_subarc E _ _
    (Metric.sphere (0 : E) J) ι (packetRoundMetric (E := E) hJ).toPseudoMetricSpace
    (fun x ↦ (x : E)) y arc e tEnd d center
    hd hEnd.1 he (norm_sub_le_packet_round_dist hJ) hcenters (hArcC.mono hEndSub) harc₀ hArcEnd'
    (fun _ _ hs ht hst ↦ packet_round_dist_le_arclength hJ hT y hposition harc hspeed
      (hEndSub hs) (hEndSub ht) hst) hprojection
  have hsub := (Icc_subset_Icc ha.1 hb.2).trans hEndSub
  apply ray_tangency_outside_subarc_false (Cr := fun s ↦ (jet s).Cr)
    (etaNorm := fun s ↦ ‖η s‖) (k := k) (err := err) hab
    (vcPacket_ac_restrict hT hab hτ hsub) (vcPacket_ac_restrict hT hab harc hsub)
    hα hcA hc₁ hkMax hS herrorSmall hseparation
    (hbounds a (hEndSub ha) (hstay a (hEndSub ha))).2.1
    (hbounds b (hEndSub hb) (hstay b (hEndSub hb))).2.1 hlen.ge
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hequations,
      ae_restrict_of_ae_restrict_of_subset hsub hcontrol,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with s heq hv hs
    have hst := hstay s (hsub hs)
    rw [(heq hst).2.1.deriv]
    exact ((hbounds s (hsub hs) hst).2.2 hv).2.1
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hequations,
      ae_restrict_of_ae_restrict_of_subset hsub hcontrol,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with s heq hv hs
    have hst := hstay s (hsub hs)
    have hk := hmagnitude s (hsub hs) hst
    exact ⟨(heq hst).2.2.1, houtside s (hsub hs) hst (hout s hs),
      hetaLower s (hclose s (hsub hs)), hk.1, hk.2,
      ((hbounds s (hsub hs) hst).2.2 hv).2.2.2⟩

end Round

end NLW
