module

public import NLW.Acoustic.VanishCloseSlopeOuterRate
public import NLW.Acoustic.VanishClosePathEstPacket
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer slope from the round Hamilton equations

Step 1 of the proof of Lemma 7.6, the region `2 ≤ κ ≤ K`. The input is the pair of Hamiltonian
pairings on the round sphere, in the form used by `packet_ray_cosine_gt_of_control` for Lemma 7.5,
and the total derivatives of the coefficients along the ray. The coefficient bound `B` may grow like
a power of `1 / ε`. Thus the outer slope and the tangency lemma use the same identification of the
torus rays.

* `round_outer_slope_ge`: the slope `c₀ / (16 α)` for controls bounded by `V`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Numerical comparison of the losses in `packet_ray_pointwise_bounds_of_control`
with one power of the coefficient bound. -/
private theorem round_loss_le {B V : ℝ} (hB : 1 ≤ B) (hV : 0 ≤ V) :
    let Z := 2 * (1 + B ^ 2)
    let P := 14 * (1 + V) * B ^ 4
    B ≤ P ∧ Z ≤ P ∧ (1 + V) * (B * Z + B ^ 2) + V * Z ≤ P ∧
      2 * B * (B ^ 3 / 2 + ((1 + V) * (B * Z + B ^ 2) + V * B)) ≤ P ∧
      B ^ 2 + B * (B ^ 3 / 2 + ((1 + V) * (B * Z + B ^ 2) + V * B)) ≤ P := by
  intro Z P
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have h₁ : B ≤ B ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left hB₀ hB
  have h₀ : 1 ≤ B ^ 2 := hB.trans h₁
  have h₂ : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by norm_num)
  have h₃ : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  have m₀ := mul_le_mul_of_nonneg_left h₀ hV
  have m₁ := mul_le_mul_of_nonneg_left h₁ hV
  have m₂ := mul_le_mul_of_nonneg_left h₂ hV
  have m₃ := mul_le_mul_of_nonneg_left h₃ hV
  have m₄ : 0 ≤ V * B := mul_nonneg hV hB₀
  have hZ : Z = 2 + 2 * B ^ 2 := by change 2 * (1 + B ^ 2) = _; ring
  have hP : P = 14 * B ^ 4 + 14 * (V * B ^ 4) := by
    change 14 * (1 + V) * B ^ 4 = _
    ring
  have hB₄ : 0 ≤ B ^ 4 := by positivity
  rw [hZ, hP]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h₁, h₂, h₃, m₁, m₂, m₃, m₄, hB₄]
  · linarith only [h₀, h₂, h₃, m₁, m₂, m₃, m₄, hB₄]
  · linarith only [h₀, h₁, h₂, h₃, m₀, m₁, m₂, m₃, m₄, hB₄]
  · linarith only [h₀, h₁, h₂, h₃, m₀, m₁, m₂, m₃, m₄, hB₄]
  · linarith only [h₀, h₁, h₂, h₃, m₀, m₁, m₂, m₃, m₄, hB₄]

/-- **The outer slope along a ray in round coordinates** (step 1 of the proof of Lemma 7.6). At time
`t` the coefficients have the spatial jet `j`; `e` is the part of the total derivative of `C` from
the clock and the angle, and `b'`, `U'` are total derivatives. The angular vectors are tangent to
the sphere at `y`. -/
theorem round_outer_slope_ge {α δ B V v c₀ J t : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 1 ≤ B)
    (hc₀ : 0 < c₀) (hδ : |δ| ≤ 1) (hv : |v| ≤ V)
    (hsmall : 6 * (14 * (1 + V) * B ^ 4) ^ 2 * Real.sqrt α ≤ c₀ / 32)
    {b C τ : ℝ → ℝ} {U η : ℝ → E} {j : PacketRayJet E} {y dy dη U' : E} {dτ b' e : ℝ}
    (hjb : j.b = b t) (hjC : j.C = C t) (hjU : j.U = U t)
    (hb₀ : 0 ≤ b t) (hb₁ : b t ≤ 3 / 2) (hb₂ : |b t - 1| ≤ B * α)
    (hC : 1 / B ≤ C t) (hCB : C t ≤ B) (hU : ‖U t‖ ≤ B) (hCy : ‖j.Cy‖ ≤ B)
    (hby : ‖j.byy‖ ≤ B * α) (hUy : ‖j.Uy‖ ≤ B) (hbr : |j.br| ≤ B) (hUr : ‖j.Ur‖ ≤ B / α)
    (hCr : c₀ ≤ -(α * j.Cr) / C t) (hyU : ⟪y, U t⟫ = 0) (hyη : ⟪y, η t⟫ = 0)
    (hk : 0 < j.magnitude α (τ t, η t)) (hn : |j.cosine α (τ t, η t)| ≤ 1 / 4)
    (hnV : 6 * V * |j.cosine α (τ t, η t)| ≤ 1)
    (db : HasDerivAt b b' t) (hb' : |b'| ≤ B) (dU : HasDerivAt U U' t) (hU' : ‖U'‖ ≤ B / α)
    (dC : HasDerivAt C (j.Cr * ((2 - b t) * j.cosine α (τ t, η t) - v * b t) + e) t)
    (he : |e| ≤ B / Real.sqrt α) (hτ : HasDerivAt τ dτ t) (hη : HasDerivAt η dη t)
    (hmotion : ∀ w : E, ⟪dy, w⟫ =
      fderiv ℝ (rayFiberHamiltonian α j.b j.C v j.U) (τ t, η t) (0, (Real.sqrt α)⁻¹ • w))
    (hforce : ∀ (r : ℝ) (w : E),
      dτ * r + Real.sqrt α * ⟪dη + (⟪dy, η t⟫ / J ^ 2) • y, w⟫ =
        -deriv (j.baseHamiltonian α v (τ t, η t) r w) 0 +
          δ * v * (τ t * r + Real.sqrt α * ⟪η t, w⟫)) :
    ∃ D, HasDerivAt (fun s ↦ rayFiberRho α (b s) (U s) (τ s, η s) /
        rayFiberK α (b s) (C s) (U s) (τ s, η s)) D t ∧ c₀ / (16 * α) ≤ D := by
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have hB₀ : 0 < B := one_pos.trans_le hB
  let a := Real.sqrt α
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have ha₂ : a ^ 2 = α := Real.sq_sqrt hα.le
  have ha₁ : a ≤ 1 := Real.sqrt_le_one.mpr hα₁
  let Z := 2 * (1 + B ^ 2)
  let P := 14 * (1 + V) * B ^ 4
  let G := B ^ 3 / 2 + ((1 + V) * (B * Z + B ^ 2) + V * B)
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := round_loss_le hB hV
  change B ≤ P at p₁
  change Z ≤ P at p₂
  change (1 + V) * (B * Z + B ^ 2) + V * Z ≤ P at p₃
  change 2 * B * G ≤ P at p₄
  change B ^ 2 + B * G ≤ P at p₅
  have hP : 1 ≤ P := hB.trans p₁
  have hG : 0 ≤ G := by positivity
  let k := j.magnitude α (τ t, η t)
  change 0 < k at hk
  -- the equations in components
  obtain ⟨-, hF, hdτ⟩ := PacketRayJet.eq_of_hamiltonian_pairings hα hk hmotion hforce
  have hAdj : ‖j.Uy.adjoint‖ ≤ B := by rwa [ContinuousLinearMap.adjoint.norm_map]
  obtain ⟨q₁, q₂, -, -, q₅, q₆⟩ := packet_ray_pointwise_bounds_of_control (Λ := 1) (br := j.br)
    (Cy := j.Cy) (byy := j.byy) (Ur := j.Ur) (b := j.b) (C := j.C) (U := j.U)
    j.Uy.adjoint (τ t, η t) hα hα₁ one_pos hB hV hδ hv (by rwa [hjb]) (by rwa [hjb])
    (by rwa [hjC]) (by rwa [hjC]) (by rwa [hjU]) (by rwa [div_one]) hby hAdj hbr hUr hk
  change ‖η t‖ ≤ B * k at q₁
  change |τ t| ≤ Z * k at q₂
  change ‖j.angularForce α δ v (τ t, η t)‖ ≤
    (B ^ 3 / (2 * 1) + ((1 + V) * (B * Z + B ^ 2) + V * B) * a) * k / a at q₅
  change |j.radialError α δ v (τ t, η t)| ≤ ((1 + V) * (B * Z + B ^ 2) + V * Z) * k / a at q₆
  have hFG : ‖j.angularForce α δ v (τ t, η t)‖ ≤ G * k / a := by
    refine q₅.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hk.le) ha.le)
    have h : 0 ≤ (1 + V) * (B * Z + B ^ 2) + V * B := by positivity
    have h' := mul_le_of_le_one_right h ha₁
    change _ ≤ B ^ 3 / 2 + ((1 + V) * (B * Z + B ^ 2) + V * B)
    rw [mul_one]
    linarith only [h']
  -- a tangent vector does not see the normal part of the derivative of `η`
  have htan {w : E} (hw : ⟪y, w⟫ = 0) : ⟪w, dη⟫ = ⟪w, j.angularForce α δ v (τ t, η t)⟫ := by
    rw [← hF, inner_add_right, real_inner_smul_right, real_inner_comm y w, hw, mul_zero, add_zero]
  have dS : HasDerivAt (fun s ↦ ⟪U s, η s⟫) (⟪U t, dη⟫ + ⟪U', η t⟫) t := dU.inner ℝ hη
  have dN : HasDerivAt (fun s ↦ ‖η s‖ ^ 2) (2 * ⟪η t, dη⟫) t := hη.norm_sq
  have hS' : |⟪U t, dη⟫ + ⟪U', η t⟫| ≤ P * k / α := by
    have h₁ : |⟪U t, dη⟫| ≤ B * G * k / α := by
      rw [htan hyU]
      refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hU hFG (norm_nonneg _) hB₀.le).trans ?_)
      have e₁ : B * (G * k / a) = B * G * k / a := by ring
      rw [e₁]
      refine div_le_div_of_nonneg_left (by positivity) hα ?_
      rw [← ha₂, pow_two]
      exact mul_le_of_le_one_left ha.le ha₁
    have h₂ : |⟪U', η t⟫| ≤ B ^ 2 * k / α := by
      refine (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hU' q₁ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_div, ← add_mul, add_comm (B * G)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right p₅ hk.le) hα.le
  have hN' : |2 * ⟪η t, dη⟫| ≤ P * k ^ 2 / a := by
    rw [htan hyη, abs_mul, abs_of_nonneg zero_le_two]
    have h₁ := (abs_real_inner_le_norm (η t) (j.angularForce α δ v (τ t, η t))).trans
      (mul_le_mul q₁ hFG (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left h₁ zero_le_two).trans ?_
    have e₁ : 2 * (B * k * (G * k / a)) = 2 * B * G * k ^ 2 / a := by ring
    rw [e₁]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right p₄ (sq_nonneg k)) ha.le
  have hx : |j.radialError α δ v (τ t, η t)| ≤ P * k / a :=
    q₆.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right p₃ hk.le) ha.le)
  -- the symbols
  have hρ (s : ℝ) : rayFiberRho α (b s) (U s) (τ s, η s) =
      (2 - b s) * τ s - Real.sqrt α * ⟪U s, η s⟫ := rayFiberRho_apply _ _ _ _
  have hkt : k = Real.sqrt (((2 - b t) * τ t - Real.sqrt α * ⟪U t, η t⟫) ^ 2 +
      C t * ‖η t‖ ^ 2) := by
    change rayFiberK α j.b j.C j.U (τ t, η t) = _
    rw [hjb, hjC, hjU, rayFiberK, hρ]
  have hnt : j.cosine α (τ t, η t) = ((2 - b t) * τ t - Real.sqrt α * ⟪U t, η t⟫) / k := by
    change rayFiberRho α j.b j.U (τ t, η t) / k = _
    rw [hjb, hjU, hρ]
  have hk' : 0 < ((2 - b t) * τ t - Real.sqrt α * ⟪U t, η t⟫) ^ 2 + C t * ‖η t‖ ^ 2 := by
    rw [hkt] at hk
    exact Real.sqrt_pos.mp hk
  rw [hnt] at hn hnV dC
  rw [hkt] at hn hnV dC hS' hN' hx q₂ hk
  have hτ' : HasDerivAt τ (-(j.Cr * ‖η t‖ ^ 2) / (2 * Real.sqrt
      (((2 - b t) * τ t - Real.sqrt α * ⟪U t, η t⟫) ^ 2 + C t * ‖η t‖ ^ 2)) +
        j.radialError α δ v (τ t, η t)) t := by
    refine hτ.congr_deriv (hdτ.trans ?_)
    change -j.Cr * ‖η t‖ ^ 2 / (2 * k) + _ = _
    rw [hkt, neg_mul]
  obtain ⟨D, hD, hle⟩ := outer_cosine_slope_ge (b := b) (C := C) (τ := τ)
    (S := fun s ↦ ⟪U s, η s⟫) (N := fun s ↦ ‖η s‖ ^ 2) hα hα₁ hP hc₀ hv hsmall hb₀ hb₁
    ((one_div_le_one_div_of_le hB₀ p₁).trans hC) (hCB.trans p₁) hCr hk' hn hnV db dC hτ' dS dN
    (hb'.trans p₁) (he.trans (div_le_div_of_nonneg_right p₁ ha.le)) hx
    (q₂.trans (mul_le_mul_of_nonneg_right p₂ hk.le)) hS' hN'
  refine ⟨D, ?_, hle⟩
  have hfun : (fun s ↦ rayFiberRho α (b s) (U s) (τ s, η s) /
      rayFiberK α (b s) (C s) (U s) (τ s, η s)) =
        fun s ↦ ((2 - b s) * τ s - Real.sqrt α * ⟪U s, η s⟫) / Real.sqrt
          (((2 - b s) * τ s - Real.sqrt α * ⟪U s, η s⟫) ^ 2 + C s * ‖η s‖ ^ 2) := by
    funext s
    rw [rayFiberK, hρ]
  rw [hfun]
  exact hD

end NLW
