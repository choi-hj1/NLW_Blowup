module

public import NLW.Radial.JoinedBasePairing
public import NLW.Radial.Interface
public import NLW.Radial.JoinedShellAverages
public import NLW.Radial.PhysicalComparison

import all NLW.Radial.JoinedBasePairing
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedFullDomainForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assembly of the joined base estimate

The strong local multiplier has two endpoint contributions. The right one
is evaluated with the *actual* ball and shell normal derivatives; the weak
value-matching domain on its own does not cancel it.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace NLW

/-- Section 5.4, (5.40): the residual of the strong local pairing before imposing normal matching.
`Z` is the ball normal read in shell coordinates. The defect is the normal jump times the mean of
the two multiplier traces. -/
theorem radial_interface_boundary_sub_eq_normal_defect
    {ε P C Q Rstar bJ q B s ρ lam η a₁ t γ tᵣ U Z Fᵣ gradStar grad₀ D₀ Dₐ F : ℝ}
    (hε : ε ≠ 0) (hP : P ≠ 0)
    (hbJ : C * Rstar ^ 2 * ε ^ 2 / P = bJ) (hq : q = ε ^ 2 * Q / (4 * P))
    (ha₁ : a₁ = ε ^ 2 / (4 * P) * ρ) (hη : η = -lam)
    (ht : t = lam * ε ^ 2 / 2 * ρ) (htᵣ : tᵣ = t * γ)
    (hFᵣ : Fᵣ = -(2 * P / ε) * Z) (hDₐ : Dₐ = D₀ / ε)
    (hgrad : grad₀ = Rstar * gradStar) :
    outerInterfacePrincipal ρ P bJ q U gradStar F +
        outerInterfaceMultiplier ρ ε lam η s P B U D₀ F -
        (ballInterfacePrincipal a₁ C Q Fᵣ grad₀ F +
          ballInterfaceMultiplier t γ s B Fᵣ Dₐ F) =
      -tᵣ / 2 * F ^ 2 + ρ * P * (U - Z) * ((U + Z) / 2 + η * D₀ + ε * lam * F) := by
  have h := radial_interface_boundary_cancel hε hP hbJ hq ha₁ hη ht htᵣ hFᵣ hDₐ hgrad
    (B := B) (s := s) (F := F)
  calc
    _ = (outerInterfacePrincipal ρ P bJ q Z gradStar F +
        outerInterfaceMultiplier ρ ε lam η s P B Z D₀ F -
        (ballInterfacePrincipal a₁ C Q Fᵣ grad₀ F + ballInterfaceMultiplier t γ s B Fᵣ Dₐ F)) +
        ρ * P * (U - Z) * ((U + Z) / 2 + η * D₀ + ε * lam * F) := by
      unfold outerInterfacePrincipal outerInterfaceMultiplier
      ring
    _ = _ := by rw [h]

/-- Even with vanishing common value and a zero ball jet, the right flux
can be strictly positive. Thus value matching cannot replace normal
matching in the strong local estimate. -/
theorem radial_interface_boundary_pos_of_zero_ball
    {ρ P U ε lam η s B bJ q a₁ C Q t γ : ℝ}
    (hρ : 0 < ρ) (hP : 0 < P) (hU : U ≠ 0) :
    0 < outerInterfacePrincipal ρ P bJ q U 0 0 +
      outerInterfaceMultiplier ρ ε lam η s P B U 0 0 -
      (ballInterfacePrincipal a₁ C Q 0 0 0 + ballInterfaceMultiplier t γ s B 0 0 0) := by
  have h : 0 < ρ * (P / 2 * U ^ 2) := by positivity
  simpa only [outerInterfacePrincipal, outerInterfaceMultiplier, ballInterfacePrincipal,
    ballInterfaceMultiplier, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
    add_zero, zero_add] using h

section Norms

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
local notation "τ" => shellIntervalMeasure a b

private theorem norm_sq_shell_slot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hab : a ≤ b) {f : Lp H 2 τ} {F : ℝ → H}
    (he : f =ᵐ[τ] F) : ‖f‖ ^ 2 = ∫ x in a..b, ‖F x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Exact native norm readback: each shell profile is integrated in native
abscissa, in the physical-area slice space. No normal matching is needed. -/
theorem JoinedSmoothJetMode.norm_jet_sq_eq_ball_add_shell
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) :
    let u := p.jet ε Ω S hR hab
    ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 +
      ((∫ x in a..b, ‖p.shellSlice S (p.shellValue x)‖ ^ 2) +
        (∫ x in a..b, ‖p.shellSlice S (p.shellRadial x)‖ ^ 2) +
        (∫ x in a..b, ‖p.shellSlice S
          (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * p.shellValue x)‖ ^ 2) +
        (∫ x in a..b, ‖joinedShellModalGradient S p.frequency p.solid.contDiff
          (p.shellValue x)‖ ^ 2)) := by
  intro u
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 u.snd,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  change _ + (‖fullShellScalarSlot 0 u‖ ^ 2 + ‖fullShellScalarSlot 1 u‖ ^ 2 +
    ‖fullShellScalarSlot 2 u‖ ^ 2 + ‖fullShellAngularSlot u‖ ^ 2) = _
  rw [norm_sq_shell_slot hab.le (p.shellScalar_ae hR hab 0),
    norm_sq_shell_slot hab.le (p.shellScalar_ae hR hab 1),
    norm_sq_shell_slot hab.le (p.shellScalar_ae hR hab 2),
    norm_sq_shell_slot hab.le (p.shellGradient_ae hR hab)]
  rfl

private theorem sq_norm_le_sub_mul_intervalIntegral_norm_sq
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {F U : ℝ → H} {x : ℝ} (hx : x ∈ Icc a b) (hFa : F a = 0)
    (hF : ContinuousOn F (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt F (U t) t) :
    ‖F x‖ ^ 2 ≤ (x - a) * (∫ t in a..b, ‖U t‖ ^ 2) := by
  have hi : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hux := hU.mono hi
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hF.mono hi)
    (fun t ht => hD t ⟨ht.1, ht.2.trans_le hx.2⟩) (hux.intervalIntegrable_of_Icc hx.1)
  rw [hFa, sub_zero] at he
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := U) hx.1
  rw [he] at hn
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  refine (sq_intervalIntegral_le_length_mul_intervalIntegral_sq hx.1
    (hux.norm.intervalIntegrable_of_Icc hx.1) ((hux.norm.pow 2).intervalIntegrable_of_Icc hx.1)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (ae_of_all _ (fun t => sq_nonneg ‖U t‖))
      ((hU.norm.pow 2).intervalIntegrable_of_Icc (hx.1.trans hx.2))) (sub_nonneg.mpr hx.1)

/-- The Dirichlet primitive estimate for the actual native shell value slot. In particular `b - a ≤
4 * K / ε` supplies the constant in (5.28). -/
theorem JoinedSmoothJetMode.norm_shell_value_le_length_mul_norm_radial
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) :
    let u := p.jet ε Ω S hR hab
    ‖u.snd.fst 0‖ ≤ (b - a) * ‖u.snd.fst 1‖ := by
  intro u
  let F := p.shellSlice S ∘ p.shellValue
  let U := p.shellSlice S ∘ p.shellRadial
  have hF : ContinuousOn F (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn p.shell_smooth.continuousOn
  have hU : ContinuousOn U (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn (p.shellRadial_continuousOn hab)
  have hFa : F a = 0 := by simp only [F, Function.comp_apply, p.outer, map_zero]
  have hD (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (U x) x :=
    ((p.shellSlice S).hasFDerivAt.comp_hasDerivWithinAt x
      (p.shellValue_hasDerivWithinAt x (Ioo_subset_Icc_self hx))).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)
  have hu : (0 : ℝ) ≤ ∫ x in a..b, ‖U x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)
  have hs : ‖u.snd.fst 0‖ ^ 2 ≤ ((b - a) * ‖u.snd.fst 1‖) ^ 2 := by
    rw [mul_pow]
    change ‖fullShellScalarSlot 0 u‖ ^ 2 ≤ (b - a) ^ 2 * ‖fullShellScalarSlot 1 u‖ ^ 2
    rw [norm_sq_shell_slot hab.le (p.shellScalar_ae hR hab 0),
      norm_sq_shell_slot hab.le (p.shellScalar_ae hR hab 1)]
    change (∫ x in a..b, ‖F x‖ ^ 2) ≤ (b - a) ^ 2 * (∫ x in a..b, ‖U x‖ ^ 2)
    calc
      _ ≤ ∫ _ in a..b, (b - a) * (∫ x in a..b, ‖U x‖ ^ 2) :=
        intervalIntegral.integral_mono_on hab.le ((hF.norm.pow 2).intervalIntegrable_of_Icc hab.le)
          intervalIntegrable_const (fun x hx =>
            (sq_norm_le_sub_mul_intervalIntegral_norm_sq hx hFa hF hU hD).trans
              (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) hu))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, ← pow_two]
  exact le_of_pow_le_pow_left₀ (by decide) (mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg _)) hs

/-- The three derivative slots control the unweighted native shell energy,
including its value slot. The ball norm is kept separate. -/
theorem JoinedSmoothJetMode.norm_jet_sq_le_ball_add_derivatives
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) :
    let u := p.jet ε Ω S hR hab
    ‖u‖ ^ 2 ≤ ‖u.fst‖ ^ 2 + ((1 + (b - a) ^ 2) * ‖u.snd.fst 1‖ ^ 2 +
      ‖u.snd.fst 2‖ ^ 2 + ‖u.snd.snd‖ ^ 2) := by
  intro u
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 u.snd,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  have hp := pow_le_pow_left₀ (norm_nonneg (u.snd.fst 0))
    (p.norm_shell_value_le_length_mul_norm_radial (ε := ε) (Ω := Ω) (S := S) hR hab) 2
  change ‖u.snd.fst 0‖ ^ 2 ≤ ((b - a) * ‖u.snd.fst 1‖) ^ 2 at hp
  rw [mul_pow] at hp
  linarith only [hp]

/-- Convert a physical ball norm estimate and three native shell derivative
weights into a single squared norm estimate on the compatible jet. The
constant is explicit, including the value-slot loss from the primitive. -/
theorem JoinedSmoothJetMode.norm_jet_sq_le_weighted_energy
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    {Ib Cb αU αV αG : ℝ} (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb)
    (hαU : 0 < αU) (hαV : 0 < αV) (hαG : 0 < αG)
    (hBall : ‖(p.jet ε Ω S hR hab).fst‖ ^ 2 ≤ Cb * Ib) :
    let u := p.jet ε Ω S hR hab
    let C := Cb + (1 + (b - a) ^ 2) / αU + αV⁻¹ + αG⁻¹
    let E := Ib + (αU * ‖u.snd.fst 1‖ ^ 2 + αV * ‖u.snd.fst 2‖ ^ 2 + αG * ‖u.snd.snd‖ ^ 2)
    ‖u‖ ^ 2 ≤ C * E := by
  intro u C E
  have h₁ : 0 ≤ αU * ‖u.snd.fst 1‖ ^ 2 := by positivity
  have h₂ : 0 ≤ αV * ‖u.snd.fst 2‖ ^ 2 := by positivity
  have h₃ : 0 ≤ αG * ‖u.snd.snd‖ ^ 2 := by positivity
  have hB : Ib ≤ E := le_add_of_nonneg_right (add_nonneg (add_nonneg h₁ h₂) h₃)
  have hU : αU * ‖u.snd.fst 1‖ ^ 2 ≤ E := by dsimp only [E]; linarith only [hIb, h₂, h₃]
  have hV : αV * ‖u.snd.fst 2‖ ^ 2 ≤ E := by dsimp only [E]; linarith only [hIb, h₁, h₃]
  have hG : αG * ‖u.snd.snd‖ ^ 2 ≤ E := by dsimp only [E]; linarith only [hIb, h₁, h₂]
  have hU' := mul_le_mul_of_nonneg_left hU
    (div_nonneg (by positivity : 0 ≤ 1 + (b - a) ^ 2) hαU.le)
  have hV' := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr hαV.le)
  have hG' := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hαG.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hαU.ne'] at hU'
  rw [← mul_assoc, inv_mul_cancel₀ hαV.ne', one_mul] at hV'
  rw [← mul_assoc, inv_mul_cancel₀ hαG.ne', one_mul] at hG'
  exact (p.norm_jet_sq_le_ball_add_derivatives hR hab).trans
    ((add_le_add (hBall.trans (mul_le_mul_of_nonneg_left hB hCb))
      (add_le_add (add_le_add hU' hV') hG')).trans_eq (by dsimp only [C]; ring))

end Norms

section ShellGreen

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
local notation "Slice" => (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
local notation "GradSlice" => (Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2
  (joinedAngularArea S • outerTransverseMeasure))
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Assemble the four slots of a shell test in the ambient product. The ball
slot is zero. In particular this lift does not require a zero exterior trace. -/
noncomputable def joinedShellAmbientTest
    {T Td Vt : ℝ → Slice} {Gt : ℝ → GradSlice}
    (hT : ContinuousOn T (Icc a b)) (hTd : ContinuousOn Td (Icc a b))
    (hVt : ContinuousOn Vt (Icc a b)) (hGt : ContinuousOn Gt (Icc a b)) :
    JoinedPhysicalModalL2 R a b S :=
  WithLp.toLp 2 (0, WithLp.toLp 2 (!₂[(joined_shell_memLp_of_continuousOn hT).toLp T,
    (joined_shell_memLp_of_continuousOn hTd).toLp Td,
    (joined_shell_memLp_of_continuousOn hVt).toLp Vt], (joined_shell_memLp_of_continuousOn hGt).toLp Gt))

/-- Section 5.4, (5.40): native shell readback against a general smooth ambient shell test. Both
radial boundary terms are kept. The transverse Green identities are in the round-area slice inner
products. -/
theorem integral_joined_shell_strong_add_ambient_form_eq_flux
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (c : OuterCoefficients) (hP : ContinuousOn c.P (Icc a b))
    (hb : ContinuousOn c.b (Icc a b)) (hq : ContinuousOn c.q (Icc a b))
    {Jd DtU L T Td Vt : ℝ → Slice} {Gt : ℝ → GradSlice}
    (hJd : ContinuousOn Jd (Icc a b)) (hDtU : ContinuousOn DtU (Icc a b))
    (hL : ContinuousOn L (Icc a b))
    (hT : ContinuousOn T (Icc a b)) (hTd : ContinuousOn Td (Icc a b))
    (hVt : ContinuousOn Vt (Icc a b)) (hGt : ContinuousOn Gt (Icc a b)) :
    let F := p.shellSlice S ∘ p.shellValue
    let U := p.shellSlice S ∘ p.shellRadial
    let G := joinedShellModalGradient S p.frequency p.solid.contDiff ∘ p.shellValue
    (∀ x ∈ Ioo a b, HasDerivAt (fun y => c.P y • U y) (Jd x) x) →
    (∀ x ∈ Ioo a b, HasDerivAt T (Td x) x) →
    (∀ x ∈ Ioo a b, ⟪DtU x, T x⟫ = -⟪U x, Vt x⟫) →
    (∀ x ∈ Ioo a b, ⟪L x, T x⟫ = -⟪G x, Gt x⟫) →
    (∫ x in a..b, ⟪Jd x + c.k • DtU x + (c.b x / 4) • L x -
        (c.eps * c.B) • U x - c.q x • F x, T x⟫) +
      joinedFullDomainShellEnergyForm c hP hb hq (p.jet ε Ω S hR hab)
        (joinedShellAmbientTest hT hTd hVt hGt) = c.P b * ⟪U b, T b⟫ - c.P a * ⟪U a, T a⟫ := by
  intro F U G hdJ hdT hTime hAng
  let u := p.jet ε Ω S hR hab
  let v := joinedShellAmbientTest (R := R) hT hTd hVt hGt
  have hv₀ : fullShellScalarSlot 0 v =ᵐ[shellIntervalMeasure a b] T :=
    MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn hT)
  have hv₁ : fullShellScalarSlot 1 v =ᵐ[shellIntervalMeasure a b] Td :=
    MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn hTd)
  have hv₂ : fullShellScalarSlot 2 v =ᵐ[shellIntervalMeasure a b] Vt :=
    MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn hVt)
  have hvG : fullShellAngularSlot v =ᵐ[shellIntervalMeasure a b] Gt :=
    MemLp.coeFn_toLp (joined_shell_memLp_of_continuousOn hGt)
  have form : joinedFullDomainShellEnergyForm c hP hb hq u v =
      (∫ x in a..b, c.P x * ⟪U x, Td x⟫) + c.k * (∫ x in a..b, ⟪U x, Vt x⟫) +
      (c.eps * c.B) * (∫ x in a..b, ⟪U x, T x⟫) +
      (1 / 4 : ℝ) * (∫ x in a..b, c.b x * ⟪G x, Gt x⟫) + (∫ x in a..b, c.q x * ⟪F x, T x⟫) := by
    change ⟪mulShellCoeff hP (fullShellScalarSlot 1 u), fullShellScalarSlot 1 v⟫ +
      c.k * ⟪fullShellScalarSlot 1 u, fullShellScalarSlot 2 v⟫ +
      (c.eps * c.B) * ⟪fullShellScalarSlot 1 u, fullShellScalarSlot 0 v⟫ +
      (1 / 4 : ℝ) * ⟪mulShellCoeff hb (fullShellAngularSlot u), fullShellAngularSlot v⟫ +
      ⟪mulShellCoeff hq (fullShellScalarSlot 0 u), fullShellScalarSlot 0 v⟫ = _
    rw [integral_inner_weighted_shell_slots hab.le (p.shellScalar_ae hR hab 1) hv₁ hP,
      integral_inner_shell_slots hab.le (p.shellScalar_ae hR hab 1) hv₂,
      integral_inner_shell_slots hab.le (p.shellScalar_ae hR hab 1) hv₀,
      integral_inner_weighted_shell_slots hab.le (p.shellGradient_ae hR hab) hvG hb,
      integral_inner_weighted_shell_slots hab.le (p.shellScalar_ae hR hab 0) hv₀ hq]
    rfl
  have hF : ContinuousOn F (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn p.shell_smooth.continuousOn
  have hU : ContinuousOn U (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn (p.shellRadial_continuousOn hab)
  have hG : ContinuousOn G (Icc a b) :=
    (joinedShellModalGradient S p.frequency p.solid.contDiff).continuous.comp_continuousOn
      p.shell_smooth.continuousOn
  change _ + joinedFullDomainShellEnergyForm c hP hb hq u v = _
  rw [form]
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) := hf.intervalIntegrable_of_Icc (μ := volume) hab.le
  have h₁ := hi (fun x => c.P x * ⟪U x, Td x⟫) (hP.mul (hU.inner hTd))
  have h₂ := hi (fun x => c.k * ⟪U x, Vt x⟫) ((hU.inner hVt).const_mul c.k)
  have h₃ := hi (fun x => c.eps * c.B * ⟪U x, T x⟫) ((hU.inner hT).const_mul (c.eps * c.B))
  have h₄ := hi (fun x => 1 / 4 * (c.b x * ⟪G x, Gt x⟫))
    ((hb.mul (hG.inner hGt)).const_mul (1 / 4 : ℝ))
  have h₅ := hi (fun x => c.q x * ⟪F x, T x⟫) (hq.mul (hF.inner hT))
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add h₁ h₂,
    ← intervalIntegral.integral_add (h₁.add h₂) h₃,
    ← intervalIntegral.integral_add ((h₁.add h₂).add h₃) h₄,
    ← intervalIntegral.integral_add (((h₁.add h₂).add h₃).add h₄) h₅]
  convert integral_joined_shell_strong_eq_green c hab.le hP hb hq hF hU hJd hDtU hL
    hT hTd hVt hG hGt hdJ hdT hTime hAng using 2
  apply intervalIntegral.integral_congr
  intro x _
  ring

end ShellGreen

/-- The value-matching smooth domain contains jets with zero ball field,
zero exterior normal, and nonzero right normal amplitude. Consequently the
exterior flux need not compensate for a mismatched right flux. -/
theorem JoinedSmoothJetMode.exists_zero_ball_zero_left_normal
    {R a b : ℝ} (p : JoinedSmoothJetMode R a b) (hab : a < b) (d : ℂ) :
    ∃ q : JoinedSmoothJetMode R a b, q.frequency = p.frequency ∧ q.harmonic = p.harmonic ∧
      q.ballQuotient = 0 ∧ q.shellValue b = 0 ∧ q.shellRadial a = 0 ∧ q.shellRadial b = d := by
  let k : ℂ := d / ((b - a : ℝ) : ℂ) ^ 2
  let f : ℝ → ℂ := fun x => ((x : ℂ) - a) ^ 2 * ((x : ℂ) - b) * k
  have hf : ContDiff ℝ ∞ f :=
    (((Complex.ofRealCLM.contDiff.sub contDiff_const).pow 2).mul
      (Complex.ofRealCLM.contDiff.sub contDiff_const)).mul contDiff_const
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 0 := by simp [f]
  let q : JoinedSmoothJetMode R a b := {p with
    ballQuotient := 0
    shellValue := f
    ball_smooth := contDiffOn_const
    ball_even := fun _ _ => rfl
    shell_smooth := hf.contDiffOn
    seam := by rw [hfb]; exact mul_zero _
    outer := hfa }
  have hd (x : ℝ) : HasDerivAt f
      ((2 * ((x : ℂ) - a) * ((x : ℂ) - b) + ((x : ℂ) - a) ^ 2) * k) x := by
    have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)
    apply ((((hc.sub_const (a : ℂ)).pow 2).fun_mul (hc.sub_const (b : ℂ))).mul_const k).congr_deriv
    simp only [Pi.pow_apply]
    ring
  have hq (x : ℝ) (hx : x ∈ Icc a b) : q.shellRadial x = _ :=
    (hd x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
  refine ⟨q, rfl, rfl, rfl, hfb, ?_, ?_⟩
  · rw [hq a ⟨le_rfl, hab.le⟩]
    simp
  · rw [hq b ⟨hab.le, le_rfl⟩, sub_self, mul_zero, zero_add, ← Complex.ofReal_sub]
    have hba : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
    dsimp only [k]
    field_simp

section BallReadback

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
local notation "Tr" => OuterTorus × UnitSphere
local notation "μb" => (Measure.prod (volume.restrict (Ioc 0 R))
    (joinedAngularArea S • outerTransverseMeasure))

/-- A physical scalar ball profile with the square root of the radial volume
factor. The index order is radial derivative, time derivative, value. -/
noncomputable def JoinedSmoothJetMode.ballScalarProfile
    (p : JoinedSmoothJetMode R a b) (ε : ℝ) (Ω : ℝ × ℝ) (S : ℝ) (i : Fin 3)
    (z : ℝ × Tr) : ℝ :=
  S⁻¹ * Real.sinh z.1 * matchedTorusPair p.frequency z.2.1 (p.harmonic z.2.2)
    (![(p.ballRadial z.1), Complex.I * (matchedBallFrequency p.frequency Ω ε : ℂ) * p.ballValue z.1,
      p.ballValue z.1] i)

/-- The physical rotation-gradient profile of a smooth ball mode. -/
noncomputable def JoinedSmoothJetMode.ballAngularProfile
    (p : JoinedSmoothJetMode R a b) (S : ℝ) (z : ℝ × Tr) :
    EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  S⁻¹ • outerRotationGradient 1
    (fun y => matchedTorusPair p.frequency z.2.1 (p.harmonic y) (p.ballValue z.1)) z.2.2

private theorem weightedBallPair_jet_eq_integral
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (i j : Fin 3) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 R)) :
    weightedBallPair (S := S) i j hw (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) =
      ∫ z, w z.1 * p.ballScalarProfile ε Ω S i z * q.ballScalarProfile ε Ω S j z ∂μb := by
  let f := fullBallScalarSlot i (p.jet ε Ω S hR hab)
  let g := fullBallScalarSlot j (q.jet ε Ω S hR hab)
  let M : Lp ℝ 2 μb →L[ℝ] Lp ℝ 2 μb := mulEnergyCoeff (ball_radial_memLp_top (S := S) hw)
  change inner ℝ (M f) g = _
  have hi : f =ᵐ[μb] p.ballScalarProfile ε Ω S i := by
    fin_cases i <;> exact p.ballScalar_ae hR hab _
  have hj : g =ᵐ[μb] q.ballScalarProfile ε Ω S j := by
    fin_cases j <;> exact q.ballScalar_ae hR hab _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulEnergyCoeff_ae (ball_radial_memLp_top (S := S) hw) f, hi, hj]
    with z hm hfp hg
  change M f z = w z.1 • f z at hm
  rw [hm, hfp, hg, smul_eq_mul, Real.inner_apply]

/-- Read the native ball Green form in physical scalar and rotation jets.
All four coefficient multipliers act before integration in the physical
radial coordinate; the result uses no conormal trace assumption. -/
theorem joinedFullDomainBallEnergyForm_jet_eq_integrals
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (α : ℝ) (v : ℝ → ℝ) (hv : ContDiff ℝ 1 v)
    (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0) :
    let X := p.ballScalarProfile ε Ω S
    let Y := q.ballScalarProfile ε Ω S
    joinedFullDomainBallEnergyForm α v hv hden (p.jet ε Ω S hR hab) (q.jet ε Ω S hR hab) =
      (∫ z, radialA α (v z.1) * X 0 z * Y 0 z ∂μb) +
      (∫ z, (-2 * (1 + 2 * α) * v z.1) * X 0 z * Y 1 z ∂μb) +
      (∫ z, (-(1 + 2 * α) * (1 - v z.1 ^ 2)) * X 1 z * Y 1 z ∂μb) +
      (∫ z, joinedBallGreenDrift α v z.1 * X 0 z * Y 2 z ∂μb) +
      (∫ z, inner ℝ (p.ballAngularProfile S z) (q.ballAngularProfile S z) ∂μb) := by
  intro X Y
  let hv₀ := hv.continuous.continuousOn (s := Icc 0 R)
  let hA := continuousOn_radialA_comp (α := α) hv₀ hden
  let hM := hv₀.const_mul (-2 * (1 + 2 * α))
  let hN : ContinuousOn (fun x => -(1 + 2 * α) * (1 - v x ^ 2)) (Icc 0 R) :=
    (continuousOn_const.sub (hv₀.pow 2)).const_mul _
  let hD := joinedBallGreenDrift_continuousOn α hv hden
  let u := p.jet ε Ω S hR hab
  let t := q.jet ε Ω S hR hab
  change weightedBallPair 0 0 hA u t + weightedBallPair 0 1 hM u t + weightedBallPair 1 1 hN u t +
    weightedBallPair 0 2 hD u t + inner ℝ (fullBallAngularSlot u) (fullBallAngularSlot t) = _
  rw [weightedBallPair_jet_eq_integral p q hR hab 0 0 hA,
    weightedBallPair_jet_eq_integral p q hR hab 0 1 hM,
    weightedBallPair_jet_eq_integral p q hR hab 1 1 hN,
    weightedBallPair_jet_eq_integral p q hR hab 0 2 hD]
  have hg : inner ℝ (fullBallAngularSlot u) (fullBallAngularSlot t) =
      ∫ z, inner ℝ (p.ballAngularProfile S z) (q.ballAngularProfile S z) ∂μb := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [p.ballGradient_ae (ε := ε) (Ω := Ω) (S := S) hR hab,
      q.ballGradient_ae (ε := ε) (Ω := Ω) (S := S) hR hab] with z hz hz'
    change inner ℝ (fullBallAngularSlot u z) (fullBallAngularSlot t z) = _
    rw [hz, hz']
    rfl
  rw [hg]

end BallReadback

section Ball

variable {Y E : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ball positivity follows from the pointwise coefficient budget, including
both of its angular errors and the radial cutoff cost. -/
theorem intervalIntegral_joined_ball_bulk_nonneg (c : BallCoefficients)
    (f : Y → BallFields E) (p : Y → BallWeights E) (μ : Measure Y)
    {rc : ℝ} (hrc : 0 ≤ rc) (hB : c.B ≤ 11 / 10) (hs : 9 / 10 ≤ c.s)
    (hbudget : ∀ r ∈ Ioc 0 rc, ∀ y,
      let t := (p y).w
      let a := (p y).a
      let γ := deriv t r / t r
      let pot := c.ballPotential (p y) r
      let W := (Real.sqrt (c.C r) / t r) • (p y).Gw r
      let Z := (Real.sqrt (c.C r) / t r) • (p y).Ga r
      0 < t r ∧ 0 ≤ c.C r ∧ 0 < γ ∧ γ ≤ 2 * c.B ∧ (c.B - c.s) ^ 2 ≤ γ / 1000 ∧
      40 * ‖W‖ ^ 2 ≤ γ ∧ 4 * ‖W‖ ^ 2 ≤ pot ∧ ‖Z‖ ^ 2 ≤ 1 / 20 ∧
      -(t r / 20) ≤ 2 * c.B * a r - deriv a r / 2 ∧
      0 ≤ deriv (fun x => a x * c.C x) r ∧ 0 ≤ deriv (fun x => a x * c.Q x) r) :
    0 ≤ ∫ r in 0..rc, ∫ y, c.multiplierBulk (f y) (p y) r 0 ∂μ := by
  rw [intervalIntegral.integral_of_le hrc]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  apply integral_nonneg
  intro y
  obtain ⟨ht, hC, hγ, hγB, hclose, hW, hpot, hZ, ha, haC, haQ⟩ := hbudget r hr y
  have hp := c.multiplierBulk_controls_ball_energy (f y) (p y) r 0 ht hC hB hs
    hγ hγB hclose hW hpot hZ ha haC haQ
  have hp₀ : 0 ≤ c.ballPotential (p y) r := (by positivity : 0 ≤ 4 * ‖_‖ ^ 2).trans hpot
  have h : 0 ≤ 40 * c.multiplierBulk (f y) (p y) r 0 :=
    (mul_nonneg ht.le (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg hγ.le (sq_nonneg _))) (mul_nonneg hC (sq_nonneg _)))
      (mul_nonneg hp₀ (sq_nonneg _)))).trans hp
  exact nonneg_of_mul_nonneg_right h (by norm_num)

end Ball

section Averaging

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Transfer the signed wave test using the actual radial average. Both its
symmetry and contraction are supplied by `JoinedShellAverages`. This step
does not commute finite-interval derivatives through the compressed average. -/
theorem abs_inner_joinedShellAverage_wave_le {S₀ W : Hx →L[ℝ] Hx}
    {U L : Hx} {ε C r : ℝ} {j m N : ℕ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hr : 0 ≤ r) (hj : j ≤ m)
    (hWave : let avg := joinedShellAverage a b S τ
      |⟪avg L, S₀ (avg U)⟫ + ((j : ℝ) + 1 / 2) * ⟪W (avg U), avg U⟫| ≤
        (C * |(j : ℝ) + 1 / 2| / Real.sqrt N + r) * ‖avg U‖ ^ 2) :
    let avg := joinedShellAverage a b S τ
    |⟪L, ε • joinedPairingMultiplier avg S₀ U⟫ +
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W U, U⟫| ≤
      ε * (C * (m + 1) / Real.sqrt N + r) * ‖U‖ ^ 2 := by
  intro avg
  have h := abs_inner_joinedPairingMultiplier_wave_le (Pi := avg)
    (joinedShellAverage_symm a b S τ) (norm_joinedShellAverage_le a b S τ) (by positivity) hWave
  have hw := outer_zero_order_wave_error_le (ε := 1) zero_le_one hC hr
    (norm_nonneg U) le_rfl hj (by simpa only [one_mul] using h)
  rw [real_inner_smul_right, mul_assoc ε, ← mul_add, abs_mul, abs_of_nonneg hε, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hw) hε

/-- The additional test against the scalar shell damping costs two powers of
`ε`. This supplies the damping input with constant `|B| * ‖S₀‖`. -/
theorem abs_inner_joinedShellAverage_damping_le (S₀ : Hx →L[ℝ] Hx) (ε B : ℝ) (U : Hx) :
    |⟪(-(ε * B)) • U, ε • joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U⟫| ≤
      (|B| * ‖S₀‖) * ε ^ 2 * ‖U‖ ^ 2 := by
  have h := abs_inner_joinedPairingMultiplier_damping_le
    (joinedShellAverage_symm a b S τ) (norm_joinedShellAverage_le a b S τ)
    (S₀ := S₀) (B := B • ContinuousLinearMap.id ℝ Hx) ε U
  have hb : ‖B • ContinuousLinearMap.id ℝ Hx‖ ≤ |B| := calc
    _ ≤ ‖B‖ * ‖ContinuousLinearMap.id ℝ Hx‖ := norm_smul_le _ _
    _ ≤ _ := by rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le)
  change |⟪(-ε) • (B • U), ε • joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U⟫| ≤ _ at h
  rw [smul_smul, neg_mul] at h
  exact h.trans (by gcongr)

/-- The corrected shell source test has a bounded norm in the three-slot
shell energy. The derivative, temporal, mass, and nonlocal contributions
are displayed separately, with `F` controlled by its Dirichlet primitive. -/
theorem norm_joinedShellAverage_source_test_le {S₀ : Hx →L[ℝ] Hx}
    {U V F MV : Hx} {ε lam K A : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hK : 0 < K)
    (hF : ‖F‖ ≤ 4 * K / ε * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖) :
    let avg := joinedShellAverage a b S τ
    ‖U + (MV + (ε * lam) • F) + ε • joinedPairingMultiplier avg S₀ U‖ ≤
      (1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) *
        Real.sqrt (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2) := by
  intro avg
  let e := ‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2
  have hq : 0 ≤ lam / K := div_nonneg hlam hK.le
  have hU : ‖U‖ ≤ Real.sqrt e := Real.le_sqrt_of_sq_le (by
    dsimp only [e]
    exact (le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg _))).trans
      (le_add_of_nonneg_right (mul_nonneg hlam (sq_nonneg _))))
  have hV : Real.sqrt (lam / K) * ‖V‖ ≤ Real.sqrt e := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hq]
    dsimp only [e]
    linarith only [sq_nonneg ‖U‖, mul_nonneg hlam (sq_nonneg A)]
  have hprod : Real.sqrt (lam * K) * Real.sqrt (lam / K) = lam := by
    rw [← Real.sqrt_mul (mul_nonneg hlam hK.le),
      show lam * K * (lam / K) = lam ^ 2 by field_simp, Real.sqrt_sq hlam]
  have hMV : ‖MV‖ ≤ 5 * Real.sqrt (lam * K) * Real.sqrt e := calc
    _ ≤ 5 * lam * ‖V‖ := hM
    _ = (5 * Real.sqrt (lam * K)) * (Real.sqrt (lam / K) * ‖V‖) := by
      calc
        _ = 5 * (Real.sqrt (lam * K) * Real.sqrt (lam / K)) * ‖V‖ := by rw [hprod]
        _ = _ := by ring
    _ ≤ _ := by gcongr
  have hMass : ‖(ε * lam) • F‖ ≤ 4 * (lam * K) * Real.sqrt e := calc
    _ = (ε * lam) * ‖F‖ := by rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε.le hlam)]
    _ ≤ (ε * lam) * (4 * K / ε * ‖U‖) := by gcongr
    _ = 4 * (lam * K) * ‖U‖ := by field_simp
    _ ≤ _ := by gcongr
  have hn (v : Hx) : ‖avg v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using avg.le_of_opNorm_le (norm_joinedShellAverage_le a b S τ) v
  have hAdd : ‖ε • joinedPairingMultiplier avg S₀ U‖ ≤ ε * ‖S₀‖ * Real.sqrt e := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hε.le
    change ‖avg (S₀ (avg U))‖ ≤ _
    exact (hn _).trans ((S₀.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hn _).trans hU) (norm_nonneg _)))
  calc
    _ ≤ (‖U‖ + (‖MV‖ + ‖(ε * lam) • F‖)) + ‖ε • joinedPairingMultiplier avg S₀ U‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl (norm_add_le _ _))) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add hU (add_le_add hMV hMass)) hAdd).trans_eq (by ring)

/-- Section 5.4, (5.40), source estimate after absorption. The outer source is paired with the
actual radially averaged correction. Only the ball test bound is supplied as a source-pairing
hypothesis. -/
theorem joined_basic_B_of_absorbed_pairing {S₀ : Hx →L[ℝ] Hx}
    {U V F MV hx : Hx} {ε lam K A Ib pb Cb Sb d : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hK : 0 < K) (hd : 0 < d)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hF : ‖F‖ ≤ 4 * K / ε * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖) :
    let Ix := ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)
    let energyNorm := (Real.sqrt ε)⁻¹ * Real.sqrt (Ib + Ix)
    let T := U + (MV + (ε * lam) • F) + ε • joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U
    d * (Ib + Ix) ≤ pb - ⟪hx, T⟫ →
    |pb| ≤ Cb * Sb * energyNorm →
    ε * energyNorm ≤
      ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) / d := by
  intro Ix energyNorm T hpair hb
  let Cx := 1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖
  have hCx : 0 ≤ Cx := by dsimp only [Cx]; positivity
  have hv : 0 ≤ ‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2 := by positivity
  have hIx : 0 ≤ Ix := mul_nonneg hε.le hv
  have hs := Real.sqrt_pos.2 hε
  have hroot : Real.sqrt (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2) ≤ energyNorm := by
    apply (le_inv_mul_iff₀ hs).2
    rw [← Real.sqrt_mul hε.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left hIb)
  have ht : ‖T‖ ≤ Cx * energyNorm :=
    (norm_joinedShellAverage_source_test_le (τ := τ) hε hlam hK hF hM (S₀ := S₀) (A := A)).trans
      (mul_le_mul_of_nonneg_left hroot hCx)
  have hxPair : |⟪hx, T⟫| ≤ ((Real.sqrt ε)⁻¹ * Cx) * ‖hx‖ * Real.sqrt (Ib + Ix) := calc
    _ ≤ ‖hx‖ * ‖T‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖hx‖ * (Cx * energyNorm) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = _ := by dsimp only [energyNorm]; ring
  have hbPair : |pb| ≤ ((Real.sqrt ε)⁻¹ * Cb) * Sb * Real.sqrt (Ib + Ix) :=
    hb.trans_eq (by dsimp only [energyNorm]; ring)
  refine (joined_basic_B_of_source_bounds hε hd hIb hIx (by positivity) (by positivity)
    hSb (norm_nonneg _) hpair hbPair hxPair).trans_eq ?_
  field_simp [hs.ne', hd.ne']
  dsimp only [Cx]
  ring

end Averaging

/-- Section 5.4, (5.40): choose the wave count before the non-wave constants. A polynomial
comparison loss `p` in squared energy can be absorbed by an error of strictly higher power `B`,
leaving the definite margin `1/32`. -/
theorem eventually_joined_base_budgets (m : ℕ) (Cwave : ℝ) :
    ∃ Nmin : ℕ, 1 ≤ Nmin ∧ ∀ N ≥ Nmin, ∀ (C D p B : ℝ) (rRadial rWave : ℝ → ℝ),
      p < B → Tendsto rRadial (𝓝[>] (0 : ℝ)) (𝓝 0) →
      Tendsto rWave (𝓝[>] (0 : ℝ)) (𝓝 0) →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε ≤ 1 ∧ 1 ≤ radialCut ε ∧
        outerZeroOrderBudget ε (ε ^ (3 / 64 : ℝ)) (radialCut ε) C Cwave
          (rRadial ε) (rWave ε) m N ≤ 1 / 16 ∧
        ∀ {err Z E : ℝ}, 0 ≤ E → 0 ≤ D →
          |err| ≤ D * ε ^ B * Z ^ 2 → Z ^ 2 ≤ ε ^ (-p) * E →
          err ≤ (1 / 16 - 1 / 32) * E := by
  obtain ⟨Nmin, hmin, _, hN⟩ := eventually_outer_zero_order_half_margin m
    (Cwave := Cwave) (δ := 1 / 8) (by norm_num)
  refine ⟨Nmin, hmin, ?_⟩
  intro N hNM C D p B rRadial rWave hpB hrRadial hrWave
  have ht : Tendsto (fun ε : ℝ => D * ε ^ (B - p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hp : 0 < B - p := sub_pos.mpr hpB
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (((Real.continuousAt_rpow_const 0 (B - p) (Or.inr hp.le)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul D)
  filter_upwards [hN N hNM C rRadial rWave hrRadial hrWave,
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))] with ε hε hsmall
  obtain ⟨he, he₁, hK, hbudget⟩ := hε
  refine ⟨he, he₁, hK, hbudget.trans_eq (by norm_num), ?_⟩
  intro err Z E hE hD herr hZ
  change D * ε ^ (B - p) < 1 / 32 at hsmall
  calc
    err ≤ _ := (le_abs_self _).trans herr
    _ ≤ (D * ε ^ B) * (ε ^ (-p) * E) :=
      mul_le_mul_of_nonneg_left hZ (mul_nonneg hD (Real.rpow_nonneg he.le _))
    _ = (D * ε ^ (B - p)) * E := by
      rw [mul_assoc D, ← mul_assoc (ε ^ B), ← Real.rpow_add he, ← sub_eq_add_neg, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall.le.trans_eq (by norm_num)) hE

end NLW
