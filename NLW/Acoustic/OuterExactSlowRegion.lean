module

public import NLW.Acoustic.OuterExactSlowReference
import all NLW.Acoustic.OuterExactSlowReference
import all NLW.Acoustic.OuterExactModelClose
import all NLW.Acoustic.OuterExactSlowWord
import all NLW.Acoustic.OuterExactSlowRead
import all NLW.Acoustic.OuterExactSlowPoint
import all NLW.Acoustic.OuterExactTwoJet
import all NLW.Acoustic.OuterExactOutgoing
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smooth reference on the slow region

Section 6.3, (6.9) on the slow disks. The solution of Lemma 4.7 has finite regularity. There is a
smooth reference, arbitrarily close to it in all words needed, which satisfies the bounds of the
comparison at all points over a set `K` of the slow region. The graph is assumed flat up to a power
of `ε` over `K`.

The results summarized here hold under the hypotheses of
`eventually_exists_outerExact_slow_reference`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The constants `C` and `Ctr` may be increased and the lower bound `m` of the time matrix decreased. -/
theorem OuterExactPointBounds.outerExact_mono_const {mode : FiniteGraphNormalization} {M : ℕ}
    {C C' m m' Λ lam tau θ r σ s₀ Ctr Ctr' ε α L J : ℝ} {Ω : Angles}
    {b : List MixedLetter → FiniteAcousticBackground}
    (h : OuterExactPointBounds mode M C m Λ lam tau θ r σ s₀ Ctr ε α L J Ω b) (hC : C ≤ C') (hm : m' ≤ m)
    (hCtr : Ctr ≤ Ctr') (hlam : 0 ≤ lam) (htau : 0 ≤ tau) :
    OuterExactPointBounds mode M C' m' Λ lam tau θ r σ s₀ Ctr' ε α L J Ω b :=
  { h with
    mass := fun p h₀ hp ↦ (h.mass p h₀ hp).trans (mul_le_mul_of_nonneg_right hC htau)
    flux := fun j p h₀ hp ↦ (h.flux j p h₀ hp).trans (mul_le_mul_of_nonneg_right hC hlam)
    reaction := fun p hp ↦ (h.reaction p hp).trans hC
    rotation := fun j ↦ (h.rotation j).trans hC
    angular := fun j ↦ (h.angular j).trans hC
    mass_lower := fun v u hv hu z ↦ (mul_le_mul_of_nonneg_right hm
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).trans (h.mass_lower v u hv hu z)
    principal := fun v u hv hu ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.principal v u hv hu
      exact ⟨h₁, h₂, h₃, h₄, h₅, fun x ↦ (h₆ x).trans (mul_le_mul_of_nonneg_right hCtr (Real.sqrt_nonneg _))⟩ }

/-- The words of the background of a function, from those of the zero reference and of its
two-jet. -/
private theorem capWord_eq_add {ε J : ℝ} {Ω : Angles} {height f : Phys → ℝ} {pole : UnitSphere}
    {ρ : Space → UnitSphere} {r : ℝ} (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (hf : ContDiff ℝ ∞ f) (e : ℝ × E)
    (w : List MixedLetter) : outerExactCapWord .outgoing ε J Ω height f pole ρ e w =
      outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e w +
        outerExactShift (dampingAmbientWord J (outerExactTwoJet ε J Ω height pole ρ f) w e).2 := by
  have h0 : ContDiff ℝ ∞ (fun _ : Phys ↦ (0 : ℝ)) := contDiff_const
  have hT := contDiff_outerExactTwoJet (J := J) (Ω := Ω) hε hh hrate hρ hcap hf
  let S : OuterExactJetSpace →L[ℝ] FiniteAcousticBackground :=
    outerExactShift.comp (ContinuousLinearMap.snd ℝ ℝ (AcousticOuterFirstJet × AcousticOuterSecondJet))
  have hfun : outerExactCapBackground .outgoing ε J Ω height f pole ρ = fun e ↦
      outerExactCapBackground .outgoing ε J Ω height (fun _ ↦ 0) pole ρ e +
        S (outerExactTwoJet ε J Ω height pole ρ f e) := by
    funext e
    have h := outerExactCapBackground_eq_add (mode := .outgoing) (ε := ε) (J := J) (Ω := Ω)
      (height := height) (p := pole) (ρ := ρ) hf h0 e
    rw [show (fun z : Phys ↦ f z - (fun _ : Phys ↦ (0 : ℝ)) z) = f from funext fun z ↦ sub_zero (f z)] at h
    exact h
  change dampingAmbientWord J (outerExactCapBackground .outgoing ε J Ω height f pole ρ) w e = _
  have hST : ContDiff ℝ ∞ (fun e ↦ S (outerExactTwoJet ε J Ω height pole ρ f e)) := S.contDiff.comp hT
  rw [hfun, congrFun (outerExactWord_add
    (contDiff_outerExactCapBackground hε hh h0 hrate hρ hcap) hST w) e]
  exact congrArg (_ + ·) (congrFun (outerExactWord_clm (J := J) S hT w) e)

/-- The change of the comparison does not enter the difference to the flat geometry. -/
private theorem flatWord_sub_shift (b b' : List MixedLetter → FiniteAcousticBackground)
    (v : List MixedLetter → AcousticOuterFirstJet × AcousticOuterSecondJet)
    (h : ∀ w, b w = b' w + outerExactShift (v w)) (w : List MixedLetter) :
    b w - outerSlowFlatWord b w = b' w - outerSlowFlatWord b' w := by
  have hlin : outerSlowFlatPart (b w) = outerSlowFlatPart (b' w) + outerExactShift (v w) := by
    rw [h, ← outerSlowFlatLin_apply, map_add, outerSlowFlatLin_apply, outerSlowFlatLin_apply]
    refine congrArg (outerSlowFlatPart (b' w) + ·) ?_
    rw [outerExactShift_apply]
    rfl
  rw [outerSlowFlatWord, outerSlowFlatWord, hlin, h]
  abel

private theorem time_entry_near {ε c₀ s t v V η : ℝ} (hv : 3 / 4 ≤ v) (hV : 3 / 4 ≤ V) (hvV : |v - V| ≤ 2 * η)
    (h₁ : s / 2 ≤ outgoingSlowA ε c₀ s V) (h₂ : outgoingSlowA ε c₀ s V ≤ 2 * s) (hs : |s - t| ≤ t / 8)
    (hη : 8 * η ≤ t / 16) (ht : 0 < t) (ht₂ : t ≤ 3 / 2) :
    t / 4 ≤ 1 / v - (1 + ε ^ 2 * c₀ - s) ∧ 1 / v - (1 + ε ^ 2 * c₀ - s) ≤ 4 := by
  have hv₀ : 0 < v := by linarith only [hv]
  have hV₀ : 0 < V := by linarith only [hV]
  have hdiff : |1 / v - 1 / V| ≤ 8 * η := by
    have he : 1 / v - 1 / V = (V - v) / (v * V) := by field_simp
    rw [he, abs_div, abs_of_pos (mul_pos hv₀ hV₀), div_le_iff₀ (mul_pos hv₀ hV₀), abs_sub_comm]
    have hη₀ : 0 ≤ η := by linarith only [(abs_nonneg _).trans hvV]
    have hp : 1 / 4 ≤ v * V := by nlinarith only [hv, hV]
    nlinarith only [hvV, hη₀, mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 8 * η)]
  rw [outgoingSlowA] at h₁ h₂
  obtain ⟨a₁, a₂⟩ := abs_le.mp hdiff
  obtain ⟨b₁, b₂⟩ := abs_le.mp hs
  constructor
  · linarith only [h₁, a₁, b₁, hη, ht]
  · linarith only [h₂, a₂, b₂, hη, ht₂]

/-- Section 6.3, the smooth reference on the slow region. The net of caps, the frequencies, the
order `M` and the exponent `q` of the polynomial bounds are fixed. For every constant `C₀` of Lemma
4.7 there is `C`, and for all large `p` and every `H` there is `N`, such that the following holds
for all small `ε`. Let `V`, `P` be the slow solution for `a' ≤ s ≤ b'` on `D` with the bounds of the
lemma through order `M + 2`, and `|V - 1| ≤ 1 / 8`. Let `G` be a potential of class `C ^ (M + 3)`,
independent of the angles, equal to `P` near `K ⊆ D`, with words at most `ε ^ (-q)`. Let the graphs
over `K` for `a ≤ t ≤ b` be flat up to `ε ^ N`, with slow times inside `(a', b')`. Then for every `η
> 0` there is a smooth periodic function `f` whose words through order `M + 3` differ from those of
`G` by at most `η` at the graphs over `K`, and which satisfies `OuterExactPointBounds` at all points
over `K`, with the constant `C` and residual `ε ^ H`. Here `|α| ≤ ε ^ N`, `|ε² ℓ| ≤ 1`, `ε⁻¹ ≤ J`,
`ε² ≤ a'`, `2 ε² ≤ a`, `b ≤ 3 / 2`, `s₀ ≤ a / 2`, and the height is smooth, periodic and has nonzero
speed. -/
theorem eventually_exists_outerExact_slow_reference {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (Ω : Angles) (M q : ℕ) :
    ∃ p₀ : ℕ, ∀ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ p ≥ p₀, ∀ H : ℕ, ∃ N : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (_ : 0 < ε) {α ℓ c₀ J a' b' a b s₀ Γ R₀ : ℝ} {k : ℕ} {D K : Set UnitSphere} {Ri Gi : Space → ℝ}
        {V P : ℝ × Space → ℝ} {height G : Phys → ℝ},
      |α| ≤ ε ^ N → |ε ^ 2 * ℓ| ≤ 1 → ε⁻¹ ≤ J → ε ^ 2 ≤ a' → 2 * ε ^ 2 ≤ a → b ≤ 3 / 2 → s₀ ≤ a / 2 →
      OuterSlowSolution ε c₀ ℓ (ε * J) a' b' k D Ri Gi V P →
      OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a' b' (M + 2) D V P → 1 ≤ k → IsOpen D → K ⊆ D →
      (∀ s ∈ Ioo a' b', ∀ y ∈ K, |V (s, (y : Space)) - 1| ≤ 1 / 8) →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
      (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
      (∀ t ∈ Icc a b, ∀ (θ : Angles), ∀ y ∈ K,
        roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) ∈ Ioo a' b') →
      ContDiff ℝ (M + 3 : ℕ) G → AcousticPhysicalPeriodic G →
      (∀ (κ : ℝ) (θ θ' : Angles) (x : Space), G (κ, (θ, x)) = G (κ, (θ', x))) →
      (∀ κ, roundSlowPacketTime ε c₀ κ ∈ Ioo a' b' → ∀ y ∈ K, ∀ᶠ x : ℝ × Space in 𝓝 (κ, (y : Space)),
        G (x.1, (0, x.2)) = P (roundSlowPacketTime ε c₀ x.1, x.2)) →
      (∀ t ∈ Icc a b, ∀ (θ : Angles), ∀ y ∈ K, ∀ v : List MixedLetter, v.length ≤ M + 2 →
        ‖dampingAmbientWord J G v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ (ε ^ q)⁻¹) →
      (∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ρ i y ∈ K →
        OuterExactFlatGraph ε J c₀ Ω height M N q (pole i) (ρ i) t θ y) →
      ∀ η > (0 : ℝ), ∃ f : Phys → ℝ, ContDiff ℝ ∞ f ∧ AcousticPhysicalPeriodic f ∧
        (∀ t ∈ Icc a b, ∀ (θ : Angles), ∀ y ∈ K, ∀ v : List MixedLetter, v.length ≤ M + 3 →
          ‖dampingAmbientWord J (fun x ↦ f x - G x) v
            (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ η) ∧
        ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ρ i y ∈ K →
          OuterExactPointBounds .outgoing M C (t / 8) (ε ^ p)⁻¹ (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) ε
            (ε ^ p) (ε ^ H) s₀ 1 ε α (ε ^ 2 * ℓ) J Ω
              (outerExactCapWord .outgoing ε J Ω height f (pole i) (ρ i) (t, (θ, (y : Space)))) := by
  let q' := q * (M + 1) + 5
  choose p₀ hp₀ using fun i ↦ exists_outerExact_slow_pointBounds (hnet.smooth i) (hnet.mem i) Ω M q'
  choose Kj hKj hjet using fun i ↦ exists_outerExactTwoJet_word_le (hnet.smooth i) (hnet.mem i) M
  choose Ke Pe hKe hentry using fun i ↦ exists_entry_word_le (hnet.smooth i) (hnet.mem i) M
  have hsumle (g : Fin n → ℕ) (i : Fin n) : g i ≤ ∑ i, g i :=
    Finset.single_le_sum (f := g) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨∑ i, p₀ i, fun C₀ hC₀ ↦ ?_⟩
  choose Ci hCi hNi using fun i ↦ hp₀ i (C₀ + 1) (by positivity)
  refine ⟨∑ i, Ci i, Finset.sum_nonneg fun i _ ↦ hCi i, fun p hp H ↦ ?_⟩
  choose Ni εi hεi hmain using fun i ↦ hNi i p ((hsumle p₀ i).trans hp) H
  refine ⟨(∑ i, Ni i) + 3, ?_⟩
  let Kt := 1 + ∑ i, Kj i
  have hKt (i : Fin n) : Kj i ≤ Kt := (Finset.single_le_sum (f := Kj)
    (fun i _ ↦ zero_le_one.trans (hKj i)) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hKt₀ : 0 < Kt := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hKj i))
  have hΩ : 0 ≤ ‖Ω‖ := norm_nonneg _
  filter_upwards [eventually_all.mpr fun i ↦ Ioo_mem_nhdsGT (hεi i),
    eventually_le_inv (by positivity : 0 < 3 * (Kt * (1 + ‖Ω‖) ^ 2) + 1),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with ε hεs hKε hε16
  intro hε α ℓ c₀ J a' b' a b s₀ Γ R₀ k D K Ri Gi V P height G hα hL hJ ha' ha hb hs₀ hsol hbounds hk hD hKD hV
    hh hhp hrate htime hG hGp hGa hagree hGw hflat η hη
  have hε₁ : ε ≤ 1 := hε16.2.le.trans (by norm_num)
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hJ₁ : 1 ≤ J := hεi.trans hJ
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ₁
  have hpow {m n : ℕ} (h : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁ h
  have hinvp (m : ℕ) : 1 ≤ (ε ^ m)⁻¹ := (one_le_inv₀ (pow_pos hε m)).mpr (pow_le_one₀ hε.le hε₁)
  -- The closeness needed for the residual, uniformly over the region.
  let κ₀ := 1 + |ε ^ 2 * c₀| + |a'| + |b'|
  let B := (ε ^ q)⁻¹ + 1
  obtain ⟨Kc, hKc, hclosepoly⟩ := exists_outerExactModelPoly_close M ε J (ε ^ 2 * ℓ) B κ₀ (ε⁻¹ • Ω)
  let Z (i : Fin n) := Ke i * ((ε ^ q')⁻¹) ^ Pe i * ((ε ^ q)⁻¹) ^ M * Kc
  have hZ (i : Fin n) : 0 ≤ Z i := by
    have := hKe i
    positivity
  let Zt := 1 + ∑ i, Z i
  have hZt (i : Fin n) : Z i ≤ Zt := (Finset.single_le_sum (f := Z) (fun i _ ↦ hZ i)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hZt₀ : 0 < Zt := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ hZ i)
  have htau : 0 < ε ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  let η₁ := min (min η (ε ^ (H + 5) / Zt)) (min (ε ^ (9 / 4 : ℝ) / 2) (ε ^ 2 / 128))
  have hη₁ : 0 < η₁ := by positivity
  have hη₁a : η₁ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hη₁b : η₁ ≤ ε ^ (H + 5) / Zt := (min_le_left _ _).trans (min_le_right _ _)
  have hη₁c : 2 * η₁ ≤ ε ^ (9 / 4 : ℝ) := by
    have := (min_le_right (min η (ε ^ (H + 5) / Zt)) _).trans (min_le_left (ε ^ (9 / 4 : ℝ) / 2) (ε ^ 2 / 128))
    linarith only [this]
  have hη₁d : η₁ ≤ ε ^ 2 / 128 := (min_le_right _ _).trans (min_le_right _ _)
  have hη₁e : η₁ ≤ 1 / 128 := hη₁d.trans (div_le_div_of_nonneg_right (pow_le_one₀ hε.le hε₁) (by norm_num))
  obtain ⟨f, hf, hfp, hfa, hclose⟩ := exists_outerExact_smooth_reference hG hGp hh.continuous hhp J a b hη₁
  replace hfa := hfa hGa
  refine ⟨f, hf, hfp, fun t ht θ y _ v hv ↦ (hclose t ht θ y v hv).trans hη₁a, ?_⟩
  intro i t ht θ y hy
  have hg := hflat i t ht θ y hy
  let κ := height (t, (θ, (ρ i y : Space)))
  let σ := roundSlowPacketTime ε c₀ κ
  let e : ℝ × E := (t, (θ, (y : Space)))
  let F := outerExactCapBackground .outgoing ε J Ω height f (pole i) (ρ i)
  let β := outerExactCapWord .outgoing ε J Ω height f (pole i) (ρ i) e
  have hκ : σ ∈ Ioo a' b' := htime t ht θ (ρ i y) hy
  have hat : a ≤ t := ht.1
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have ht₀ : 0 < t := by linarith only [hat, ha, hε2]
  have htb : t ≤ 3 / 2 := ht.2.trans hb
  have hdang (w : List MixedLetter) (θ θ' : Angles) : dampingAmbientWord J (fun x ↦ f x - G x) w
      (κ, (θ, (ρ i y : Space))) = dampingAmbientWord J (fun x ↦ f x - G x) w (κ, (θ', (ρ i y : Space))) :=
    word_angle (fun κ θ θ' x ↦ congrArg₂ (· - ·) (hfa κ θ θ' x) (hGa κ θ θ' x)) w _ _ _ _
  have hcl (v : List MixedLetter) (hv : v.length ≤ M + 3) (θ' : Angles) :
      ‖dampingAmbientWord J (fun x ↦ f x - G x) v (κ, (θ', (ρ i y : Space)))‖ ≤ η₁ := by
    rw [hdang v θ' θ]
    exact hclose t ht θ (ρ i y) v hv
  -- Agreement with the slow potential for all angles.
  have hag (κ' : ℝ) (hκ' : roundSlowPacketTime ε c₀ κ' ∈ Ioo a' b') (y' : UnitSphere)
      (h : ∀ᶠ x : ℝ × Space in 𝓝 (κ', (y' : Space)),
        G (x.1, (0, x.2)) = P (roundSlowPacketTime ε c₀ x.1, x.2)) (θ' : Angles) :
      ∀ᶠ x : Phys in 𝓝 (κ', (θ', (y' : Space))), ‖x.2.2‖ = 1 →
        G x = P (roundSlowPacketTime ε c₀ x.1, x.2.2) := by
    have hc : ContinuousAt (fun x : Phys ↦ ((x.1, x.2.2) : ℝ × Space)) (κ', (θ', (y' : Space))) := by fun_prop
    filter_upwards [hc.eventually h] with x hx _
    exact (hGa x.1 x.2.1 0 x.2.2).trans hx
  -- The velocity.
  obtain ⟨hvel, hvw⟩ := hsol.outerExact_velocity hbounds hD hε hε₁ hJ₀ hC₀ ha' (n := M + 2) hG hf hGa hfa
    (hKD hy) hκ (hag κ hκ (ρ i y) (hagree κ hκ _ hy) 0) (fun v hv ↦ hcl v hv 0) hη₁c
  have hVy := hV σ hκ (ρ i y) hy
  set vf := outerExactSlowVelocity ε c₀ f (σ, (ρ i y : Space))
  set Vy := V (σ, (ρ i y : Space))
  obtain ⟨V₁, V₂⟩ := abs_le.mp hVy
  obtain ⟨u₁, u₂⟩ := abs_le.mp hvel
  have hvf : |vf - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [V₁, u₁, hη₁e], by linarith only [V₂, u₂, hη₁e]⟩
  -- The background of the reference.
  have hfw (v : List MixedLetter) (hv : v.length ≤ M + 2) :
      ‖dampingAmbientWord J f v (κ, (θ, (ρ i y : Space)))‖ ≤ B := by
    have hsub := congrFun (dampingAmbientWord_sub J ((hf.of_le (WithTop.coe_le_coe.mpr le_top)) :
      ContDiff ℝ (M + 3 : ℕ) f) hG v (by omega)) (κ, (θ, (ρ i y : Space)))
    have h₁ := hcl v (by omega) θ
    rw [hsub] at h₁
    have h₂ := hGw t ht θ (ρ i y) hy v hv
    have h₃ := norm_le_norm_sub_add (dampingAmbientWord J f v (κ, (θ, (ρ i y : Space))))
      (dampingAmbientWord J G v (κ, (θ, (ρ i y : Space))))
    simp only [B]
    linarith only [h₁, h₂, h₃, hη₁e]
  have htwo (w : List MixedLetter) (hw : w.length ≤ M) :
      ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height (pole i) (ρ i) f) w e‖ ≤
        (Kt * (1 + ‖Ω‖) ^ 2 * 2) * (ε ^ (q * (M + 1) + 2))⁻¹ := by
    refine (hjet i hε hε₁ hJ₁ (hinvp q) hh hrate hf t θ y hg.height_word (fun v hv ↦ hfw v hv) w hw).trans ?_
    have hB2 : B ≤ 2 * (ε ^ q)⁻¹ := by
      simp only [B]
      linarith only [hinvp q]
    have := hKt i
    calc _ ≤ Kt * (1 + ‖Ω‖) ^ 2 * (ε ^ 2)⁻¹ * ((ε ^ q)⁻¹) ^ M * (2 * (ε ^ q)⁻¹) := by gcongr
      _ = (Kt * (1 + ‖Ω‖) ^ 2 * 2) * ((ε ^ 2)⁻¹ * ((ε ^ q)⁻¹) ^ M * (ε ^ q)⁻¹) := by ring
      _ = _ := by
        rw [inv_pow, ← mul_inv, ← mul_inv]
        congr 2
        ring
  have hadd := capWord_eq_add (J := J) (Ω := Ω) hε.ne' hh hrate (hnet.smooth i) (hnet.mem i) hf e
  have hβq (w : List MixedLetter) (hw : w.length ≤ M) : ‖β w‖ ≤ (ε ^ q')⁻¹ := by
    have h₁ : ‖β w‖ ≤ (ε ^ q)⁻¹ + (Kt * (1 + ‖Ω‖) ^ 2 * 2) * (ε ^ (q * (M + 1) + 2))⁻¹ := by
      change ‖outerExactCapWord .outgoing ε J Ω height f (pole i) (ρ i) e w‖ ≤ _
      rw [hadd w]
      refine (norm_add_le _ _).trans (add_le_add (hg.word_le w hw) ?_)
      rw [norm_outerExactShift_apply]
      exact (norm_snd_le _).trans (htwo w hw)
    have h₂ : (ε ^ q)⁻¹ ≤ (ε ^ (q * (M + 1) + 2))⁻¹ := inv_anti₀ (pow_pos hε _) (hpow (by nlinarith only []))
    have h₃ : 0 < (ε ^ (q * (M + 1) + 2))⁻¹ := inv_pos.mpr (pow_pos hε _)
    calc ‖β w‖ ≤ (3 * (Kt * (1 + ‖Ω‖) ^ 2) + 1) * (ε ^ (q * (M + 1) + 2))⁻¹ := by
          have : 0 ≤ Kt * (1 + ‖Ω‖) ^ 2 := by positivity
          nlinarith only [h₁, h₂, mul_nonneg this h₃.le]
      _ ≤ ε⁻¹ * (ε ^ (q * (M + 1) + 2))⁻¹ := mul_le_mul_of_nonneg_right hKε h₃.le
      _ = (ε ^ (q * (M + 1) + 3))⁻¹ := by rw [← mul_inv]; congr 1; ring
      _ ≤ _ := inv_anti₀ (pow_pos hε _) (hpow (by omega))
  have hNN : ε ^ ((∑ i, Ni i) + 3) ≤ ε ^ Ni i := hpow ((hsumle Ni i).trans (Nat.le_add_right _ 3))
  -- The slow time is close to the parameter.
  have hσt : |σ - t| ≤ t / 8 := by
    have h₁ := (hg.height_sub [] (Nat.zero_le _)).trans (hpow (Nat.le_add_left 3 _))
    have h₂ : 1 + ε ^ 2 * c₀ - t - κ = σ - t := by
      change _ = 1 + ε ^ 2 * c₀ - κ - t
      ring
    change |1 + ε ^ 2 * c₀ - t - κ| ≤ ε ^ 3 at h₁
    rw [h₂] at h₁
    have h₃ : ε ^ 3 ≤ ε ^ 2 / 16 := by
      calc ε ^ 3 = ε ^ 2 * ε := by ring
        _ ≤ ε ^ 2 * (1 / 16) := mul_le_mul_of_nonneg_left hε16.2.le hε2.le
        _ = _ := by ring
    linarith only [h₁, h₃, hat, ha, hε2]
  have hRe : (F e).2.1.1.1 = vf := by
    have h := background_velocity (ε := ε) (J := J) (c₀ := c₀) Ω (height := height) (pole := pole i) hf hfa
      (hnet.smooth i) e
    have h₂ := h.2.1
    rw [h.1] at h₂
    exact h₂
  obtain ⟨w₁, w₂⟩ := abs_le.mp hvf
  have hκIcc := Ioo_subset_Icc_self hκ
  have hAA := time_entry_near (ε := ε) (c₀ := c₀) (s := σ) (t := t) (v := vf) (V := Vy) (η := η₁)
    (by linarith only [w₁]) (by linarith only [V₁]) hvel (hsol.mass_lower _ hκIcc _ (hKD hy))
    (hsol.mass_upper _ hκIcc _ (hKD hy)) hσt (by linarith only [hη₁d, hat, ha, hε2]) ht₀ htb
  have hA : outerSlowTimeEntry (F e) = 1 / vf - (1 + ε ^ 2 * c₀ - σ) := by
    rw [outerSlowTimeEntry, hRe]
    have : (F e).1.1.1.2 = 1 + ε ^ 2 * c₀ - σ := by
      change κ = 1 + ε ^ 2 * c₀ - (1 + ε ^ 2 * c₀ - κ)
      ring
    rw [this]
  -- The residual.
  have hκ₀ : |κ| ≤ κ₀ := by
    have h₁ : κ = 1 + ε ^ 2 * c₀ - σ := by
      change κ = 1 + ε ^ 2 * c₀ - (1 + ε ^ 2 * c₀ - κ)
      ring
    have h₂ : |σ| ≤ |a'| + |b'| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [hκ.1, neg_abs_le a', abs_nonneg b']
      · linarith only [hκ.2, le_abs_self b', abs_nonneg a']
    rw [h₁]
    have h₃ := abs_sub (1 + ε ^ 2 * c₀) σ
    have h₄ := abs_add_le (1 : ℝ) (ε ^ 2 * c₀)
    rw [abs_one] at h₄
    simp only [κ₀]
    linarith only [h₂, h₃, h₄]
  have hfn : ContDiff ℝ (M + 2 : ℕ) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hGn : ContDiff ℝ (M + 2 : ℕ) G := hG.of_le (by exact_mod_cast Nat.le_succ (M + 2))
  have hzero (w : List MixedLetter) (hw : w.length ≤ M) :
      dampingAmbientWord J (outerExactModelPoly (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) G) w
        (κ, (θ, (ρ i y : Space))) = 0 := by
    have hG₂ : ContDiff ℝ 2 G := hG.of_le (by exact_mod_cast (by omega : 2 ≤ M + 3))
    have hpolyC : ContDiff ℝ M (outerExactModelPoly (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) G) := by
      have wc (v : List MixedLetter) (hv : v.length ≤ 2) : ContDiff ℝ M (dampingAmbientWord (ε * J) G v) :=
        contDiff_dampingAmbientWord (ε * J) hGn v (by omega)
      have hl : ContDiff ℝ M (outerExactModelLinear (ε * J) (ε⁻¹ • Ω) G) :=
        ((contDiff_const.mul ((contDiff_const.mul (wc _ (by simp))).add (contDiff_const.mul (wc _ (by simp))))).add
          (contDiff_fst.mul (contDiff_const.mul (wc _ (by simp))))).add
            ((ContDiff.sum fun i _ ↦ wc _ (by simp)).div_const 2)
      exact ((contDiff_const.mul (wc _ (by simp))).mul (hl.add contDiff_const)).sub
        (contDiff_const.mul (wc _ (by simp)))
    have hGd := outerExact_dampingPeriodic hGp
    have hpolyp : DampingPeriodic (outerExactModelPoly (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) G) := by
      intro t θ y
      constructor
      · simp only [outerExactModelPoly, outerExactModelLinear, (fun v ↦ (hGd.word (J := ε * J) v t θ y).1)]
      · simp only [outerExactModelPoly, outerExactModelLinear, (fun v ↦ (hGd.word (J := ε * J) v t θ y).2)]
    have hnear : ∀ᶠ x : ℝ × UnitSphere in 𝓝 (κ, ρ i y), ∀ θ' : Angles,
        outerExactModelPoly (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) G (x.1, (θ', (x.2 : Space))) = 0 := by
      have hc₁ : ContinuousAt (fun x : ℝ × UnitSphere ↦ ((x.1, (x.2 : Space)) : ℝ × Space)) (κ, ρ i y) :=
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt
      have hc₂ : ContinuousAt (fun x : ℝ × UnitSphere ↦ roundSlowPacketTime ε c₀ x.1) (κ, ρ i y) := by
        have : Continuous (roundSlowPacketTime ε c₀) := by
          unfold roundSlowPacketTime
          fun_prop
        exact (this.comp continuous_fst).continuousAt
      filter_upwards [hc₁.eventually (hagree κ hκ _ hy).eventually_nhds,
        hc₂.eventually (isOpen_Ioo.mem_nhds hκ),
        continuous_snd.continuousAt.eventually (hD.mem_nhds (hKD hy))] with x hx₁ hx₂ hx₃ θ'
      exact slow_poly_eq_zero hsol hk hD Ω hG₂ hx₃ hx₂ (hag x.1 hx₂ x.2 hx₁ θ')
    exact (outerExactWord_eq_zero_of_sphere hpolyC hpolyp hnear w hw).self_of_nhds θ
  have hpolysmall := hclosepoly (q := (κ, (θ, (ρ i y : Space)))) (η := η₁) hκ₀ hGn hfn
    (fun w hw ↦ (hGw t ht θ (ρ i y) hy w hw).trans (le_add_of_nonneg_right zero_le_one)) hfw
    (fun w hw ↦ hcl w (by omega) θ) hzero
  have hres (w : List MixedLetter) (hw : w.length ≤ M) :
      |dampingAmbientWord J (fun z ↦ outerSlowModelEntry (ε ^ 2 * ℓ) (F z)) w e| ≤ ε ^ (H + 5) := by
    refine (hentry i (Λ := (ε ^ q')⁻¹) (H := (ε ^ q)⁻¹) (B := Kc * η₁) hε.ne' hJ₁ (hinvp q') (hinvp q) hh hrate hf
      (by rw [hRe]; linarith only [w₁]) hβq hg.height_word hpolysmall w hw).trans ?_
    calc _ = Z i * η₁ := by simp only [Z]; ring
      _ ≤ Zt * (ε ^ (H + 5) / Zt) := mul_le_mul (hZt i) hη₁b hη₁.le hZt₀.le
      _ = _ := by field_simp
  have hfinal := hmain i (θ := θ) (y := y) (s₀ := s₀) (J := J) (α := α) (ℓ := ℓ) (c₀ := c₀) hε (hεs i).2
    (hα.trans hNN) hL hJ (ha.trans hat) htb (by linarith only [hs₀, hat]) hh hrate hf hfa hvw hvf
    (by rw [hA]; exact hAA.1) (by rw [hA]; exact hAA.2) hres hβq
    (fun w hw ↦ by
      change ‖β w - outerSlowFlatWord β w‖ ≤ _
      rw [flatWord_sub_shift β _ _ (fun w ↦ hadd w) w]
      exact (hg.flat w hw).trans hNN)
    (fun w hw ↦ (hg.height_sub w hw).trans hNN)
  exact hfinal.outerExact_mono_const (Finset.single_le_sum (f := Ci) (fun i _ ↦ hCi i) (Finset.mem_univ i))
    le_rfl le_rfl (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hε.le _)

end NLW
