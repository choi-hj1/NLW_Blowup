module

public import NLW.Acoustic.OuterExactOutgoing
public import NLW.Acoustic.OuterExactSlowRegion
import all NLW.Acoustic.OuterExactOutgoing
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing comparison from Lemma 4.7 and the chart solutions

Section 6.3, the region beyond `s₀`. The solution of Lemma 4.7 between the packets and the solutions
of Proposition 4.6 in the charts are the pieces of the comparison function on the outgoing interval.
The structure `OuterExactOutgoingPieces` lists what is used about them. Given these, the theorem
gives one comparison function with the bounds of (6.9), close to every piece over its support.

The results summarized here hold under the hypotheses of
`eventually_exists_outerExact_outgoing_reference`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The directions in the support of the cutoff of the slow region. -/
@[expose] def outerExactSlowSet {κ : Type} [Fintype κ] (Q R : ℝ) (cen : κ → UnitSphere) : Set UnitSphere :=
  {y | (y : Space) ∈ tsupport (outerExactPartition Q R cen none)}

/-- The solutions of the leading equation on the outgoing interval `a ≤ s ≤ b`, with their bounds.

* The disks of scale `R` about the chart centers are separated in the slow distance.
* The height has words of polynomial size, and the graphs are flat up to `ε ^ N` over the slow set,
  with slow times inside the interval `(a', b')` of the slow solution (Lemma 4.2(iii)).
* `V`, `P` is the slow solution with the bounds of Lemma 4.7 through order `M + 2` and `|V - 1| ≤ 1
  / 8`; `Gs` is a function of class `C ^ (M + 4)` equal to `P` near the slow set.
* The chart solutions `Gc` satisfy the bounds of (6.9) over the supports of their cutoffs, with the
  constant `Cc`, the time matrix at least `μ s`, the bound `Cr` of the transport along the sphere
  and residual `ε ^ H` (Proposition 4.6).
* On the overlaps the slow solution and the chart solution satisfy `OuterExactOverlapData` with
  residuals of the leading equation at most `ε ^ A₀` and with data equal up to `ε ^ A₀` on the
  initial graph (Lemma 4.7(i)). -/
structure OuterExactOutgoingPieces {κ : Type} [Fintype κ] {n : ℕ} (pole : Fin n → UnitSphere)
    (ρ : Fin n → Space → UnitSphere) (M q p H N A₀ k : ℕ)
    (C₀ Cc Cr μ Λ ε α ℓ c₀ J R a' b' a b s₀ Γ R₀ : ℝ) (Ω : Angles) (height : Phys → ℝ) (cen : κ → UnitSphere)
    (D : Set UnitSphere) (Ri Gi : Space → ℝ) (V P : ℝ × Space → ℝ) (Gs : Phys → ℝ) (Gc : κ → Phys → ℝ) :
    Prop where
  disk_ge : 17 ≤ R
  disk_le : R ≤ ε * J
  separated : Pairwise fun k l ↦ 4 * R < ε * J * ‖(cen k : Space) - cen l‖
  height_smooth : ContDiff ℝ ∞ height
  height_periodic : AcousticPhysicalPeriodic height
  height_rate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0
  height_word : ∀ v : List MixedLetter, 0 < v.length → v.length ≤ M + 4 → ∀ t ∈ Icc a b, ∀ (θ : Angles)
    (y : UnitSphere), ‖dampingAmbientWord J height v (t, (θ, (y : Space)))‖ ≤ (ε ^ q)⁻¹
  flat : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ρ i y ∈ outerExactSlowSet (ε * J) R cen →
    OuterExactFlatGraph ε J c₀ Ω height M N q (pole i) (ρ i) t θ y
  slow_time : ∀ t ∈ Icc a b, ∀ (θ : Angles), ∀ y ∈ outerExactSlowSet (ε * J) R cen,
    roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) ∈ Ioo a' b'
  slow : OuterSlowSolution ε c₀ ℓ (ε * J) a' b' k D Ri Gi V P
  slow_bounds : OuterSlowBounds ε Γ c₀ C₀ R₀ (ε * J) a' b' (M + 2) D V P
  slow_order : 1 ≤ k
  slow_open : IsOpen D
  slow_set : outerExactSlowSet (ε * J) R cen ⊆ D
  slow_one : ∀ s ∈ Ioo a' b', ∀ y ∈ outerExactSlowSet (ε * J) R cen, |V (s, (y : Space)) - 1| ≤ 1 / 8
  slow_smooth : ContDiff ℝ (M + 4 : ℕ) Gs
  slow_periodic : AcousticPhysicalPeriodic Gs
  slow_angles : ∀ (κ : ℝ) (θ θ' : Angles) (x : Space), Gs (κ, (θ, x)) = Gs (κ, (θ', x))
  slow_eq : ∀ κ, roundSlowPacketTime ε c₀ κ ∈ Ioo a' b' → ∀ y ∈ outerExactSlowSet (ε * J) R cen,
    ∀ᶠ x : ℝ × Space in 𝓝 (κ, (y : Space)), Gs (x.1, (0, x.2)) = P (roundSlowPacketTime ε c₀ x.1, x.2)
  slow_word : ∀ t ∈ Icc a b, ∀ (θ : Angles), ∀ y ∈ outerExactSlowSet (ε * J) R cen,
    ∀ v : List MixedLetter, v.length ≤ M + 2 →
      ‖dampingAmbientWord J Gs v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ (ε ^ q)⁻¹
  chart_smooth : ∀ k, ContDiff ℝ ∞ (Gc k)
  chart_periodic : ∀ k, AcousticPhysicalPeriodic (Gc k)
  chart_bounds : ∀ i k, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
    (ρ i y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen (some k)) →
      OuterExactPointBounds .outgoing M Cc (μ * t) (ε ^ p)⁻¹ (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) ε (ε ^ p)
        (ε ^ H) s₀ Cr ε α (ε ^ 2 * ℓ) J Ω
          (outerExactCapWord .outgoing ε J Ω height (Gc k) (pole i) (ρ i) (t, (θ, (y : Space))))
  overlap : ∀ (k : κ) (y : UnitSphere), (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen (some k)) →
    (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen none) →
      OuterExactOverlapData ε J (ε ^ 2 * ℓ) Λ a b (ε ^ A₀) q (M + 4) Ω height Gs (Gc k) y

/-- Section 6.3, the comparison function on the outgoing interval. The net of caps, the frequencies
`Ω`, the order `M`, the exponent `q` of the polynomial bounds, the constants `C₀` of Lemma 4.7,
`Cc`, `Cr ≥ 1`, `0 ≤ μ ≤ 1 / 8` of the charts and the bound `Λ` are fixed. Then there are a constant
`C` and `p₀`, and for `p ≥ p₀`, the wanted accuracies `N₂` of the residual and `A` of the closeness
there are the accuracies `H`, `N`, `A₀` needed in `OuterExactOutgoingPieces`, such that the
following holds for all small `ε`, uniformly in `J`, in the number of charts and in all other
parameters. The pieces give one function `ref` which satisfies `OuterExactComparison .outgoing` with
the constant `C`, the time matrix at least `μ t`, and residual `ε ^ N₂`, and which differs from
every solution over the support of its cutoff by at most `ε ^ A` in the words through order `M + 2`.
It is assumed that `C₀, Λ ≥ 0`, `|α| ≤ ε ^ N`, `|ε² ℓ| ≤ 1`, `ε⁻¹ ≤ J`, `ε² ≤ a'`, `2 ε² ≤ a`, `2 ε
≤ b - a`, `b ≤ 3 / 2` and `s₀ ≤ a / 2`. -/
theorem eventually_exists_outerExact_outgoing_reference {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (Ω : Angles) (M q : ℕ) {C₀ Cc Cr μ Λ : ℝ}
    (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 8) (hμ₀ : 0 ≤ μ) (hCr : 1 ≤ Cr) :
    ∃ C > (0 : ℝ), ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ N₂ A : ℕ, ∃ H N A₀ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (_ : 0 < ε) {κ : Type} [Fintype κ] {k : ℕ} {α ℓ c₀ J R a' b' a b s₀ Γ R₀ : ℝ} {height : Phys → ℝ}
        {cen : κ → UnitSphere} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ}
        {Gs : Phys → ℝ} {Gc : κ → Phys → ℝ},
      |α| ≤ ε ^ N → |ε ^ 2 * ℓ| ≤ 1 → ε⁻¹ ≤ J → ε ^ 2 ≤ a' → 2 * ε ^ 2 ≤ a → 2 * ε ≤ b - a → b ≤ 3 / 2 →
      s₀ ≤ a / 2 →
      OuterExactOutgoingPieces pole ρ M q p H N A₀ k C₀ Cc Cr μ Λ ε α ℓ c₀ J R a' b' a b s₀ Γ R₀ Ω height cen
        D Ri Gi V P Gs Gc →
      ∃ ref : Phys → ℝ,
        OuterExactComparison .outgoing M C (fun t ↦ μ * t) (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) ε (p + 1)
          (ε ^ N₂) ε α (ε ^ 2 * ℓ) J Ω height ref a b (μ * a) s₀ Cr pole ρ ∧
        (∀ y ∈ outerExactSlowSet (ε * J) R cen, ∀ t ∈ Icc a b, ∀ (θ : Angles) (v : List MixedLetter),
          v.length ≤ M + 2 → ‖dampingAmbientWord J (fun x ↦ ref x - Gs x) v
            (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ ε ^ A) ∧
        ∀ (k : κ) (y : UnitSphere), (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen (some k)) →
          ∀ t ∈ Icc a b, ∀ (θ : Angles) (v : List MixedLetter), v.length ≤ M + 2 →
            ‖dampingAmbientWord J (fun x ↦ ref x - Gc k x) v
              (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ ε ^ A := by
  obtain ⟨p₁, hslow⟩ := eventually_exists_outerExact_slow_reference hnet Ω M q
  obtain ⟨Cs, hCs, hslow⟩ := hslow C₀ hC₀
  let C := 1 + Cs + |Cc|
  have hC : 0 < C := by positivity
  refine ⟨2 * C, by positivity, ?_⟩
  refine ⟨p₁ + (3 + q * M), fun p hp N₂ A ↦ ?_⟩
  obtain ⟨H, A₀, hout⟩ := eventually_outerExactComparison_outgoing hnet M N₂ q A hC hΛ (norm_nonneg Ω) p (by omega)
  obtain ⟨N, hslow⟩ := hslow p (by omega) H
  refine ⟨H, N, A₀, ?_⟩
  filter_upwards [hout, hslow, Ioo_mem_nhdsGT zero_lt_one] with ε hout hslow hε₁
  intro hε κ _ k α ℓ c₀ J R a' b' a b s₀ Γ R₀ height cen D Ri Gi V P Gs Gc hα hL hJ ha' ha hab hb hs₀ S
  have hε' : ε ≤ 1 := hε₁.2.le
  obtain ⟨f₀, hf₀, hf₀p, hclose₀, hpb₀⟩ := hslow hε (K := outerExactSlowSet (ε * J) R cen) hα hL hJ ha' ha hb hs₀
    S.slow S.slow_bounds S.slow_order S.slow_open S.slow_set S.slow_one S.height_smooth S.height_periodic
    S.height_rate S.slow_time (S.slow_smooth.of_le (by exact_mod_cast Nat.le_succ (M + 3))) S.slow_periodic
    S.slow_angles S.slow_eq S.slow_word S.flat (ε ^ A₀) (pow_pos hε A₀)
  let G : Option κ → Phys → ℝ := fun o ↦ o.elim Gs Gc
  let f : Option κ → Phys → ℝ := fun o ↦ o.elim f₀ Gc
  have hrpow {x : ℝ} (hx : x ≤ p) : ε ^ p ≤ ε ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε' hx
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have hlam₀ : 0 ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε.le _
  have htau₀ : 0 ≤ ε ^ (9 / 4 : ℝ) := Real.rpow_nonneg hε.le _
  have hCsC : Cs ≤ C := by
    simp only [C]
    linarith only [abs_nonneg Cc]
  have hCcC : Cc ≤ C := by
    simp only [C]
    linarith only [le_abs_self Cc, hCs]
  obtain ⟨hcomp, hnear⟩ := hout hε (α := α) (L := ε ^ 2 * ℓ) (J := J) (R := R) (a := a) (b := b) (c := μ * a)
    (s₀ := s₀) (Ctr := Cr) (lam := ε ^ (1 / 2 : ℝ)) (tau := ε ^ (9 / 4 : ℝ)) (w := ε) (m₀ := fun t ↦ μ * t)
    (Ω := Ω) (height := height) (cen := cen) (G := G) (f := f) S.disk_ge S.disk_le le_rfl
    (by linarith only [ha, sq_nonneg ε]) hab hb S.separated S.height_smooth S.height_periodic S.height_rate
    S.height_word (hrpow (by linarith only [hp3])) (Real.rpow_le_one hε.le hε' (by norm_num))
    (hrpow (by linarith only [hp3])) (Real.rpow_le_one hε.le hε' (by norm_num))
    ((pow_le_pow_of_le_one hε.le hε' (by omega : 1 ≤ p)).trans_eq (pow_one ε)) hε'
    (fun t ht ↦ mul_le_mul_of_nonneg_left ht.1 hμ₀)
    (fun o ↦ by
      cases o with
      | none => exact S.slow_smooth
      | some k => exact (S.chart_smooth k).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun o ↦ by
      cases o with
      | none => exact S.slow_periodic
      | some k => exact S.chart_periodic k)
    (fun o ↦ by
      cases o with
      | none => exact hf₀
      | some k => exact S.chart_smooth k)
    (fun o ↦ by
      cases o with
      | none => exact hf₀p
      | some k => exact S.chart_periodic k)
    S.overlap
    (fun o y hy t ht θ v hv ↦ by
      cases o with
      | none => exact hclose₀ t ht θ y hy v (by omega)
      | some k =>
        have h0 (w : List MixedLetter) : dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) w = fun _ ↦ 0 := by
          induction w with
          | nil => rfl
          | cons j w ih => funext z; simp [dampingAmbientWord, ih]
        have hz : (fun x ↦ f (some k) x - G (some k) x) = fun _ ↦ 0 := funext fun x ↦ sub_self _
        rw [hz, h0, norm_zero]
        positivity)
    (fun i o t ht θ y hy ↦ by
      cases o with
      | none =>
        have ht₀ : 0 ≤ t := by linarith only [ht.1, ha, sq_nonneg ε]
        exact (hpb₀ i t ht θ y hy).outerExact_mono_const hCsC
          (by linarith only [mul_le_mul_of_nonneg_right hμ ht₀]) hCr hlam₀ htau₀
      | some k => exact (S.chart_bounds i k t ht θ y hy).outerExact_mono_const hCcC le_rfl le_rfl hlam₀ htau₀)
  exact ⟨outerExactJoin (outerExactPartition (ε * J) R cen) f, hcomp,
    fun y hy t ht θ v hv ↦ hnear none y hy t ht θ v hv, fun k y hy t ht θ v hv ↦ hnear (some k) y hy t ht θ v hv⟩

end NLW
