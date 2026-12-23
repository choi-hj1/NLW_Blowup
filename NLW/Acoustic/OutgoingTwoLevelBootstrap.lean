module

public import NLW.Acoustic.FinitePhysicalEnergyGronwall
public import NLW.Acoustic.FinitePhysicalCommutedWeighted

/-! # Two-level outgoing continuation

The zero-time-letter and positive-time-letter estimates use the same logarithmic
allowance after normalization, but have different physical energy scales.
-/

public section

namespace NLW

open Filter Set

/-- The initial section and the logarithmic time variable of Section 4.4. -/
@[expose] noncomputable def outgoingBootstrapLog (ε R₀ t : ℝ) : ℝ :=
  1 + Real.log (t / (ε ^ 2 * R₀))

/-- The common allowance for the normalized quantities `X` and `Y`. -/
@[expose] noncomputable def outgoingBootstrapCap (j : ℕ) (ε R₀ t : ℝ) : ℝ :=
  R₀ ^ (1 / 8 : ℝ) * outgoingBootstrapLog ε R₀ t ^ (2 * (j + 3) ^ 2)

private theorem lt_of_prefix_le {ι : Type*} [Finite ι] {a b : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (ha : ∀ i, f i a < 0)
    (hstep : ∀ t ∈ Ioc a b, (∀ s ∈ Icc a t, ∀ i, f i s ≤ 0) → ∀ i, f i t < 0) :
    ∀ t ∈ Icc a b, ∀ i, f i t < 0 := by
  intro t ht i
  by_contra! hbad
  let bad := ⋃ k, Icc a b ∩ f k ⁻¹' Ici 0
  have hcl : IsClosed bad := isClosed_iUnion_of_finite fun k =>
    (hf k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : bad.Nonempty := ⟨t, mem_iUnion.mpr ⟨i, ht, hbad⟩⟩
  have hbdd : BddBelow bad := ⟨a, fun _ hs => (mem_iUnion.mp hs).choose_spec.1.1⟩
  let r := sInf bad
  obtain ⟨k, hr, hk⟩ := mem_iUnion.mp (hcl.csInf_mem hne hbdd)
  have har : a < r := hr.1.lt_of_ne (fun he => (ha k).not_ge (he ▸ hk))
  have hbefore (s : ℝ) (hs : s ∈ Ico a r) (i : ι) : f i s < 0 := by
    by_contra! hge
    exact hs.2.not_ge (csInf_le hbdd (mem_iUnion.mpr ⟨i, ⟨hs.1, hs.2.le.trans hr.2⟩, hge⟩))
  have hre (i : ι) : f i r ≤ 0 := by
    have hcr := (hf i r hr).mono (show Ico a r ⊆ Icc a b from
      fun _ hs => ⟨hs.1, hs.2.le.trans hr.2⟩)
    exact hcr.closure_le (by rw [closure_Ico har.ne]; exact ⟨har.le, le_rfl⟩)
      continuousWithinAt_const (fun s hs => (hbefore s hs i).le)
  exact hk.not_gt (hstep r ⟨har, hr.2⟩ (fun s hs i =>
    hs.2.eq_or_lt.elim (fun h => h ▸ hre i) (fun h => (hbefore s ⟨hs.1, h⟩ i).le)) k)

/-- Section 4.4, (4.26): both classes must satisfy the bootstrap on the same prefix before either
can be improved. Continuity is required of the normalized observables, not of any of their
derivatives. -/
theorem outgoing_twoLevel_continuity {ι κ : Type*} [Finite ι] [Finite κ]
    (j : ℕ) {ε R₀ b : ℝ} (hε : 0 < ε) (hR : 1 ≤ R₀)
    (X : ι → ℝ → ℝ) (Y : κ → ℝ → ℝ) :
    let a := ε ^ 2 * R₀
    let cap := outgoingBootstrapCap j ε R₀
    (∀ i, ContinuousOn (X i) (Icc a b)) → (∀ k, ContinuousOn (Y k) (Icc a b)) →
    (∀ i, X i a < cap a) → (∀ k, Y k a < cap a) →
    (∀ t ∈ Ioc a b, (∀ s ∈ Icc a t, (∀ i, X i s ≤ cap s) ∧ (∀ k, Y k s ≤ cap s)) →
      (∀ i, X i t < cap t) ∧ (∀ k, Y k t < cap t)) →
    ∀ t ∈ Icc a b, (∀ i, X i t < cap t) ∧ (∀ k, Y k t < cap t) := by
  intro a cap hX hY hx hy hstep
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have hc : ContinuousOn cap (Icc a b) := by
    have hd : ContinuousOn (fun t : ℝ => Real.log (t / a)) (Icc a b) :=
      (continuousOn_id.div_const a).log (fun t ht => (div_pos (ha.trans_le ht.1) ha).ne')
    exact (continuousOn_const.add hd).pow _ |>.const_mul _
  let f : ι ⊕ κ → ℝ → ℝ := Sum.elim (fun i t => X i t - cap t) (fun k t => Y k t - cap t)
  have hcf (i : ι ⊕ κ) : ContinuousOn (f i) (Icc a b) := by
    cases i with
    | inl i => exact (hX i).sub hc
    | inr i => exact (hY i).sub hc
  have hfa (i : ι ⊕ κ) : f i a < 0 := by
    cases i with
    | inl i => exact sub_neg.mpr (hx i)
    | inr i => exact sub_neg.mpr (hy i)
  have h := lt_of_prefix_le hcf hfa (fun t ht hp => by
    obtain ⟨h₁, h₂⟩ := hstep t ht (fun s hs =>
      ⟨fun i => sub_nonpos.mp (hp s hs (.inl i)), fun k => sub_nonpos.mp (hp s hs (.inr k))⟩)
    intro i
    cases i with
    | inl i => exact sub_neg.mpr (h₁ i)
    | inr i => exact sub_neg.mpr (h₂ i))
  exact fun t ht => ⟨fun i => sub_neg.mp (h t ht (.inl i)), fun k => sub_neg.mp (h t ht (.inr k))⟩

private theorem log_add_one_pow_le_rpow (n : ℕ) {r θ : ℝ} (hr : 1 ≤ r) (hθ : 0 < θ) :
    (1 + Real.log r) ^ n ≤ ((n.factorial : ℝ) / θ ^ n * Real.exp θ) * r ^ θ := by
  have hr₀ := zero_lt_one.trans_le hr
  have hx : 0 ≤ θ * (1 + Real.log r) := mul_nonneg hθ.le (by linarith [Real.log_nonneg hr])
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ hx n)
  rw [mul_pow, mul_add, mul_one, Real.exp_add, mul_comm θ _, ← Real.rpow_def_of_pos hr₀] at h
  calc
    _ ≤ (Real.exp θ * r ^ θ * n.factorial) / θ ^ n :=
      (le_div_iff₀ (pow_pos hθ n)).mpr (by simpa only [mul_comm (θ ^ n)] using h)
    _ = _ := by ring

/-- Section 4.4: any fixed logarithmic allowance also implies a power-weighted bound, with
arbitrarily small positive exponent in `t / s₀`. This power is not the paper's bootstrap weight in
time. -/
theorem outgoingBootstrapCap_le_rpow (j : ℕ) {ε R₀ t θ : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t) (hθ : 0 < θ) :
    let D := 2 * (j + 3) ^ 2
    outgoingBootstrapCap j ε R₀ t ≤
      R₀ ^ (1 / 8 : ℝ) * ((D.factorial : ℝ) / θ ^ D * Real.exp θ) *
        (t / (ε ^ 2 * R₀)) ^ θ := by
  intro D
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_add_one_pow_le_rpow D ((one_le_div ha).mpr ht) hθ)
    (Real.rpow_nonneg (zero_le_one.trans hR) _)

/-- A common upper bound for the vanishing product remainders in the
normalized inequalities. Bounded remainders (including `M²/√R₀ ≤ 1`) may
instead be included in the leading constants. -/
@[expose] noncomputable def outgoingBootstrapRemainder (j : ℕ) (C ε R₀ t : ℝ) : ℝ :=
  C * (ε ^ 2 * (R₀ ^ (1 / 8 : ℝ)) ^ 2 *
    outgoingBootstrapLog ε R₀ t ^ (2 * (2 * (j + 3) ^ 2) + 1))

private theorem outgoing_log_prefactor_threshold (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Rmin ≥ (1 : ℝ), ∀ R ≥ Rmin,
      C * (1 + Real.log R) ^ n ≤ (R ^ (1 / 8 : ℝ)) / 4 := by
  let θ : ℝ := 1 / 16
  let K := (n.factorial : ℝ) / θ ^ n * Real.exp θ
  have hθ : 0 < θ := by norm_num [θ]
  have htend := tendsto_rpow_atTop hθ
  obtain ⟨A, hA⟩ := eventually_atTop.mp (htend.eventually (eventually_ge_atTop (4 * (C * K))))
  refine ⟨max 1 A, le_max_left .., fun R hR => ?_⟩
  have h1 := (le_max_left 1 A).trans hR
  have hpos := zero_lt_one.trans_le h1
  calc
    _ ≤ C * (K * R ^ θ) := mul_le_mul_of_nonneg_left (log_add_one_pow_le_rpow n h1 hθ) hC
    _ = (4 * (C * K)) * R ^ θ / 4 := by ring
    _ ≤ (R ^ θ * R ^ θ) / 4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA R ((le_max_right 1 A).trans hR)) (Real.rpow_nonneg hpos.le _))
      (by norm_num)
    _ = _ := by rw [← Real.rpow_add hpos]; congr 2; norm_num [θ]

/-- Section 4.4, (4.32) and the higher-radial estimate: the post-induction budgets improve the
common allowance, uniformly on all prefixes of the slab. The smallness threshold is chosen before
the terminal time. -/
theorem outgoing_twoLevel_budget_threshold (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Rmin ≥ (1 : ℝ), ∃ εmax > (0 : ℝ),
      ∀ {R₀ ε t : ℝ}, Rmin ≤ R₀ → 0 < ε → ε < εmax →
        ε ^ 2 * R₀ ≤ t → t ≤ 3 / 2 →
      ∀ {n d : ℕ}, n ≤ j + 2 → d ≤ 2 * (j + 3) ^ 2 →
        C * (1 + Real.log R₀) ^ n * outgoingBootstrapLog ε R₀ t ^ d +
          outgoingBootstrapRemainder j C ε R₀ t < outgoingBootstrapCap j ε R₀ t := by
  let D := 2 * (j + 3) ^ 2
  let N := 2 * D + 1
  let K : ℝ := Real.exp (1 / 2) * 2 ^ N * N.factorial
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let A := 2 * C * K
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨Rmin, hRmin, hRsmall⟩ := outgoing_log_prefactor_threshold (j + 2) C hC
  refine ⟨Rmin, hRmin, 1 / (4 * (1 + A)), by positivity, ?_⟩
  intro R ε t hR hε hsmall ht ht' n d hn hd
  have hR1 := hRmin.trans hR
  have hRpos := zero_lt_one.trans_le hR1
  have ha : 0 < ε ^ 2 * R := mul_pos (sq_pos_of_pos hε) hRpos
  have htpos := ha.trans_le ht
  let L := outgoingBootstrapLog ε R t
  let M := R ^ (1 / 8 : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr ht))
  have hM : 0 < M := Real.rpow_pos_of_pos hRpos _
  have hMr : M ≤ √R := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hbase : C * (1 + Real.log R) ^ n * L ^ d ≤ (M / 4) * L ^ D :=
    mul_le_mul ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_nonneg hR1)) hn) hC).trans (hRsmall R hR))
      (pow_le_pow_right₀ hL hd) (pow_nonneg (zero_le_one.trans hL) _) (by positivity)
  have hbound : ε * L ^ N ≤ K * √t / √R := by
    have h := outgoing_high_bootstrap_log_bound N hε hRpos rfl ht
    change ε * L ^ N / √t ≤ K / √R at h
    exact ((div_le_iff₀ (Real.sqrt_pos.2 htpos)).mp h).trans_eq (by ring)
  have hroot : √t ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, ht'.trans (by norm_num)⟩)
  have haux : M * (ε * L ^ N) ≤ 2 * K := calc
    _ ≤ √R * (K * √t / √R) := mul_le_mul hMr hbound (by positivity) (Real.sqrt_nonneg _)
    _ = K * √t := by field_simp [(Real.sqrt_pos.2 hRpos).ne']
    _ ≤ 2 * K := by simpa only [mul_comm 2 K] using mul_le_mul_of_nonneg_left hroot hK
  have heA : ε * A < 1 / 4 := by
    have h₁ := (lt_div_iff₀ (show 0 < 4 * (1 + A) by positivity)).mp hsmall
    nlinarith only [h₁, hε]
  have herr : outgoingBootstrapRemainder j C ε R t < M / 4 := calc
    _ = M * (C * ε * (M * (ε * L ^ N))) := by unfold outgoingBootstrapRemainder; ring
    _ ≤ M * (ε * A) := by
      rw [show ε * A = C * ε * (2 * K) by dsimp only [A]; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haux (by positivity)) hM.le
    _ < _ := by simpa only [← mul_div_assoc, mul_one] using mul_lt_mul_of_pos_left heA hM
  have hpow : 1 ≤ L ^ D := one_le_pow₀ hL
  have herr' := herr.trans_le (le_mul_of_one_le_right (by positivity : 0 ≤ M / 4) hpow)
  change _ < M * L ^ D
  linarith only [hbase, herr', mul_pos hM (pow_pos (zero_lt_one.trans_le hL) D)]

/-- Section 4.4, (4.23): the apparent logarithmic growth in the first scaled-time estimate costs no
loss in the uniform bound for the unscaled velocity derivative. -/
theorem outgoingBootstrapCap_scaled_time_le (j : ℕ) {ε R₀ t : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t) :
    let D := 2 * (j + 3) ^ 2
    ε * outgoingBootstrapCap j ε R₀ t / √t ≤
      (Real.exp (1 / 2) * 2 ^ D * (D.factorial : ℝ)) * R₀ ^ (-(3 / 8) : ℝ) := by
  intro D
  have hRpos := zero_lt_one.trans_le hR
  have h := outgoing_high_bootstrap_log_bound D hε hRpos rfl ht
  calc
    _ = R₀ ^ (1 / 8 : ℝ) * (ε * (1 + Real.log (t / (ε ^ 2 * R₀))) ^ D / √t) := by
      unfold outgoingBootstrapCap outgoingBootstrapLog
      dsimp only [D]
      ring
    _ ≤ R₀ ^ (1 / 8 : ℝ) * _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hRpos.le _)
    _ = _ := by
      let K : ℝ := Real.exp (1 / 2) * 2 ^ D * (D.factorial : ℝ)
      change R₀ ^ (1 / 8 : ℝ) * (K / √R₀) = K * R₀ ^ (-(3 / 8) : ℝ)
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv (a := K), ← Real.rpow_neg hRpos.le,
        mul_left_comm, ← Real.rpow_add hRpos]
      congr 1
      norm_num

open MeasureTheory
open scoped ContDiff Matrix

local notation "SpaceSection" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "WordL2" => L2Array (Fin 6) outerTransverseMeasure

/-- Section 4.4, continuation of the outgoing solution to `3/2`. This conditional finite-system
version separates the prefix energy inequalities from the spatial comparison needed by the *global*
word-norm continuation theorem. The indices may collect spatial orders in `X` and pairs of positive
time and spatial orders in `Y`. The given energy observables are normalized as in (4.25); no bound
on the competing evolution at its top word order is prescribed. -/
theorem exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Rmin ≥ (1 : ℝ), ∃ εmax > (0 : ℝ),
    ∀ {R₀ ε : ℝ}, Rmin ≤ R₀ → (hε : 0 < ε) → ε < εmax →
    let a := ε ^ 2 * R₀
    let D : ℝ := 3 / 2
    let cap := outgoingBootstrapCap j ε R₀
    ∀ (_haD : a < D) (m : ℕ) (_hm : 12 ≤ m) (α ℓ δ γ : ℝ) {J : ℝ}
      (Ω : ℝ × ℝ) (_hJ : 4 ≤ J)
      (B : ℝ → C(SpaceSection, FiniteAcousticBackground))
      (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (_hF : ContDiff ℝ ∞ F)
      (_hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
      (g : C(SpaceSection, Vec)) {Q : ℝ}
      (_hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
      {c Kword : ℝ} (_hc : 0 < c) (_hKword : 0 ≤ Kword)
      {K : Set FiniteAcousticPoint} (_hK : IsCompact K)
      (_hKU : K ⊆ finiteAcousticPointDomain .outgoing ε α ℓ γ)
      (_hInitial : ∀ x, (B a x, g x) ∈ K)
      (_hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ p).1 *ᵥ z)),
    let L := Kword * ((Fintype.card ι : ℝ) + (Fintype.card κ : ℝ)) * cap D
    (∀ t ∈ Icc a D, ∀ (x : SpaceSection) (u : Vec),
      ‖u‖ ≤ (536 * √(4 * Real.pi * J ^ 2)) * L → (B t x, u) ∈ K) →
    (∀ b : ℝ, a < b → b ≤ D →
      ∀ (G : List Letter → ℝ → C(SpaceSection, Vec)) (V : ℝ → C(SpaceSection, Vec)),
      FiniteAcousticLocalEvolution .outgoing hε.ne' α ℓ δ γ J Ω B a b (c / 4) (m - 5) g G V →
      ∀ (d : ℝ → List Letter → WordL2),
        (∀ t ∈ Icc a b, ∀ w, w.length ≤ m →
          HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (d t w)) →
        ∃ (X : ι → ℝ → ℝ) (Y : κ → ℝ → ℝ),
          (∀ i, ContinuousOn (X i) (Icc a b)) ∧ (∀ k, ContinuousOn (Y k) (Icc a b)) ∧
          (∀ i, X i a < cap a) ∧ (∀ k, Y k a < cap a) ∧
          (∀ t ∈ Ioc a b,
            (∀ s ∈ Icc a t, (∀ i, X i s ≤ cap s) ∧ (∀ k, Y k s ≤ cap s)) →
            (∀ i, X i t ≤ C * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) +
              outgoingBootstrapRemainder j C ε R₀ t) ∧
            (∀ k, Y k t ≤ C * (1 + Real.log R₀) ^ (j + 2) *
                outgoingBootstrapLog ε R₀ t ^ ((j + 1) ^ 2) + outgoingBootstrapRemainder j C ε R₀ t)) ∧
          (∀ t ∈ Icc a b, √(∑ w ∈ graphWordsThrough Letter (m - 1), ‖d t w‖ ^ 2) ≤
            Kword * ((∑ i, X i t) + ∑ k, Y k t))) →
    ∃ R : ℝ, ∃ (G : List Letter → ℝ → C(SpaceSection, Vec)) (V : ℝ → C(SpaceSection, Vec)),
      FiniteAcousticLocalEvolution .outgoing hε.ne' α ℓ δ γ J Ω B a D c (m - 5) g G V ∧
      ∀ t ∈ Icc a D, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R ∧
        ∀ x, (B t x, G [] t x) ∈ K := by
  classical
  obtain ⟨Rmin, hRmin, εmax, hεmax, hsmall⟩ := outgoing_twoLevel_budget_threshold j C hC
  refine ⟨Rmin, hRmin, εmax, hεmax, ?_⟩
  intro R₀ ε hR hε hεs a D cap haD m hm α ℓ δ γ J Ω hJ B F hF hB g Q hg c Kword hc hKw K hK hKU hi hM L hTube hEst
  have hR1 := hRmin.trans hR
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR1)
  have hlog (t : ℝ) (ht : a ≤ t) : 1 ≤ outgoingBootstrapLog ε R₀ t :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr ht))
  have hcap (s : ℝ) (hs : s ∈ Icc a D) : cap s ≤ cap D := by
    have hlog' := Real.log_le_log (div_pos (ha.trans_le hs.1) ha)
      (div_le_div_of_nonneg_right hs.2 ha.le)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hlog s hs.1))
      (add_le_add_right hlog' 1) _) (Real.rpow_nonneg (zero_le_one.trans hR1) _)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (mul_nonneg
    (Real.rpow_nonneg (zero_le_one.trans hR1) _) (pow_nonneg (zero_le_one.trans (hlog D haD.le)) _))
  apply exists_finiteAcousticNonlinearEvolution_of_lowerWordBound m hm .outgoing hε.ne'
    α ℓ δ γ Ω hJ B F hF hB haD g hg hc hL hK hKU hi hM
  intro b hab hbD G V he hwords
  obtain ⟨S, hS⟩ := hwords
  let d (t : ℝ) : List Letter → WordL2 := if ht : t ∈ Icc a b then (hS t ht).choose else 0
  have hd (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length ≤ m) :
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (d t w) := by
    unfold d
    rw [dite_eq_left ht]
    exact (hS t ht).choose_spec.1 w hw
  obtain ⟨X, Y, hX, hY, hx, hy, hprefix, hcompare⟩ := hEst b hab hbD G V he d hd
  have hlowExp : j + 1 ≤ 2 * (j + 3) ^ 2 := by nlinarith
  have hhighExp : (j + 1) ^ 2 ≤ 2 * (j + 3) ^ 2 := by nlinarith
  have hXY := outgoing_twoLevel_continuity j hε hR1 X Y hX hY hx hy (fun t ht hp => by
    obtain ⟨h₁, h₂⟩ := hprefix t ht hp
    have htD := ht.2.trans hbD
    have hlow := hsmall hR hε hεs ht.1.le htD (n := 1) (by omega) hlowExp
    have hhigh := hsmall hR hε hεs ht.1.le htD (n := j + 2) le_rfl hhighExp
    exact ⟨fun i => (h₁ i).trans_lt (by rwa [pow_one] at hlow), fun k => (h₂ k).trans_lt hhigh⟩)
  intro t ht
  have htD : t ∈ Icc a D := ⟨ht.1, ht.2.trans hbD⟩
  obtain ⟨hx', hy'⟩ := hXY t ht
  have hsX : (∑ i, X i t) ≤ (Fintype.card ι : ℝ) * cap D := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hx' i).le.trans (hcap t htD)))
  have hsY : (∑ k, Y k t) ≤ (Fintype.card κ : ℝ) * cap D := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun k _ => (hy' k).le.trans (hcap t htD)))
  have hnorm : FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L :=
    ⟨d t, fun w hw => hd t ht w (hw.trans (Nat.sub_le _ _)),
      (hcompare t ht).trans ((mul_le_mul_of_nonneg_left (add_le_add hsX hsY) hKw).trans_eq
        (by dsimp only [L]; ring))⟩
  have hem := he.norm_word_le_of_finiteAcousticWordBound ht []
    (by simp; omega) (by simp; omega) hnorm hJ
  exact ⟨fun x => hTube t htD x (G [] t x) (((G [] t).norm_coe_le_norm x).trans hem), hnorm⟩

end NLW
