import LargeCharacteristic.LocalInvariant.RootIdeal
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.LocalInvariant.GaugeCentre
import LargeCharacteristic.Invariant.Transport
import LargeCharacteristic.CentreFacts

noncomputable section

namespace LargeCharacteristic

open IsLocalRing Polynomial
open scoped TensorProduct

namespace LocalInvariant

section Plus

variable {σ k : Type*} [Fintype σ] [Field k]

theorem admissibleFacts_ideal_eq_plusIdeal (C : Centre σ k) {a : ℝ} (ha : 0 < a)
    (hle : ∀ s, 0 < C.w s → a ≤ C.w s) : C.ideal a = C.plusIdeal := by
  classical
  apply le_antisymm
  · rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨s, hs, hws⟩ : ∃ s, b s ≠ 0 ∧ 0 < C.w s := by
      by_contra hno
      have h0 : exponentWeight C.w b = 0 := by
        unfold exponentWeight
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hbs : b s = 0
        · simp [hbs]
        · have hw : C.w s = 0 :=
            le_antisymm (not_lt.1 fun h : 0 < C.w s => hno ⟨s, hbs, h⟩) (C.nonneg s)
          simp [hw]
      linarith
    unfold familyMonomial
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (show C.Y s ∈ C.plusIdeal from Ideal.subset_span ⟨s, hws, rfl⟩) _ (Nat.pos_of_ne_zero hs))
  · rw [Centre.plusIdeal, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact C.ideal_antitone (hle s hs) (C.Y_mem_ideal s)

theorem admissibleFacts_exists_small (w : σ → ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ s, 0 < w s → a ≤ w s := by
  classical
  let S : Finset ℝ := insert 1 ((Finset.univ.filter fun s => 0 < w s).image w)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, ?_, S.min'_le _ (Finset.mem_insert_self _ _), fun s hs =>
    S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [hs])))⟩
  obtain ⟨y, hy, hyeq⟩ : ∃ y ∈ S, S.min' hS = y := ⟨_, S.min'_mem hS, rfl⟩
  rw [hyeq]
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact one_pos
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hs).2

theorem admissibleFacts_pow_mem (C : Centre σ k) (s : σ) (N : ℕ) :
    C.Y s ^ N ∈ C.ideal (N * C.w s) := by
  induction N with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]
    exact Submodule.mem_top
  | succ N ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul ih (C.Y_mem_ideal s))

open Classical in

private def admTruncFun (S : Set σ) (g : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun b => if ∀ s ∈ S, b s = 0 then MvPowerSeries.coeff b g else 0

open Classical in
private theorem admTruncFun_coeff (S : Set σ) (g : MvPowerSeries σ k) (b : σ →₀ ℕ) :
    MvPowerSeries.coeff b (admTruncFun S g) =
      if ∀ s ∈ S, b s = 0 then MvPowerSeries.coeff b g else 0 :=
  rfl

private theorem admTruncFun_mul (S : Set σ) (g h : MvPowerSeries σ k) :
    admTruncFun S (g * h) = admTruncFun S g * admTruncFun S h := by
  classical
  ext b
  rw [admTruncFun_coeff, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  have hsplit : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal b, ((∀ s ∈ S, b s = 0) ↔
      (∀ s ∈ S, p.1 s = 0) ∧ ∀ s ∈ S, p.2 s = 0) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    subst hp
    constructor
    · intro h
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;>
      · have := h s hs
        rw [Finsupp.add_apply] at this
        omega
    · rintro ⟨h1, h2⟩ s hs
      rw [Finsupp.add_apply, h1 s hs, h2 s hs]
  split_ifs with hb
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := (hsplit p hp).1 hb
    rw [admTruncFun_coeff, admTruncFun_coeff, if_pos h1, if_pos h2]
  · refine (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [admTruncFun_coeff, admTruncFun_coeff]
    by_cases h1 : ∀ s ∈ S, p.1 s = 0
    · by_cases h2 : ∀ s ∈ S, p.2 s = 0
      · exact absurd ((hsplit p hp).2 ⟨h1, h2⟩) hb
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private theorem admTruncFun_one (S : Set σ) : admTruncFun S (1 : MvPowerSeries σ k) = 1 := by
  classical
  ext b
  rw [admTruncFun_coeff, MvPowerSeries.coeff_one]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [if_neg hb]
    split_ifs <;> rfl

private theorem admTruncFun_zero (S : Set σ) : admTruncFun S (0 : MvPowerSeries σ k) = 0 := by
  ext b
  rw [admTruncFun_coeff, map_zero]
  split_ifs <;> rfl

private theorem admTruncFun_add (S : Set σ) (g h : MvPowerSeries σ k) :
    admTruncFun S (g + h) = admTruncFun S g + admTruncFun S h := by
  ext b
  rw [map_add, admTruncFun_coeff, admTruncFun_coeff, admTruncFun_coeff, map_add]
  split_ifs <;> simp

private def admTrunc (S : Set σ) : MvPowerSeries σ k →+* MvPowerSeries σ k where
  toFun := admTruncFun S
  map_one' := admTruncFun_one S
  map_mul' := admTruncFun_mul S
  map_zero' := admTruncFun_zero S
  map_add' := admTruncFun_add S

theorem admissibleFacts_span_X_isPrime (S : Set σ) :
    (Ideal.span ((MvPowerSeries.X : σ → MvPowerSeries σ k) '' S)).IsPrime := by
  classical
  have : IsDomain (MvPowerSeries σ k) := NoZeroDivisors.to_isDomain _
  have hU : ∀ b c : σ →₀ ℕ, b ∈ {b : σ →₀ ℕ | ∃ s ∈ S, b s ≠ 0} → b ≤ c →
      c ∈ {b : σ →₀ ℕ | ∃ s ∈ S, b s ≠ 0} := by
    rintro b c ⟨s, hs, hb⟩ hbc
    exact ⟨s, hs, fun h => hb (by have := hbc s; omega)⟩
  have hspan : Ideal.span ((MvPowerSeries.X : σ → MvPowerSeries σ k) '' S) =
      Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k)) ''
        {b : σ →₀ ℕ | ∃ s ∈ S, b s ≠ 0}) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact Ideal.subset_span ⟨Finsupp.single s 1, ⟨s, hs, by simp⟩, (MvPowerSeries.X_def s).symm⟩
    · rw [Ideal.span_le]
      rintro _ ⟨b, ⟨s, hs, hbs⟩, rfl⟩
      have hle : Finsupp.single s 1 ≤ b := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hbs)
      have e : (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k) =
          MvPowerSeries.X s * MvPowerSeries.monomial (b - Finsupp.single s 1) 1 := by
        rw [MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
          add_tsub_cancel_of_le hle]
      show (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k) ∈ _
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, hs, rfl⟩)
  have hker : Ideal.span ((MvPowerSeries.X : σ → MvPowerSeries σ k) '' S) =
      RingHom.ker (admTrunc (k := k) S) := by
    ext g
    rw [hspan, centreIdeal_mem_span_monomial_iff hU, RingHom.mem_ker]
    constructor
    · intro h
      ext b
      show MvPowerSeries.coeff b (admTruncFun S g) = _
      rw [admTruncFun_coeff, map_zero]
      split_ifs with hb
      · by_contra hne
        obtain ⟨s, hs, h'⟩ := h b hne
        exact h' (hb s hs)
      · rfl
    · intro h b hne
      by_contra hno
      have hall : ∀ s ∈ S, b s = 0 := fun s hs => by
        by_contra h'
        exact hno ⟨s, hs, h'⟩
      have := congrArg (MvPowerSeries.coeff b) h
      change MvPowerSeries.coeff b (admTruncFun S g) = _ at this
      rw [admTruncFun_coeff, if_pos hall, map_zero] at this
      exact hne this
  rw [hker]
  exact RingHom.ker_isPrime _

end Plus

theorem admissibleFacts_isPrime_of_comap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (I : Ideal B) (hI : (I.comap f).IsPrime) (hsurj : ∀ b, ∃ a, b - f a ∈ I) : I.IsPrime := by
  refine ⟨fun htop => hI.ne_top ?_, fun {x y} hxy => ?_⟩
  · rw [htop, Ideal.comap_top]
  · obtain ⟨a, ha⟩ := hsurj x
    obtain ⟨b, hb⟩ := hsurj y
    have hab : f (a * b) ∈ I := by
      have e : f (a * b) = x * y - ((x - f a) * y + f a * (y - f b)) := by
        rw [map_mul]
        ring
      rw [e]
      exact I.sub_mem hxy (I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hb))
    rcases hI.mem_or_mem (show a * b ∈ I.comap f from hab) with h | h
    · left
      have := I.add_mem ha h
      rwa [sub_add_cancel] at this
    · right
      have := I.add_mem hb h
      rwa [sub_add_cancel] at this

section Ring

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleFacts_radical (F : WeightedProjection D) :
    (Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ).IsPrime ∧
      (F.ideal 1).radical = Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ := by
  obtain ⟨a, ha0, ha1, hle⟩ := admissibleFacts_exists_small F.w
  have hIa : F.centre.ideal a = F.centre.plusIdeal :=
    admissibleFacts_ideal_eq_plusIdeal F.centre ha0 hle
  have hρ : 0 < projectionRank D F.φ := F.isCharacteristicSystem.deg_eq ▸ F.system.deg_pos
  have hroot := rootIdeal_eq_sup F.isProjection F.surjective_eval F.isCharacteristicSystem
    F.admissible ha1
  simp only [Pi.zero_apply, map_zero, sub_zero] at hroot
  have hP : Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ =
      rootIdeal F.isProjection F.centre a := by
    rw [← hIa]
    exact hroot.symm
  have hprime : (Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ).IsPrime := by
    apply admissibleFacts_isPrime_of_comap F.φ
    · have hc : (Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ).comap F.φ =
          F.centre.plusIdeal := by
        ext h
        rw [Ideal.mem_comap, hP, rootIdeal_map_mem_iff F.isProjection hρ, hIa]
      rw [hc]
      exact admissibleFacts_span_X_isPrime _
    · intro d
      obtain ⟨h, hh⟩ := rootIdeal_exists_sub_mem F.surjective_eval 0 d
      simp only [Pi.zero_apply, map_zero, sub_zero] at hh
      exact ⟨h, Ideal.mem_sup_left hh⟩
  refine ⟨hprime, le_antisymm ?_ ?_⟩
  · rw [hprime.radical_le_iff]
    refine sup_le le_sup_left (le_trans (Ideal.map_mono ?_) le_sup_right)
    rw [← hIa]
    exact F.centre.ideal_antitone ha1
  · refine sup_le (le_trans le_sup_left (Ideal.le_radical)) ?_
    rw [Ideal.map_le_iff_le_comap, Centre.plusIdeal, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hs' : 0 < F.w s := hs
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / F.w s)
    refine ⟨N, ?_⟩
    rw [← map_pow]
    refine Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (F.centre.ideal_antitone ?_
      (admissibleFacts_pow_mem F.centre s N)))
    rw [div_le_iff₀ hs'] at hN
    exact hN

theorem admissibleFacts_admissible_one {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) {ι : Type*}
    {x : ι → D} {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι}
    (hf : IsCharacteristicSystem D φ x f) :
    ∃ c : ι → MvPowerSeries σ (ResidueField D),
      f.Admissible c (Centre.standard (fun _ => (1 : ℝ)) fun _ => zero_le_one) := by
  have hp := hφ.isProjection
  obtain ⟨N, hN⟩ := hφ.exists_reduction
  set C : Centre σ (ResidueField D) :=
    Centre.standard (fun _ => (1 : ℝ)) fun _ => zero_le_one with hC
  set J := projectionIdeal D φ with hJ
  have hJle : J ≤ rootIdeal hp C 1 := by
    rw [hJ, projectionIdeal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact rootIdeal_map_le hp C 1 (Ideal.mem_map_of_mem _ (C.Y_mem_ideal s))
  have hJpow : ∀ j : ℕ, J ^ j ≤ rootIdeal hp C j := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, Nat.cast_zero, rootIdeal_of_nonpos hp C le_rfl]
      exact le_top
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      exact (Ideal.mul_mono ih hJle).trans (rootIdeal_mul_le hp C _ _)
  have hmpow : ∀ j : ℕ, maximalIdeal D ^ (N + j) ≤ J ^ j := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact le_top
    | succ j ih =>
      calc maximalIdeal D ^ (N + (j + 1)) = maximalIdeal D ^ (N + 1) * maximalIdeal D ^ j := by
            rw [← pow_add]
            congr 1
            omega
        _ = J * maximalIdeal D ^ (N + j) := by
            rw [hN, mul_assoc, ← pow_add]
        _ ≤ J * J ^ j := Ideal.mul_mono_right ih
        _ = J ^ (j + 1) := by rw [pow_succ']
  have hm : ∀ d ∈ maximalIdeal D, d ∈ rootIdeal hp C 1 := by
    intro d hd g hg
    have h0 := rootIdeal_nonneg hp C g hg d
    have hmem : ∀ j : ℕ, ((j : ℝ) : WithTop ℝ) ≤ (N + j) • rootIdealValuation C (g d) := by
      intro j
      have := hJpow j (hmpow j (Ideal.pow_mem_pow hd _)) g hg
      rwa [map_pow, AddValuation.map_pow] at this
    generalize rootIdealValuation C (g d) = v at hmem h0 ⊢
    induction v using WithTop.recTopCoe with
    | top => exact le_top
    | coe r =>
      have hr0 : 0 ≤ r := by exact_mod_cast h0
      have hj : ∀ j : ℕ, (j : ℝ) ≤ (N + j : ℕ) * r := fun j => by
        have := hmem j
        rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at this
        exact this
      rw [WithTop.coe_le_coe]
      by_contra hlt
      rw [not_le] at hlt
      have h1r : 0 < 1 - r := by linarith
      obtain ⟨j, hj'⟩ := exists_nat_gt ((N : ℝ) / (1 - r))
      rw [div_lt_iff₀ h1r] at hj'
      have h1 := hj j
      push_cast at h1
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith [mul_nonneg hN0 h1r.le]
  refine ⟨fun i => MvPowerSeries.C (residue D (x i)),
    (rootIdeal_admissible_iff hp hf _ C).2 ⟨fun _ => le_rfl, fun i => hm _ ?_⟩⟩
  rw [← residue_eq_zero_iff, map_sub, hp.residue_apply_C, sub_self]

end Ring

section SeriesMax

variable {σ k : Type*} [Fintype σ] [Field k]

theorem admissibleFacts_maximalIdeal_eq :
    maximalIdeal (MvPowerSeries σ k) =
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ k)) := by
  let e := Fintype.equivFin σ
  let ρ : MvPowerSeries (Fin (Fintype.card σ)) k ≃ₐ[k] MvPowerSeries σ k :=
    MvPowerSeries.renameEquiv k e.symm
  apply le_antisymm
  · intro g hg
    have h1 : ρ.symm g ∈ maximalIdeal (MvPowerSeries (Fin (Fintype.card σ)) k) := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hg ⊢
      intro hu
      apply hg
      simpa using hu.map ρ
    rw [mvPowerSeries_maximalIdeal_eq] at h1
    have h2 := Ideal.mem_map_of_mem
      (ρ : MvPowerSeries (Fin (Fintype.card σ)) k →+* MvPowerSeries σ k) h1
    rw [Ideal.map_span] at h2
    have h3 : (ρ : MvPowerSeries (Fin (Fintype.card σ)) k →+* MvPowerSeries σ k) ''
        Set.range MvPowerSeries.X = Set.range (MvPowerSeries.X : σ → MvPowerSeries σ k) := by
      rw [← Set.range_comp]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, by simp [ρ]⟩
      · rintro ⟨s, rfl⟩
        exact ⟨e s, by simp [ρ]⟩
    rw [h3] at h2
    simpa using h2
  · rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, ← seriesMaximalIdeal_eq]
    exact X_mem_seriesMaximalIdeal s

theorem admissibleFacts_ideal_le_pow (C : Centre σ k) (hw : ∀ s, C.w s ≤ 1) (l : ℕ) :
    C.ideal l ≤ maximalIdeal (MvPowerSeries σ k) ^ l := by
  classical
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  have hmem : familyMonomial C.Y b ∈ maximalIdeal (MvPowerSeries σ k) ^ (∑ s, b s) := by
    unfold familyMonomial
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun s _ => Ideal.pow_mem_pow
      (seriesMaximalIdeal_eq (σ := σ) (k := k) ▸ C.isParameters.mem_maximalIdeal s) _
  refine Ideal.pow_le_pow_right ?_ hmem
  have : (l : ℝ) ≤ ((∑ s, b s : ℕ) : ℝ) := by
    refine hb.trans ?_
    unfold exponentWeight
    push_cast
    exact Finset.sum_le_sum fun s _ => by
      have h1 := hw s
      have h0 : (0 : ℝ) ≤ b s := Nat.cast_nonneg _
      nlinarith
  exact_mod_cast this

end SeriesMax

section Red

private theorem admRed_sup_pow {R : Type*} [CommRing R] {I J A B : Ideal R} {N μ : ℕ}
    (hμ : 1 ≤ μ) (hA : A ≤ I) (hB : B ≤ I) (hAN : A ^ (N + 1) ≤ J * I ^ N)
    (hBμ : B ^ μ ≤ J * I ^ (μ - 1)) : (A ⊔ B) ^ (N + μ) ≤ J * I ^ (N + μ - 1) := by
  have hpowA : ∀ i, N + 1 ≤ i → A ^ i ≤ J * I ^ (i - 1) := by
    intro i hi
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [pow_add]
    calc A ^ (N + 1) * A ^ t ≤ (J * I ^ N) * I ^ t := Ideal.mul_mono hAN (Ideal.pow_right_mono hA t)
      _ = J * I ^ (N + 1 + t - 1) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
  have hpowB : ∀ j, μ ≤ j → B ^ j ≤ J * I ^ (j - 1) := by
    intro j hj
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add]
    calc B ^ μ * B ^ t ≤ (J * I ^ (μ - 1)) * I ^ t := Ideal.mul_mono hBμ (Ideal.pow_right_mono hB t)
      _ = J * I ^ (μ + t - 1) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
  rw [← Submodule.add_eq_sup, add_pow]
  refine Finset.sum_induction _ (· ≤ J * I ^ (N + μ - 1)) (fun a b ha hb => ?_) bot_le ?_
  · rw [Submodule.add_eq_sup]
    exact sup_le ha hb
  · intro i hi
    have hi' : i ≤ N + μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine Ideal.mul_le_left.trans ?_
    by_cases h : N + 1 ≤ i
    · calc A ^ i * B ^ (N + μ - i) ≤ (J * I ^ (i - 1)) * I ^ (N + μ - i) :=
            Ideal.mul_mono (hpowA i h) (Ideal.pow_right_mono hB _)
        _ = J * I ^ (N + μ - 1) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            omega
    · calc A ^ i * B ^ (N + μ - i) ≤ I ^ i * (J * I ^ (N + μ - i - 1)) :=
            Ideal.mul_mono (Ideal.pow_right_mono hA _) (hpowB _ (by omega))
        _ = J * I ^ (N + μ - 1) := by
            rw [mul_left_comm, ← pow_add]
            congr 2
            omega

private theorem admRed_exists {R : Type*} [CommRing R] {I J : Ideal R} {ι : Type*}
    (s : Finset ι) (y : ι → R) {μ : ℕ} (hμ : 1 ≤ μ) (hJ : J ≤ I) (hy : ∀ i, y i ∈ I)
    (hyμ : ∀ i, y i ^ μ ∈ J * I ^ (μ - 1)) :
    ∃ N, (J ⊔ Ideal.span (y '' s)) ^ (N + 1) ≤ J * I ^ N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + μ - 1, ?_⟩
    have e : J ⊔ Ideal.span (y '' ↑(insert a s)) =
        (J ⊔ Ideal.span (y '' ↑s)) ⊔ Ideal.span {y a} := by
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert,
        sup_comm (Ideal.span {y a}), sup_assoc]
    rw [e, show N + μ - 1 + 1 = N + μ by omega]
    refine admRed_sup_pow hμ (sup_le hJ ?_) ?_ hN ?_
    · rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      exact hy i
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hy a
    · rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
      exact hyμ a

end Red

section Proj

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleFacts_isProjection_comp {σ τ : Type*}
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (α : MvPowerSeries τ (ResidueField D) ≃+* MvPowerSeries σ (ResidueField D))
    (hα : ∀ c, α (MvPowerSeries.C c) = MvPowerSeries.C c) :
    IsProjection D (φ.comp α.toRingHom) where
  injective := hφ.injective.comp α.injective
  isLocalHom := ⟨fun a ha => by
    have : IsLocalHom φ := hφ.isLocalHom
    have h1 : IsUnit (α a) := isUnit_of_map_unit φ _ ha
    simpa using h1.map α.symm⟩
  residue_apply_C := fun c => by
    show residue D (φ (α (MvPowerSeries.C c))) = c
    rw [hα]
    exact hφ.residue_apply_C c
  finite := hφ.finite.comp (RingHom.Finite.of_surjective _ α.surjective)

theorem admissibleFacts_isTorsionFreeVia (hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) :
    IsTorsionFreeVia D φ := by
  have := hD.isNoetherianRing
  obtain ⟨n, ψ, hψ, htf⟩ := hD.exists_projection
  let ρ : MvPowerSeries (Fin (Fintype.card σ)) (ResidueField D) ≃ₐ[ResidueField D]
      MvPowerSeries σ (ResidueField D) :=
    MvPowerSeries.renameEquiv (ResidueField D) (Fintype.equivFin σ).symm
  have hρC : ∀ c, ρ.toRingEquiv (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by simp [ρ]
  have hφ' := admissibleFacts_isProjection_comp hφ ρ.toRingEquiv hρC
  have htf' := unmixed_isTorsionFreeVia hψ htf hφ'
  intro v d hvd
  have h1 : (φ.comp ρ.toRingEquiv.toRingHom) (ρ.symm v) * d = 0 := by
    show φ (ρ (ρ.symm v)) * d = 0
    rw [AlgEquiv.apply_symm_apply]
    exact hvd
  rcases htf' _ _ h1 with h | h
  · left
    have := congrArg ρ h
    rwa [AlgEquiv.apply_symm_apply, map_zero] at this
  · exact Or.inr h

theorem admissibleFacts_eval₂_eq_zero (hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) {x : D}
    {P : (MvPowerSeries σ (ResidueField D))[X]}
    (hP : P.map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D)))) =
      projectionCharpoly D φ x) : P.eval₂ φ x = 0 := by
  let _ := φ.toAlgebra
  have hfin : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  have htf := admissibleFacts_isTorsionFreeVia hD hφ
  have hχ : projectionCharpoly D φ x = genericCharpoly (MvPowerSeries σ (ResidueField D)) D x := by
    unfold projectionCharpoly
    rw [dif_pos hfin]
  have := aeval_eq_zero_of_torsionFree (fun r e h => htf r e (by rwa [Algebra.smul_def] at h)) x P
    (hP.trans hχ)
  rwa [aeval_def] at this

end Proj

section Main

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleFacts_isReductionProjection (hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) {ι : Type*} [Fintype ι]
    {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (h : f.Admissible c C) : IsReductionProjection D φ := by
  classical
  have : IsLocalHom φ := hφ.isLocalHom
  set J := projectionIdeal D φ with hJdef
  set y : ι → D := fun i => x i - φ (c i) with hydef
  have hμ : 1 ≤ f.deg := f.deg_pos
  have hmapm : (maximalIdeal (MvPowerSeries σ (ResidueField D))).map φ ≤ J := by
    rw [admissibleFacts_maximalIdeal_eq, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨s, rfl⟩
  have hJm : J ≤ maximalIdeal D := by
    rw [hJdef, projectionIdeal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact map_nonunit φ _ (by rw [← seriesMaximalIdeal_eq]; exact X_mem_seriesMaximalIdeal s)
  have hcoeff : ∀ i, ∀ j < f.deg, φ ((taylor (c i) (f.f i)).coeff j) ∈ J ^ (f.deg - j) := by
    intro i j hj
    have h1 := h.2 i (f.deg - j) (by omega) (by omega)
    rw [show f.deg - (f.deg - j) = j by omega] at h1
    have h2 := admissibleFacts_ideal_le_pow C h.1 (f.deg - j) h1
    have h3 := Ideal.mem_map_of_mem φ h2
    rw [Ideal.map_pow] at h3
    exact Ideal.pow_right_mono hmapm _ h3
  have heval : ∀ i, y i ^ f.deg =
      -∑ j ∈ Finset.range f.deg, φ ((taylor (c i) (f.f i)).coeff j) * y i ^ j := by
    intro i
    have h0 : (taylor (c i) (f.f i)).eval₂ φ (y i) = 0 := by
      rw [eval₂_eq_eval_map, map_taylor, taylor_eval, hydef, sub_add_cancel, ← eval₂_eq_eval_map]
      exact admissibleFacts_eval₂_eq_zero hD hφ (hf.map_eq i)
    have hdeg : (taylor (c i) (f.f i)).natDegree = f.deg := by
      rw [natDegree_taylor, f.natDegree_eq i]
    have hmon : (taylor (c i) (f.f i)).Monic := by
      rw [Monic, leadingCoeff_taylor]
      exact f.monic i
    have hlead : (taylor (c i) (f.f i)).coeff f.deg = 1 := by
      have := hmon.coeff_natDegree
      rwa [hdeg] at this
    rw [eval₂_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, map_one, one_mul] at h0
    linear_combination h0
  have hym : ∀ i, y i ∈ maximalIdeal D := by
    intro i
    refine (maximalIdeal.isMaximal D).isPrime.mem_of_pow_mem f.deg ?_
    rw [heval i]
    refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    have := hcoeff i j (Finset.mem_range.1 hj)
    exact hJm (Ideal.pow_le_self (by have := Finset.mem_range.1 hj; omega) this)
  have hyμ : ∀ i, y i ^ f.deg ∈ J * maximalIdeal D ^ (f.deg - 1) := by
    intro i
    rw [heval i]
    refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    have h1 := hcoeff i j hj'
    have h2 : φ ((taylor (c i) (f.f i)).coeff j) ∈ J * maximalIdeal D ^ (f.deg - j - 1) := by
      have e : J ^ (f.deg - j) = J * J ^ (f.deg - j - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [e] at h1
      exact Ideal.mul_mono_right (Ideal.pow_right_mono hJm _) h1
    have h4 := Ideal.mul_mem_mul h2 (Ideal.pow_mem_pow (hym i) j)
    rwa [mul_assoc, ← pow_add, show f.deg - j - 1 + j = f.deg - 1 by omega] at h4
  have hmeq : maximalIdeal D = J ⊔ Ideal.span (y '' ↑(Finset.univ : Finset ι)) := by
    apply le_antisymm
    · intro d hd
      obtain ⟨g, hg⟩ := rootIdeal_exists_sub_mem hx c d
      have hspan : Ideal.span (Set.range y) ≤ maximalIdeal D := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hym i
      have hφg : φ g ∈ maximalIdeal D := by
        have := (maximalIdeal D).sub_mem hd (hspan hg)
        rwa [sub_sub_cancel] at this
      have hg' : g ∈ maximalIdeal (MvPowerSeries σ (ResidueField D)) := by
        rw [mem_maximalIdeal, mem_nonunits_iff] at hφg ⊢
        exact fun hu => hφg (hu.map φ)
      rw [show d = φ g + (d - φ g) by ring]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (hmapm (Ideal.mem_map_of_mem φ hg')))
        (Ideal.mem_sup_right ?_)
      rw [Finset.coe_univ, Set.image_univ]
      exact hg
    · refine sup_le hJm ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      exact hym i
  obtain ⟨N, hN⟩ := admRed_exists Finset.univ y hμ hJm hym hyμ
  rw [← hmeq] at hN
  refine ⟨hφ, N, le_antisymm hN ?_⟩
  rw [pow_succ']
  exact Ideal.mul_mono_left hJm

end Main
section Shift

variable {R : Type*} [CommRing R] [IsDomain R] {E : Type*} [CommRing E] [Algebra R E]
  [Module.Finite R E]

theorem admissibleFacts_genericCharpoly_sub (x : E) (c : R) :
    genericCharpoly R E (x - algebraMap R E c) =
      taylor (algebraMap R (FractionRing R) c) (genericCharpoly R E x) := by
  unfold genericCharpoly
  have h1 : ((1 : FractionRing R) ⊗ₜ[R] algebraMap R E c) =
      algebraMap (FractionRing R) (FractionRing R ⊗[R] E) (algebraMap R (FractionRing R) c) := by
    rw [Algebra.algebraMap_eq_smul_one (A := E) c, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  have h2 : Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E)
      ((1 : FractionRing R) ⊗ₜ[R] (x - algebraMap R E c)) =
      Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E) ((1 : FractionRing R) ⊗ₜ[R] x) -
        (algebraMap R (FractionRing R) c) • 1 := by
    rw [TensorProduct.tmul_sub, map_sub, h1]
    congr 1
    refine LinearMap.ext fun z => ?_
    show algebraMap (FractionRing R) (FractionRing R ⊗[R] E) (algebraMap R (FractionRing R) c) * z =
      (algebraMap R (FractionRing R) c) • z
    rw [Algebra.smul_def]
  rw [h2, LinearMap.charpoly_sub_smul, taylor_apply]

end Shift

section Proj

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleFacts_projectionCharpoly_sub {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) {z : D}
    {P : (MvPowerSeries σ (ResidueField D))[X]}
    (hP : P.map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D)))) =
      projectionCharpoly D φ z) (c : MvPowerSeries σ (ResidueField D)) :
    (taylor c P).map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D)))) =
      projectionCharpoly D φ (z - φ c) := by
  let _ := φ.toAlgebra
  have hfin : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  unfold projectionCharpoly at hP ⊢
  rw [dif_pos hfin] at hP ⊢
  rw [map_taylor, hP]
  exact (admissibleFacts_genericCharpoly_sub z c).symm

theorem admissibleFacts_projectionCharpoly_comp {σ τ : Type*} [Fintype σ] [Fintype τ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (β : MvPowerSeries σ (ResidueField D) ≃+* MvPowerSeries τ (ResidueField D))
    (hβ : ∀ c, β.symm (MvPowerSeries.C c) = MvPowerSeries.C c) :
    projectionRank D (φ.comp β.symm.toRingHom) = projectionRank D φ ∧
    ∀ (z : D) (P : (MvPowerSeries σ (ResidueField D))[X]),
      P.map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D)))) =
        projectionCharpoly D φ z →
      (P.map β.toRingHom).map (algebraMap _ (FractionRing (MvPowerSeries τ (ResidueField D)))) =
        projectionCharpoly D (φ.comp β.symm.toRingHom) z := by
  have hφ' := admissibleFacts_isProjection_comp hφ β.symm hβ
  let iV : Algebra (MvPowerSeries σ (ResidueField D)) D := φ.toAlgebra
  let iV' : Algebra (MvPowerSeries τ (ResidueField D)) D := (φ.comp β.symm.toRingHom).toAlgebra
  let iVV : Algebra (MvPowerSeries σ (ResidueField D)) (MvPowerSeries τ (ResidueField D)) :=
    β.toRingHom.toAlgebra
  have : IsScalarTower (MvPowerSeries σ (ResidueField D)) (MvPowerSeries τ (ResidueField D)) D :=
    IsScalarTower.of_algebraMap_eq fun v => by
      show φ v = φ (β.symm (β v))
      rw [RingEquiv.symm_apply_apply]
  have hfin : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  have hfin' : Module.Finite (MvPowerSeries τ (ResidueField D)) D := hφ'.finite
  have hbij : Function.Bijective
      (algebraMap (MvPowerSeries σ (ResidueField D)) (MvPowerSeries τ (ResidueField D))) :=
    β.bijective
  have hχ : ∀ z, projectionCharpoly D φ z = genericCharpoly (MvPowerSeries σ (ResidueField D)) D z :=
    fun z => by
      unfold projectionCharpoly
      rw [dif_pos hfin]
  have hχ' : ∀ z, projectionCharpoly D (φ.comp β.symm.toRingHom) z =
      genericCharpoly (MvPowerSeries τ (ResidueField D)) D z := fun z => by
    unfold projectionCharpoly
    rw [dif_pos hfin']
  refine ⟨ClassDDTransport.genericRank_eq_of_bijective hbij AlgEquiv.refl, fun z P hP => ?_⟩
  have key : genericCharpoly (MvPowerSeries τ (ResidueField D)) D z =
      (genericCharpoly (MvPowerSeries σ (ResidueField D)) D z).map (ClassDDTransport.fracMap hbij.1) :=
    ClassDDTransport.genericCharpoly_eq_of_bijective (E := D) (E' := D) hbij AlgEquiv.refl z
  rw [hχ']
  rw [key, ← hχ, ← hP, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun v => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, ClassDDTransport.fracMap_algebraMap]
  rfl

end Proj

section Main

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleFacts_exists_weightedProjection {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) {ι : Type*} [Fintype ι]
    {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (h : f.Admissible c C) :
    ∃ (F : WeightedProjection D) (e : σ ≃ Fin F.n), (∀ s, F.w (e s) = C.w s) ∧
      Ideal.span (Set.range F.x) = Ideal.span (Set.range fun i => x i - φ (c i)) ∧
      (∀ a : ℝ, (F.centre.ideal a).map F.φ = (C.ideal a).map φ) ∧
      F.centre.plusIdeal.map F.φ = C.plusIdeal.map φ := by
  classical
  obtain ⟨ψ, hψ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  let e := Fintype.equivFin σ
  let ρ : MvPowerSeries σ (ResidueField D) ≃ₐ[ResidueField D]
      MvPowerSeries (Fin (Fintype.card σ)) (ResidueField D) := MvPowerSeries.renameEquiv _ e
  let β : MvPowerSeries σ (ResidueField D) ≃+* MvPowerSeries (Fin (Fintype.card σ)) (ResidueField D) :=
    (ψ.trans ρ).toRingEquiv
  have hβY : ∀ s, β (C.Y s) = MvPowerSeries.X (e s) := fun s => by
    show ρ (ψ (C.Y s)) = _
    rw [hψ]
    simp [ρ]
  have hβC : ∀ a, β.symm (MvPowerSeries.C a) = MvPowerSeries.C a := fun a => by
    show (ψ.trans ρ).symm (MvPowerSeries.C a) = _
    exact (ψ.trans ρ).symm.commutes a
  let φ' := φ.comp β.symm.toRingHom
  have hφ' : IsProjection D φ' := admissibleFacts_isProjection_comp hφ β.symm hβC
  have hφβ : φ'.comp β.toRingHom = φ := RingHom.ext fun v => by
    show φ (β.symm (β v)) = φ v
    rw [RingEquiv.symm_apply_apply]
  obtain ⟨hrank, hchar⟩ := admissibleFacts_projectionCharpoly_comp hφ β hβC
  let eι := Fintype.equivFin ι
  let y : ι → D := fun i => x i - φ (c i)
  let x' : Fin (Fintype.card ι) → D := fun j => y (eι.symm j)
  let w' : Fin (Fintype.card σ) → ℝ := fun s' => C.w (e.symm s')
  have hw' : ∀ s', 0 ≤ w' s' := fun s' => C.nonneg _
  obtain ⟨v', hv'Y, hv'w, hv'I, hv'adm⟩ := f.transport_admissible_ringEquiv β e h
  have hv'std : v' = Centre.standard w' hw' := by
    have hYX : (fun s' => β (C.Y (e.symm s'))) = MvPowerSeries.X := funext fun s' => by
      rw [hβY, Equiv.apply_symm_apply]
    cases v'
    simp only at hv'Y hv'w
    subst hv'Y hv'w
    simp only [Centre.standard, Centre.mk.injEq]
    exact ⟨hYX, rfl⟩
  subst hv'std
  have hmon : ∀ i, (taylor (c i) (f.f i)).Monic := fun i => by
    rw [Monic, leadingCoeff_taylor]
    exact f.monic i
  let sys : MonicSystem (MvPowerSeries (Fin (Fintype.card σ)) (ResidueField D))
      (Fin (Fintype.card ι)) :=
    { deg := f.deg
      f := fun j => (taylor (c (eι.symm j)) (f.f (eι.symm j))).map β.toRingHom
      monic := fun j => (hmon _).map _
      natDegree_eq := fun j => by
        rw [(hmon _).natDegree_map, natDegree_taylor, f.natDegree_eq]
      deg_pos := f.deg_pos }
  have hsys : IsCharacteristicSystem D φ' x' sys :=
    { deg_eq := by
        show f.deg = _
        rw [hrank, hf.deg_eq]
      map_eq := fun j => hchar _ _ (admissibleFacts_projectionCharpoly_sub hφ (hf.map_eq _) _) }
  have hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ' x') := by
    intro d
    obtain ⟨P, rfl⟩ := hx d
    refine RingHom.mem_range.1 ?_
    have hV : ∀ v, φ v ∈ (MvPolynomial.eval₂Hom φ' x').range := fun v =>
      ⟨MvPolynomial.C (β v), by
        rw [MvPolynomial.eval₂Hom_C]
        exact congrArg (fun g : MvPowerSeries σ (ResidueField D) →+* D => g v) hφβ⟩
    have hX : ∀ i, x i ∈ (MvPolynomial.eval₂Hom φ' x').range := fun i =>
      ⟨MvPolynomial.X (eι i) + MvPolynomial.C (β (c i)), by
        rw [map_add, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
        show x (eι.symm (eι i)) - φ (c (eι.symm (eι i))) + φ (β.symm (β (c i))) = x i
        rw [Equiv.symm_apply_apply, RingEquiv.symm_apply_apply, sub_add_cancel]⟩
    refine MvPolynomial.induction_on
      (motive := fun P => MvPolynomial.eval₂Hom φ x P ∈ (MvPolynomial.eval₂Hom φ' x').range) P
      (fun a => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
    · rw [MvPolynomial.eval₂Hom_C]
      exact hV a
    · rw [map_add]
      exact Subring.add_mem _ hp hq
    · rw [map_mul, MvPolynomial.eval₂Hom_X']
      exact Subring.mul_mem _ hp (hX i)
  have hadm : sys.Admissible 0 (Centre.standard w' hw') := by
    refine ⟨fun s' => h.1 (e.symm s'), fun j l hl1 hl2 => ?_⟩
    have h2 := hv'adm.2 (eι.symm j) l hl1 hl2
    rw [Pi.zero_apply, taylor_zero]
    show ((taylor (c (eι.symm j)) (f.f (eι.symm j))).map β.toRingHom).coeff (f.deg - l) ∈ _
    rw [map_taylor]
    exact h2
  let F : WeightedProjection D :=
    { n := Fintype.card σ
      φ := φ'
      isProjection := hφ'
      w := w'
      w_nonneg := hw'
      m := Fintype.card ι
      x := x'
      surjective_eval := hsurj
      system := sys
      isCharacteristicSystem := hsys
      admissible := hadm }
  have hI : ∀ a, F.centre.ideal a = (C.ideal a).map β.toRingHom := hv'I
  refine ⟨F, e, fun s => ?_, ?_, fun a => ?_, ?_⟩
  · show C.w (e.symm (e s)) = C.w s
    rw [Equiv.symm_apply_apply]
  · show Ideal.span (Set.range (y ∘ eι.symm)) = _
    rw [eι.symm.surjective.range_comp]
  · show (F.centre.ideal a).map φ' = _
    rw [hI, Ideal.map_map, hφβ]
  · show F.centre.plusIdeal.map φ' = _
    rw [plusIdeal_eq_map C F.centre β.toRingHom hI, Ideal.map_map, hφβ]

end Main

end LocalInvariant

end LargeCharacteristic

end
