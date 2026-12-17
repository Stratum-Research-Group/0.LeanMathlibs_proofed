import Foliation.Statement.LogCanonicalModification

namespace Foliation.Statement
open CompleteModels
variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

noncomputable def localizationSubalgebra (A : Subalgebra k K) (P : Ideal A) [hP : P.IsPrime] :
    Subalgebra k K where
  carrier := localizationSet k A P
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * c, b * d, fun h => (hP.mem_or_mem h).elim hb hd, ?_⟩
    push_cast; ring
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    have hb0 : (b : K) ≠ 0 := fun h => hb (by
      rw [show b = 0 from Subtype.ext (by simpa using h)]; exact P.zero_mem)
    have hd0 : (d : K) ≠ 0 := fun h => hd (by
      rw [show d = 0 from Subtype.ext (by simpa using h)]; exact P.zero_mem)
    refine ⟨a * d + b * c, b * d, fun h => (hP.mem_or_mem h).elim hb hd, ?_⟩
    push_cast; field_simp
  algebraMap_mem' c := by
    refine ⟨algebraMap k A c, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
    simp

theorem isUnit_valuationSubring_iff (V : ValuationSubring K) (x : V) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ V := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : V) : K) * ((u⁻¹ : Vˣ) : V) = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    have h0 : ((u : V) : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Vˣ) : V).2
  · rintro ⟨h0, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (by simp [mul_inv_cancel₀ h0])⟩

theorem isValuativelyComplete_of_cover {s : ℕ} (A : Fin s → Subalgebra k K)
    (h : ∀ V : ValuationSubring K, IsValuationRingOver k V → ∃ j, ((A j : Set K) ⊆ V)) :
    IsValuativelyComplete k A := by
  intro V hV
  obtain ⟨j, hj⟩ := h V hV
  let f : A j →+* V :=
    { toFun := fun a => ⟨a, hj a.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let P : Ideal (A j) := Ideal.comap f (IsLocalRing.maximalIdeal V)
  have hP : P.IsPrime := Ideal.comap_isPrime f _
  have key : ∀ a : A j, a ∈ P ↔ IsNonunitIn (V : Set K) (a : K) := by
    intro a
    change f a ∈ IsLocalRing.maximalIdeal V ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valuationSubring_iff]
    simp only [IsNonunitIn, SetLike.mem_coe]
    change ¬ ((a : K) ≠ 0 ∧ (a : K)⁻¹ ∈ V) ↔ _
    tauto
  have sub : localizationSet k (A j) P ⊆ (V : Set K) := by
    rintro _ ⟨a, b, hb, rfl⟩
    have hb' := (not_congr (key b)).1 hb
    simp only [IsNonunitIn, not_or, not_not, SetLike.mem_coe] at hb'
    rw [div_eq_mul_inv]
    exact V.mul_mem _ _ (hj a.2) hb'.2
  refine ⟨localizationSubalgebra k (A j) P, ⟨j, P, hP, rfl⟩, sub, ?_⟩
  rintro z ⟨a, b, hb, rfl⟩
  simp only [IsNonunitIn]
  by_cases hz : (a : K) / b = 0
  · simp [hz]
  simp only [hz, false_or, not_iff_not]
  constructor
  · intro hi; exact sub hi
  · intro hi
    have hb' := (not_congr (key b)).1 hb
    simp only [IsNonunitIn, not_or, not_not, SetLike.mem_coe] at hb'
    have ha0 : (a : K) ≠ 0 := by rintro h; exact hz (by simp [h])
    have hzV : (a : K) / b ∈ V := sub ⟨a, b, hb, rfl⟩
    have hainv : (a : K)⁻¹ ∈ V := by
      have hb0 := hb'.1
      have : (a : K)⁻¹ = ((a : K) / b)⁻¹ * (b : K)⁻¹ := by
        field_simp
      rw [this]; exact V.mul_mem _ _ hi hb'.2
    have haP : a ∉ P := by
      rw [key]; simp only [IsNonunitIn, not_or, not_not, SetLike.mem_coe]; exact ⟨ha0, hainv⟩
    exact ⟨b, a, haP, by rw [inv_div]⟩

open Polynomial

theorem le_of_dominates {k K : Type*} [Field k] [Field K] [Algebra k K] (V : ValuationSubring K)
    (R1 R2 A : Subalgebra k K) (Q : Ideal A) (hR2 : (R2 : Set K) = localizationSet k A Q) (hA : A ≤ R1)
    (h1 : RingDominates (R1 : Set K) (V : Set K)) (h2 : RingDominates (R2 : Set K) (V : Set K)) :
    R2 ≤ R1 := by
  intro z hz
  rw [← SetLike.mem_coe, hR2] at hz
  obtain ⟨a, b, hb, rfl⟩ := hz
  have hb0 : (b : K) ≠ 0 := fun h => hb (by
    rw [show b = 0 from Subtype.ext (by simpa using h)]; exact Q.zero_mem)
  have hbR2 : (b : K) ∈ (R2 : Set K) := by
    rw [hR2]; exact ⟨b, 1, fun h => hb (by simpa using Q.mul_mem_left b h), by simp⟩
  have hbi2 : (b : K)⁻¹ ∈ (R2 : Set K) := by
    rw [hR2]; exact ⟨1, b, hb, by simp⟩
  have n2 : ¬ IsNonunitIn (R2 : Set K) (b : K) := by simp [IsNonunitIn, hb0, hbi2]
  have nV := (not_congr (h2.2 _ hbR2)).1 n2
  have n1 := (not_congr (h1.2 _ (hA b.2))).2 nV
  simp only [IsNonunitIn, not_or, not_not] at n1
  rw [div_eq_mul_inv]
  exact R1.mul_mem (hA a.2) n1.2

variable (k : Type*) [Field k]

noncomputable def projectiveLineGenerator : Fin 2 → RatFunc k := ![RatFunc.X, RatFunc.X⁻¹]

noncomputable def projectiveLineCharts : Fin 2 → Subalgebra k (RatFunc k) := fun j => Algebra.adjoin k {projectiveLineGenerator k j}

theorem projectiveLineGenerator_ne_zero (j : Fin 2) : projectiveLineGenerator k j ≠ 0 := by
  fin_cases j <;> simp [projectiveLineGenerator, RatFunc.X_ne_zero]

theorem projectiveLineGenerator_eq_or_inv (i j : Fin 2) : i = j ∨ projectiveLineGenerator k j = (projectiveLineGenerator k i)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp [projectiveLineGenerator]

theorem polynomial_mem_projectiveLineCharts_zero (p : k[X]) : algebraMap k[X] (RatFunc k) p ∈ projectiveLineCharts k 0 := by
  have : algebraMap k[X] (RatFunc k) p = aeval (RatFunc.X (K := k)) p := by
    rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [this]
  exact Polynomial.aeval_mem_adjoin_singleton k _

theorem polynomial_mul_inv_pow_mem_projectiveLineCharts_one (p : k[X]) (n : ℕ) (hn : p.natDegree < n + 1) :
    algebraMap k[X] (RatFunc k) p * (RatFunc.X⁻¹) ^ n ∈ projectiveLineCharts k 1 := by
  rw [p.as_sum_range' (n + 1) hn, _root_.map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have e : algebraMap k[X] (RatFunc k) (monomial i (p.coeff i)) * (RatFunc.X⁻¹) ^ n =
      algebraMap k (RatFunc k) (p.coeff i) * (RatFunc.X⁻¹) ^ (n - i) := by
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← Nat.sub_add_cancel hi', pow_add, Nat.add_sub_cancel, inv_pow, inv_pow, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp [projectiveLineGenerator])) _)

theorem isModelData_projectiveLine : IsModelData k (projectiveLineCharts k) := by
  refine ⟨by norm_num, fun j => ⟨⟨{projectiveLineGenerator k j}, by simp [projectiveLineCharts]⟩, fun x => ?_⟩⟩
  have hq : (algebraMap k[X] (RatFunc k) x.denom) ≠ 0 :=
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 x.denom_ne_zero
  fin_cases j
  · exact ⟨_, polynomial_mem_projectiveLineCharts_zero k x.num, _, polynomial_mem_projectiveLineCharts_zero k x.denom, hq, (x.num_div_denom).symm⟩
  · set n := x.num.natDegree + x.denom.natDegree
    have hX : (RatFunc.X⁻¹ : RatFunc k) ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
    refine ⟨_, polynomial_mul_inv_pow_mem_projectiveLineCharts_one k x.num n (by omega), _, polynomial_mul_inv_pow_mem_projectiveLineCharts_one k x.denom n (by omega),
      mul_ne_zero hq hX, ?_⟩
    rw [mul_div_mul_right _ _ hX, x.num_div_denom]

theorem isValuativelyComplete_projectiveLine : IsValuativelyComplete k (projectiveLineCharts k) := by
  refine isValuativelyComplete_of_cover k _ fun V hV => ?_
  let W : Subalgebra k (RatFunc k) := { V.toSubring with algebraMap_mem' := hV }
  have hle : ∀ j, projectiveLineGenerator k j ∈ V → (projectiveLineCharts k j : Set (RatFunc k)) ⊆ V := fun j hj =>
    show projectiveLineCharts k j ≤ W from Algebra.adjoin_le (Set.singleton_subset_iff.2 hj)
  rcases V.mem_or_inv_mem (RatFunc.X) with h | h
  · exact ⟨0, hle 0 (by simpa [projectiveLineGenerator] using h)⟩
  · exact ⟨1, hle 1 (by simpa [projectiveLineGenerator] using h)⟩

theorem projectiveLineCharts_le_of_localization (j : Fin 2) (R : Subalgebra k (RatFunc k)) (P : Ideal (projectiveLineCharts k j)) [P.IsPrime]
    (e : (R : Set (RatFunc k)) = localizationSet k (projectiveLineCharts k j) P) : projectiveLineCharts k j ≤ R := by
  intro a ha
  rw [← SetLike.mem_coe, e]
  exact ⟨⟨a, ha⟩, 1, fun h => Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩

theorem isSeparatedModel_projectiveLine : IsSeparatedModel k (projectiveLineCharts k) := by
  intro V _ R₁ R₂ ⟨i, P, hP, e1⟩ ⟨j, Q, hQ, e2⟩ d1 d2

  have cross : ∀ (i j : Fin 2) (R₁ R₂ : Subalgebra k (RatFunc k)) (P : Ideal (projectiveLineCharts k i))
      (Q : Ideal (projectiveLineCharts k j)), P.IsPrime → Q.IsPrime →
      (R₁ : Set (RatFunc k)) = localizationSet k (projectiveLineCharts k i) P → (R₂ : Set (RatFunc k)) = localizationSet k (projectiveLineCharts k j) Q →
      RingDominates (R₁ : Set (RatFunc k)) (V : Set (RatFunc k)) → RingDominates (R₂ : Set (RatFunc k)) (V : Set (RatFunc k)) →
      projectiveLineCharts k j ≤ R₁ := by
    intro i j R₁ R₂ P Q hP hQ e1 e2 d1 d2
    rcases projectiveLineGenerator_eq_or_inv k i j with rfl | hg
    · exact projectiveLineCharts_le_of_localization k i R₁ P e1
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
    have gi1 : projectiveLineGenerator k i ∈ R₁ := projectiveLineCharts_le_of_localization k i R₁ P e1 (Algebra.subset_adjoin rfl)
    have gj2 : projectiveLineGenerator k j ∈ R₂ := projectiveLineCharts_le_of_localization k j R₂ Q e2 (Algebra.subset_adjoin rfl)
    have gjV : projectiveLineGenerator k j ∈ (V : Set (RatFunc k)) := d2.1 gj2
    have nV : ¬ IsNonunitIn (V : Set (RatFunc k)) (projectiveLineGenerator k i) := by
      simp only [IsNonunitIn, not_or, not_not]; exact ⟨projectiveLineGenerator_ne_zero k i, hg ▸ gjV⟩
    have n1 := (not_congr (d1.2 _ gi1)).2 nV
    simp only [IsNonunitIn, not_or, not_not] at n1
    rw [hg]; exact n1.2
  exact le_antisymm (le_of_dominates V R₂ R₁ (projectiveLineCharts k i) P e1 (cross j i R₂ R₁ Q P hQ hP e2 e1 d2 d1) d2 d1)
    (le_of_dominates V R₁ R₂ (projectiveLineCharts k j) Q e2 (cross i j R₁ R₂ P Q hP hQ e1 e2 d1 d2) d1 d2)

theorem isCompleteModel_projectiveLine : IsCompleteModel k (projectiveLineCharts k) :=
  ⟨isModelData_projectiveLine k, isSeparatedModel_projectiveLine k, isValuativelyComplete_projectiveLine k⟩

section Smooth

theorem isLocalization_of_localizationSet {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) (P : Ideal A) [hP : P.IsPrime] (R : Subalgebra k K)
    (e : (R : Set K) = localizationSet k A P) (hle : A ≤ R) :
    letI : Algebra A R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    IsLocalization.AtPrime R P := by
  letI : Algebra A R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hcoe : ∀ a : A, ((algebraMap A R a : R) : K) = (a : K) := fun _ => rfl
  have hne : ∀ b : A, b ∉ P → (b : K) ≠ 0 := fun b hb h => hb (by
    rw [show b = 0 from Subtype.ext (by simpa using h)]; exact P.zero_mem)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have hyR : (y : K)⁻¹ ∈ R := by
      rw [← SetLike.mem_coe, e]; exact ⟨1, y, hy, by simp⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hyR⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, hcoe, OneMemClass.coe_one]
    exact mul_inv_cancel₀ (hne y hy)
  · intro z
    have hz : (z : K) ∈ localizationSet k A P := by rw [← e]; exact z.2
    obtain ⟨a, b, hb, hz⟩ := hz
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, hcoe]
    rw [hz, div_mul_cancel₀ _ (hne b hb)]
  · intro x y h
    refine ⟨1, ?_⟩
    have : (x : K) = y := by rw [← hcoe x, ← hcoe y, h]
    rw [Subtype.ext this]

theorem isRegularLocalRing_of_localizationSet {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) [IsRegularRing A] (P : Ideal A) [hP : P.IsPrime] (R : Subalgebra k K)
    (e : (R : Set K) = localizationSet k A P) : IsRegularLocalRing R := by
  have hle : A ≤ R := fun a ha => by
    rw [← SetLike.mem_coe, e]
    exact ⟨⟨a, ha⟩, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  letI : Algebra A R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := isLocalization_of_localizationSet A P R e hle
  haveI : IsRegularLocalRing (Localization.AtPrime P) := IsRegularRing.isRegularLocalRing_localization P
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) R).toRingEquiv

theorem transcendental_projectiveLineGenerator (j : Fin 2) : Transcendental k (projectiveLineGenerator k j) := by
  fin_cases j
  · simpa [projectiveLineGenerator] using RatFunc.transcendental_X (K := k)
  · simp only [projectiveLineGenerator]
    intro h
    exact RatFunc.transcendental_X (K := k) (by simpa using h.inv)

theorem isRegularRing_projectiveLineCharts (j : Fin 2) : IsRegularRing (projectiveLineCharts k j) :=
  IsRegularRing.of_ringEquiv
    (Polynomial.algEquivOfTranscendental k (projectiveLineGenerator k j) (transcendental_projectiveLineGenerator k j)).toRingEquiv

theorem isSmoothModel_projectiveLine : IsSmoothModel k (projectiveLineCharts k) := by
  rintro R ⟨j, P, hP, e⟩
  haveI := isRegularRing_projectiveLineCharts k j
  exact isRegularLocalRing_of_localizationSet (projectiveLineCharts k j) P R e

end Smooth

end Foliation.Statement
