import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PthRootExponents
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

open Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {p : ℕ} [hp : Fact p.Prime] {L : Type u} [Field L] [CharP L p] {b : ℕ}

def IsPowCombination (p : ℕ) [Fact p.Prime] [CharP L p] (y : Fin b → L) (g : L) : Prop :=
  ∃ c : (Fin b → Fin p) → L, (∀ I, c I ∈ frobeniusImage p (⊤ : Subfield L)) ∧ g = ∑ I, c I * basisMonomial y I

variable {y : Fin b → L}

lemma IsPowCombination.add {g h : L} (hg : IsPowCombination p y g) (hh : IsPowCombination p y h) : IsPowCombination p y (g + h) := by
  obtain ⟨c, hc, rfl⟩ := hg
  obtain ⟨d, hd, rfl⟩ := hh
  exact ⟨c + d, fun I => Subfield.add_mem _ (hc I) (hd I), by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩

lemma IsPowCombination.mul_left_of_mem_pthPowers {g t : L} (hg : IsPowCombination p y g) (ht : t ∈ frobeniusImage p (⊤ : Subfield L)) : IsPowCombination p y (t * g) := by
  obtain ⟨c, hc, rfl⟩ := hg
  exact ⟨fun I => t * c I, fun I => Subfield.mul_mem _ ht (hc I), by
    simp only [Finset.mul_sum, mul_assoc]⟩

lemma isPowCombination_zero : IsPowCombination p y 0 := ⟨0, fun _ => Subfield.zero_mem _, by simp⟩

lemma isPowCombination_basisMonomial (I : Fin b → Fin p) : IsPowCombination p y (basisMonomial y I) := by
  classical
  refine ⟨fun J => if J = I then 1 else 0, fun J => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Subfield.one_mem _
    · exact Subfield.zero_mem _
  · simp

lemma basisMonomial_zero : basisMonomial y (0 : Fin b → Fin p) = 1 := by simp [basisMonomial]

lemma isPowCombination_of_mem_frobeniusImage {t : L} (ht : t ∈ frobeniusImage p (⊤ : Subfield L)) : IsPowCombination p y t := by
  have := (isPowCombination_basisMonomial (p := p) (y := y) 0).mul_left_of_mem_pthPowers ht
  rwa [basisMonomial_zero, mul_one] at this

lemma isPowCombination_sum {ι : Type*} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, IsPowCombination p y (f i)) :
    IsPowCombination p y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isPowCombination_zero (p := p) (y := y))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma exists_basisMonomial_mul_eq_pow_mul (I J : Fin b → Fin p) : ∃ (K : Fin b → Fin p) (f : L), basisMonomial y I * basisMonomial y J = f ^ p * basisMonomial y K := by
  refine ⟨fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hp.out.pos⟩,
    ∏ i, y i ^ (((I i : ℕ) + J i) / p), ?_⟩
  simp only [basisMonomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod ((I i : ℕ) + J i) p
  linarith [mul_comm p (((I i : ℕ) + J i) / p)]

lemma IsPowCombination.mul {g h : L} (hg : IsPowCombination p y g) (hh : IsPowCombination p y h) : IsPowCombination p y (g * h) := by
  obtain ⟨c, hc, rfl⟩ := hg
  obtain ⟨d, hd, rfl⟩ := hh
  rw [Finset.sum_mul]
  refine isPowCombination_sum _ _ fun I _ => ?_
  rw [Finset.mul_sum]
  refine isPowCombination_sum _ _ fun J _ => ?_
  obtain ⟨K, f, hf⟩ := exists_basisMonomial_mul_eq_pow_mul (y := y) I J
  have : c I * basisMonomial y I * (d J * basisMonomial y J) = (c I * d J * f ^ p) * basisMonomial y K := by
    rw [mul_assoc (c I * d J), ← hf]; ring
  rw [this]
  refine (isPowCombination_basisMonomial K).mul_left_of_mem_pthPowers (Subfield.mul_mem _ (Subfield.mul_mem _ (hc I) (hd J)) ?_)
  exact pow_mem_frobeniusImage (S := ⊤) trivial

lemma isPowCombination_one : IsPowCombination p y 1 := by
  have := isPowCombination_basisMonomial (p := p) (y := y) 0
  rwa [basisMonomial_zero] at this

lemma IsPowCombination.pow {g : L} (hg : IsPowCombination p y g) (n : ℕ) : IsPowCombination p y (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isPowCombination_one
  | succ n ih => rw [pow_succ]; exact ih.mul hg

lemma IsPowCombination.inv {g : L} (hg : IsPowCombination p y g) : IsPowCombination p y g⁻¹ := by
  by_cases h0 : g = 0
  · rw [h0, inv_zero]; exact isPowCombination_zero
  have hp1 : g ^ p = g ^ (p - 1) * g := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  have : g⁻¹ = (g ^ p)⁻¹ * g ^ (p - 1) := by
    rw [hp1]; field_simp
  rw [this]
  exact (hg.pow _).mul_left_of_mem_pthPowers (Subfield.inv_mem _ (pow_mem_frobeniusImage (S := ⊤) trivial))

def adjoinPowField (p : ℕ) [Fact p.Prime] [CharP L p] (y : Fin b → L) : Subfield L where
  carrier := {g | IsPowCombination p y g}
  mul_mem' := fun ha hb => IsPowCombination.mul ha hb
  one_mem' := isPowCombination_one
  add_mem' := fun ha hb => IsPowCombination.add ha hb
  zero_mem' := isPowCombination_zero
  neg_mem' := fun {g} ha => by
    have := ha.mul_left_of_mem_pthPowers (Subfield.neg_mem _ (Subfield.one_mem (frobeniusImage p (⊤ : Subfield L))))
    rwa [neg_one_mul] at this
  inv_mem' := fun _ ha => IsPowCombination.inv ha

lemma mem_adjoinPowField_iff {g : L} : g ∈ adjoinPowField p y ↔ IsPowCombination p y g := Iff.rfl

lemma frobeniusImage_le_adjoinPowField : frobeniusImage p (⊤ : Subfield L) ≤ adjoinPowField p y := fun _ ht => isPowCombination_of_mem_frobeniusImage ht

lemma coeff_eq_zero_of_sum_mul_pow_eq_zero {E : Subfield L} {g : L} (hg : g ∉ E) (hgp : g ^ p ∈ E) (c : Fin p → L)
    (hc : ∀ j, c j ∈ E) (h0 : ∑ j, c j * g ^ (j : ℕ) = 0) : ∀ j, c j = 0 := by
  classical
  let Q : Polynomial E := ∑ j : Fin p, Polynomial.C (⟨c j, hc j⟩ : E) * Polynomial.X ^ (j : ℕ)
  have hQ : Polynomial.aeval g Q = 0 := by
    simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact h0
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨g ^ p, hgp⟩ : E)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun e he => hg ?_
    have h1 : ((e : L) - g) ^ p = 0 := by
      rw [sub_pow_char, sub_eq_zero]
      exact congrArg Subtype.val he
    have := pow_eq_zero_iff hp.out.ne_zero |>.1 h1
    rw [sub_eq_zero] at this
    rw [← this]; exact e.2
  have hmin : minpoly E g = Polynomial.X ^ p - Polynomial.C (⟨g ^ p, hgp⟩ : E) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ ?_).symm
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _
    · exact Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
  have hQ0 : Q = 0 := by
    by_contra hne
    have hd := Polynomial.natDegree_le_of_dvd (minpoly.dvd E g hQ) hne
    rw [hmin, Polynomial.natDegree_X_pow_sub_C] at hd
    have hlt : Q.degree < p := Polynomial.degree_sum_fin_lt _
    have := Polynomial.natDegree_lt_iff_degree_lt hne |>.2 hlt
    omega
  intro j
  have := congrArg (fun q : Polynomial E => q.coeff j) hQ0
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single j (fun j' _ hj' => if_neg (fun h => hj' (Fin.ext h).symm))
    (by simp)] at this
  simp only [if_true] at this
  exact congrArg Subtype.val this

lemma isOrthogonal_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {w : Valuation L ℝ≥0} {S : Subfield L}
    {a : ι → L} (ha : IsOrthogonal w S a) (e : κ ≃ ι) : IsOrthogonal w S (a ∘ e) := by
  refine ⟨fun i => ha.1 _, fun c hc i => ?_⟩
  have := ha.2 (c ∘ e.symm) (fun _ => hc _) (e i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
  rw [← Equiv.sum_comp e] at this
  simpa using this

lemma basisMonomial_snoc (g : L) (J : Fin (b + 1) → Fin p) :
    basisMonomial (Fin.snoc y g : Fin (b + 1) → L) J = g ^ (J (Fin.last b) : ℕ) * basisMonomial y (Fin.init J) := by
  simp only [basisMonomial, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  ring

theorem isOrthogonal_snoc_of_not_isPowCombination (hO : IsOrthogonal (trivialValuation L) (frobeniusImage p (⊤ : Subfield L)) (fun I : Fin b → Fin p => basisMonomial y I))
    {g : L} (hg : ¬ IsPowCombination p y g) :
    IsOrthogonal (trivialValuation L) (frobeniusImage p (⊤ : Subfield L)) (fun I : Fin (b + 1) → Fin p => basisMonomial (Fin.snoc y g : Fin (b + 1) → L) I) := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ isPowCombination_zero)
  have hA : IsOrthogonal (trivialValuation L) (adjoinPowField p y) (fun j : Fin p => g ^ (j : ℕ)) := by
    refine ⟨fun j => pow_ne_zero _ hg0, fun c hc j => ?_⟩
    by_cases hs : ∑ j, c j * g ^ (j : ℕ) = 0
    · rw [coeff_eq_zero_of_sum_mul_pow_eq_zero (E := adjoinPowField p y) hg (frobeniusImage_le_adjoinPowField (pow_mem_frobeniusImage (S := ⊤) trivial)) c hc hs j, zero_mul]
      simp
    · rw [trivialValuation_eq_one_of_ne_zero hs]; exact trivialValuation_le_one _
  have hT := IsOrthogonal.mul_tower hA hO (fun I => isPowCombination_basisMonomial I) frobeniusImage_le_adjoinPowField
  have := isOrthogonal_comp_equiv hT (Fin.snocEquiv (fun _ => Fin p)).symm
  convert this using 2 with J
  simp [basisMonomial_snoc]

theorem exists_extension_isOrthogonal_forall_isPowCombination (B : ℕ)
    (hB : ∀ (m : ℕ) (z : Fin m → L), IsOrthogonal (trivialValuation L) (frobeniusImage p (⊤ : Subfield L)) (fun I : Fin m → Fin p => basisMonomial z I) → m ≤ B) :
    ∀ (N b₀ : ℕ) (y₀ : Fin b₀ → L), B - b₀ ≤ N →
      IsOrthogonal (trivialValuation L) (frobeniusImage p (⊤ : Subfield L)) (fun I : Fin b₀ → Fin p => basisMonomial y₀ I) →
      ∃ (b : ℕ) (z : Fin b → L), b₀ ≤ b ∧ (∀ (i : Fin b) (h : (i : ℕ) < b₀), z i = y₀ ⟨i, h⟩) ∧
        IsOrthogonal (trivialValuation L) (frobeniusImage p (⊤ : Subfield L)) (fun I : Fin b → Fin p => basisMonomial z I) ∧ ∀ g, IsPowCombination p z g := by
  intro N
  induction N with
  | zero =>
    intro b₀ y₀ hN hO
    refine ⟨b₀, y₀, le_rfl, fun i h => rfl, hO, fun g => ?_⟩
    by_contra hg
    have := hB _ _ (isOrthogonal_snoc_of_not_isPowCombination hO hg)
    omega
  | succ N ih =>
    intro b₀ y₀ hN hO
    by_cases hex : ∃ g, ¬ IsPowCombination p y₀ g
    · obtain ⟨g, hg⟩ := hex
      obtain ⟨b, z, h1, h2, h3, h4⟩ := ih (b₀ + 1) _ (by omega) (isOrthogonal_snoc_of_not_isPowCombination hO hg)
      refine ⟨b, z, by omega, fun i h => ?_, h3, h4⟩
      rw [h2 i (by omega)]
      simp [Fin.snoc, h]
    · push Not at hex
      exact ⟨b₀, y₀, le_rfl, fun i h => rfl, hO, hex⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions
