import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.LaurentModel
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

open MvPolynomial Desingularization.SemistableReduction.LevelIdeals.LaurentModelEmbedding

section
variable {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (h : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≤ 1)
  {K : Type u} [Field K] [Algebra k K] {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)

private theorem monomialTerm_mem_monoidTermAlgebra (q : k × (Fin r → ℤ)) (hq : q ∈ standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e (standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) y W :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))

private theorem laurentEval_X_mem_monoidTermAlgebra (j : Fin (r + 1)) :
    laurentEval k e (mvPolynomialToLaurent k r (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer) (X j)) ∈
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e (standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) y W := by
  have hne : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [mvPolynomialToLaurent_X_zero, laurentEval_single]
    refine monomialTerm_mem_monoidTermAlgebra vk e y W _ ⟨h, fun i => ?_⟩
    show vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk * Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (-1 : ℤ)) ≤ 1
    rw [zpow_neg_one, mul_inv_cancel₀ hne, map_one]
  · rw [mvPolynomialToLaurent_X_succ, laurentEval_single]
    refine monomialTerm_mem_monoidTermAlgebra vk e y W _ ⟨by simp, fun l => ?_⟩
    show vk (1 * Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ ((Pi.single i (1 : ℤ) : Fin r → ℤ) l)) ≤ 1
    by_cases hl : l = i
    · subst hl; simpa using h
    · simp [Pi.single_eq_of_ne hl]

private theorem extendedModelToField_mem_monoidTermAlgebra (p : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing vk.integer r c d ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩) :
    extendedModelToField k (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer) e y W p ∈
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e (standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) y W := by
  induction p using MvPolynomial.induction_on with
  | C t =>
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [extendedModelToField_C_mk]
    induction F using MvPolynomial.induction_on with
    | C a =>
      rw [mvPolynomialToLaurent_C, laurentEval_single]
      refine monomialTerm_mem_monoidTermAlgebra vk e y W _ ⟨a.2, fun i => ?_⟩
      show vk ((a : k) * Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (0 : ℤ)) ≤ 1
      rw [zpow_zero, mul_one]; exact a.2
    | add p q hp hq => rw [map_add, map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp => rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ hp (laurentEval_X_mem_monoidTermAlgebra vk h e y W j)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, extendedModelToField_X]
    refine Subalgebra.mul_mem _ hp ?_
    rcases i with j | l
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)

private theorem exists_extendedModelToField_eq_monomialTerm (q : k × (Fin r → ℤ)) (hq : q ∈ standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) :
    ∃ p, extendedModelToField k (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer) e y W p = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by
  obtain ⟨c0, a⟩ := q
  have hne : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne
  have hpos : ∀ m : ℕ, 0 < vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ m := fun m =>
    pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne)) m
  have hn1 : ∀ i, (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat := fun i =>
    Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
  have hn2 : vk c0 ≤ vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ (Finset.univ.sup fun i => (-a i).toNat) := by
    refine Finset.sup_induction (p := fun m : ℕ => vk c0 ≤ vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ m) ?_ ?_ ?_
    · simpa using hq.1
    · intro a₁ h₁ a₂ h₂
      rcases le_total a₁ a₂ with h' | h'
      · rw [sup_eq_right.2 h']; exact h₂
      · rw [sup_eq_left.2 h']; exact h₁
    · intro i _
      by_cases hi : 0 ≤ a i
      · rw [show (-a i).toNat = 0 by omega, pow_zero]; exact hq.1
      · have h3 : vk (c0 * Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ a i) ≤ 1 := hq.2 i
        have h4 : a i = -(((-a i).toNat : ℕ) : ℤ) := by omega
        rw [h4, zpow_neg, zpow_natCast, map_mul, map_inv₀, map_pow, mul_inv_le_iff₀ (hpos _), one_mul] at h3
        exact h3
  generalize (Finset.univ.sup fun i => (-a i).toNat) = n at hn1 hn2
  have hc' : vk (c0 / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n) ≤ 1 := by
    rw [map_div₀, map_pow]; exact (div_le_one₀ (hpos n)).2 hn2
  let b : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.cons n fun i => (a i + n).toNat)
  have hb0 : b 0 = n := rfl
  have hbs : ∀ i : Fin r, b i.succ = (a i + n).toNat := fun i => rfl
  have hexp : monomialExponent b = a := by
    funext i
    have := hn1 i
    simp only [monomialExponent, hb0, hbs]
    omega
  refine ⟨C (Ideal.Quotient.mk _ (monomial b (⟨c0 / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, hc'⟩ : vk.integer))), ?_⟩
  rw [extendedModelToField_C_mk, mvPolynomialToLaurent_monomial, laurentEval_single, hexp, hb0]
  have e1 : algebraMap vk.integer k (⟨c0 / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, hc'⟩ : vk.integer) *
      algebraMap vk.integer k (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer) ^ n = c0 := by
    show c0 / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n = c0
    exact div_mul_cancel₀ _ (pow_ne_zero _ hne)
  rw [e1]

private theorem exists_extendedModelToField_eq_of_mem_monoidTermAlgebra (z : K)
    (hz : z ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e (standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) y W) :
    ∃ p, extendedModelToField k (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer) e y W p = z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨q, hq, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩
    · exact exists_extendedModelToField_eq_monomialTerm vk h e y W q hq
    · exact ⟨X (Sum.inl j), extendedModelToField_X _ e y W _⟩
    · exact ⟨X (Sum.inr l), extendedModelToField_X _ e y W _⟩
  | algebraMap a => exact ⟨algebraMap _ _ a, AlgHom.commutes _ a⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩

private theorem monomialTerm_one_single_eq (i : Fin r) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e ((1 : k), (Pi.single i (1 : ℤ) : Fin r → ℤ)) = e i := by
  show algebraMap k K 1 * ((∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j : Kˣ) : K) = e i
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one, map_one, one_mul]

end

theorem logChartRingIsoStandardModel : LogChartRingIsoStandardModel.{u} := by
  intro k _ vk _ _ h K _ _ r c d e y W hind
  have hϖ : (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer) ≠ 0 := fun h0 =>
    (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)) (congrArg Subtype.val h0)
  have hinj := extendedModelToField_injective (k := k) (O := vk.integer) Subtype.val_injective _ hϖ e y W hind
  refine ⟨AlgEquiv.ofBijective
    ((extendedModelToField k (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer) e y W).codRestrict _ (extendedModelToField_mem_monoidTermAlgebra vk h e y W))
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun z => ?_⟩, fun i => ?_, fun j => ?_, fun l => ?_⟩
  · obtain ⟨p, hp⟩ := exists_extendedModelToField_eq_of_mem_monoidTermAlgebra vk h e y W z.1 z.2
    exact ⟨p, Subtype.ext hp⟩
  · show extendedModelToField k (⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, h⟩ : vk.integer) e y W (C (Ideal.Quotient.mk _ (X i.succ))) = e i
    rw [extendedModelToField_C_mk, mvPolynomialToLaurent_X_succ, laurentEval_single, monomialTerm_one_single_eq]
  · exact extendedModelToField_X _ e y W (Sum.inl j)
  · exact extendedModelToField_X _ e y W (Sum.inr l)

end Desingularization.SemistableReduction.LevelIdeals
