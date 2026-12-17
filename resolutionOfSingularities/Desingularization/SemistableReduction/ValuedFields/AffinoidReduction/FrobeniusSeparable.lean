import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeparableResidue
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield

variable {κ : Type u} [Field κ]

lemma exists_pow_separable {p : ℕ} [Fact p.Prime] (k₀ : Subfield κ) [CharP k₀ p] {t : κ}
    (ht : IsAlgebraic k₀ t) : ∃ n : ℕ, IsSeparable k₀ (t ^ p ^ n) := by
  have hirr := minpoly.irreducible ht.isIntegral
  obtain ⟨n, g, hg, hfg⟩ := Polynomial.exists_separable_of_irreducible p hirr
    (Fact.out : p.Prime).ne_zero
  refine ⟨n, ?_⟩
  have h0 : Polynomial.aeval (t ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hfg, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd _ _ h0)

lemma frobenius_separable_apply {p : ℕ} [CharP κ p] (hSeparableFrobenius : SeparableFrobenius.{u} p) (k₀ : Subfield κ) {M : ℕ}
    (xb : Fin M → κ) (t : κ) (ht : t ∈ IntermediateField.adjoin k₀ (Set.range xb))
    (hrad : ∃ e : ℕ, t ^ p ^ e ∈ k₀)
    (hN : ∀ N : ℕ, ∃ (r : ℕ) (β α : Fin r → κ), (∀ s, β s ∈ k₀) ∧
      (∀ s, α s ∈ IntermediateField.adjoin k₀ (Set.range xb)) ∧ t = ∑ s, β s * α s ^ p ^ N) :
    t ∈ k₀ := by
  set A := IntermediateField.adjoin k₀ (Set.range xb)
  have : CharP k₀ p := ((algebraMap k₀ κ).charP_iff_charP p).2 inferInstance
  have : Algebra.EssFiniteType k₀ A := IntermediateField.essFiniteType_iff.2
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range xb))
  have key := hSeparableFrobenius k₀ A ⟨t, ht⟩ ?_ ?_
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 key
    have hct : (c : κ) = t := congrArg Subtype.val hc
    rw [← hct]
    exact c.2
  · obtain ⟨e, he⟩ := hrad
    exact ⟨e, IntermediateField.mem_bot.2 ⟨⟨_, he⟩, Subtype.ext rfl⟩⟩
  · intro N
    obtain ⟨r, β, α, hβ, hα, heq⟩ := hN N
    have hsum : (⟨t, ht⟩ : A) =
        ∑ s, algebraMap k₀ A ⟨β s, hβ s⟩ * (⟨α s, hα s⟩ : A) ^ p ^ N := by
      apply Subtype.ext
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
        IntermediateField.coe_pow]
      exact heq
    rw [hsum]
    exact sum_mem fun s _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
