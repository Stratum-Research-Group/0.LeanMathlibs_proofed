import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.SpectralValuationOnAlgClosure
noncomputable section

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {O : Type u} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra k O]

theorem exists_valuedGround_of_completeValuedFieldWithParameter (B : CompleteValuedFieldWithParameter k (FractionRing O)) (ϖ : O) (hϖ : Irreducible ϖ)
    (ht : B.t = algebraMap O (FractionRing O) ϖ)
    (hO1 : ∀ a : O, ‖B.ι (algebraMap O (FractionRing O) a)‖ ≤ 1)
    (hO2 : ∀ a : O, ‖B.ι (algebraMap O (FractionRing O) a)‖ < 1 ↔ a ∈ IsLocalRing.maximalIdeal O)
    (hO3 : ∀ f : FractionRing O, ‖B.ι f‖ ≤ 1 → ∃ a : O, algebraMap O (FractionRing O) a = f)
    (hfg : ∃ s : Finset (FractionRing O), (⊤ : IntermediateField k (FractionRing O)) = IntermediateField.adjoin k (s : Set (FractionRing O)))
    (htr : ∀ x : FractionRing O, IsAlgebraic (IntermediateField.adjoin k {B.t}) x) :
    ∃ (g : ValuedGround k) (ι : O →ₐ[k] g.Eb), Function.Injective ι ∧
      (∀ x : g.Eb, x ∈ g.E₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b) ∧
      (∀ a : O, g.vE (ι a) ≤ 1 ∧ (g.vE (ι a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal O)) ∧
      (∀ x ∈ g.E₀, g.vE x ≤ 1 → ∃ a : O, ι a = x) ∧
      ∃ ϖ : O, Irreducible ϖ ∧ ι ϖ = g.π := by
  refine ⟨valuedGroundOfFG B hfg htr,
    (IsScalarTower.toAlgHom k (FractionRing O) (FunctionFieldAlgClosure (FractionRing O))).comp
      (IsScalarTower.toAlgHom k O (FractionRing O)),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (algebraMap (FractionRing O) (FunctionFieldAlgClosure (FractionRing O))).injective.comp
      (IsFractionRing.injective O (FractionRing O))
  · intro x
    constructor
    · intro hx
      obtain ⟨r, rfl⟩ := mem_baseFieldRange.1 hx
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) r
      exact ⟨a, b, nonZeroDivisors.ne_zero hb, map_div₀ _ _ _⟩
    · rintro ⟨a, b, -, rfl⟩
      exact mem_baseFieldRange.2 ⟨algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b,
        map_div₀ _ _ _⟩
  · intro a
    have e : ((spectralValuation B (algebraMap (FractionRing O) (FunctionFieldAlgClosure (FractionRing O))
        (algebraMap O (FractionRing O) a)) : ℝ≥0) : ℝ) =
        ‖B.ι (algebraMap O (FractionRing O) a)‖ := spectralValuation_algebraMap B _
    constructor
    · show spectralValuation B (algebraMap (FractionRing O) (FunctionFieldAlgClosure (FractionRing O))
        (algebraMap O (FractionRing O) a)) ≤ 1
      rw [← NNReal.coe_le_coe, e, NNReal.coe_one]
      exact hO1 a
    · show spectralValuation B (algebraMap (FractionRing O) (FunctionFieldAlgClosure (FractionRing O))
        (algebraMap O (FractionRing O) a)) < 1 ↔ _
      rw [← NNReal.coe_lt_coe, e, NNReal.coe_one]
      exact hO2 a
  · intro x hx hle
    obtain ⟨r, rfl⟩ := mem_baseFieldRange.1 hx
    have hle' : spectralValuation B (algebraMap (FractionRing O) (FunctionFieldAlgClosure (FractionRing O)) r) ≤ 1 := hle
    rw [← NNReal.coe_le_coe, spectralValuation_algebraMap, NNReal.coe_one] at hle'
    obtain ⟨a, rfl⟩ := hO3 r hle'
    exact ⟨a, rfl⟩
  · refine ⟨ϖ, hϖ, ?_⟩
    show algebraMap (FractionRing O) (FunctionFieldAlgClosure (FractionRing O)) (algebraMap O (FractionRing O) ϖ) =
      algebraMap (FractionRing O) (FunctionFieldAlgClosure (FractionRing O)) B.t
    rw [ht]

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField
