import Mathlib

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def SpecialFiberDimensionFormula : Prop :=
  ∀ (O A F K : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [IsDomain A] [Algebra O A]
    [Algebra.FiniteType O A] [Field F] [Field K] [Algebra O F] [IsFractionRing O F] [Algebra A K] [IsFractionRing A K]
    [Algebra F K] [Algebra O K] [IsScalarTower O F K] [IsScalarTower O A K] (ϖ : O), Irreducible ϖ →
    ∀ (𝔭 : Ideal A) [𝔭.IsPrime], algebraMap O A ϖ ∈ 𝔭 → ∀ n : ℕ, Algebra.trdeg F K = n →
    ∃ (h d : ℕ) (W : Fin d → A),
      (∀ P : MvPolynomial (Fin d) O, MvPolynomial.aeval W P ∈ 𝔭 → ∀ m, P.coeff m ∈ Ideal.span {ϖ}) ∧
      (∀ f : A, ∃ P : MvPolynomial (Option (Fin d)) O, (∃ m, P.coeff m ∉ Ideal.span {ϖ}) ∧
        MvPolynomial.aeval (fun o => Option.elim o f W) P ∈ 𝔭) ∧
      h + d = n ∧
      ringKrullDim (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap A (Localization.AtPrime 𝔭) (algebraMap O A ϖ)}) = h

end Desingularization.SemistableReduction.LevelIdeals
