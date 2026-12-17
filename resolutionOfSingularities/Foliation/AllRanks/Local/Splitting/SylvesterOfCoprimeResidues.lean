import Foliation.AllRanks.Local.Splitting.AlgebroidModules
import Foliation.AllRanks.Local.SplittingOperator.ResidualSylvesterInjectivity

universe u

namespace Foliation.AllRanks.Local.Splitting

open Statement Polynomial

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem sylv_of_isCoprimeResidue {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} (h1 : IsIntegralMatrix A₁) (h2 : IsIntegralMatrix A₂)
    (P₁ P₂ : Polynomial Ω) (hP₂ : IsIntegralPoly P₂) (hc : IsCoprimeResidue P₁ P₂)
    (h1s : IsSmallMatrix (aeval A₁ P₁)) (h2s : IsSmallMatrix (aeval A₂ P₂)) : ResidualSylvesterInjective A₁ A₂ := by
  obtain ⟨a, b, ha, hb, hab⟩ := hc
  exact Foliation.AllRanks.Local.SplittingOperator.residualSylvesterInjective_of_bezout h1 h2 P₁ P₂ a b hP₂ ha hb h1s h2s hab

theorem sylv_of_isCoprimeResidue' {A₁ : Matrix m m Ω} {A₂ : Matrix n n Ω} (h1 : IsIntegralMatrix A₁) (h2 : IsIntegralMatrix A₂)
    (P₁ P₂ : Polynomial Ω) (hP₁ : IsIntegralPoly P₁) (hc : IsCoprimeResidue P₁ P₂)
    (h1s : IsSmallMatrix (aeval A₁ P₁)) (h2s : IsSmallMatrix (aeval A₂ P₂)) : ResidualSylvesterInjective A₂ A₁ := by
  obtain ⟨a, b, ha, hb, hab⟩ := hc
  refine Foliation.AllRanks.Local.SplittingOperator.residualSylvesterInjective_of_bezout h2 h1 P₂ P₁ b a hP₁ hb ha h2s h1s ?_
  intro i; rw [add_comm]; exact hab i

end Foliation.AllRanks.Local.Splitting
