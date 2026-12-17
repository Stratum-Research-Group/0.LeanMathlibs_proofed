import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistable
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem mvPolynomialIsRegularAtPrime : MvPolynomialIsRegularAtPrime.{u} := by
  intro k _ n 𝔭 _
  infer_instance

theorem chartLeLocalizationAt : ChartLeLocalizationAt.{u} := by
  intro k _ vk K _ _ A 𝔮 x hx
  exact Algebra.subset_adjoin (Or.inl hx)

end Desingularization.SemistableReduction.LevelIdeals
