import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

def IsToroidalChartWithData (L₀ : DiscreteSubfieldOver g B) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] (A' : Subalgebra L₀.valuation.integer Ks) {r s m : ℕ}
    (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → Ksˣ) (z : Fin s → Ks) : Prop :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ (m = 0 → r = 0) ∧
    (∃ h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks) ≤ A',
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks)) A' h) ∧
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L₀.E) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks)

abbrev uniformizer (L₀ : DiscreteSubfieldOver g B) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] : Ks := algebraMap L₀.E Ks L₀.subfieldUniformizer
end

end Desingularization.SemistableReduction.LevelIdeals
