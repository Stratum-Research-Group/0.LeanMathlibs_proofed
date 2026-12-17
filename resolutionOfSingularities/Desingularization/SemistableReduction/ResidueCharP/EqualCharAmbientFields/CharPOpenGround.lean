import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CharacteristicSplitting
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormDescent
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

abbrev CoefficientField.toAlgebra {kk : Type u} [Field kk] {g : RankOneBase kk} (s : CoefficientField g) : Algebra kk g.Eb := s.s.toAlgebra

theorem CoefficientField.algebraMap_eq_lift {kk : Type u} [Field kk] {g : RankOneBase kk} (s : CoefficientField g) :
    @algebraMap kk g.Eb _ _ s.toAlgebra = s.s := rfl

class IsCharPGroundWithMonoidFamily {kk : Type u} [Field kk] (g : RankOneBase kk) (p : ℕ) : Prop where
  charP : CharP g.Eb p
  openE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE

attribute [instance] IsCharPGroundWithMonoidFamily.charP

def IsValidOnCharPOpenGroundHahnFields (X : AmbientStatement.{u}) : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [IsCharPGroundWithMonoidFamily g p] (s : CoefficientField g)
    (κ : Type u) [Field κ] [Algebra kk κ] [IsAlgClosed κ] [Algebra g.Eb (RealHahnSeriesField κ)],
    ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ → IsHahnEmbedding g s κ → X kk g (RealHahnSeriesField κ) p

def CorankInductionStepOnCharPGroundsWithMonoidFamily : Prop := IsValidOnCharPOpenGroundHahnFields.{u} fun _ _ g Ω _ _ _ _ => CorankInductionStep g.Eb Ω

end Desingularization.SemistableReduction.LevelIdeals
