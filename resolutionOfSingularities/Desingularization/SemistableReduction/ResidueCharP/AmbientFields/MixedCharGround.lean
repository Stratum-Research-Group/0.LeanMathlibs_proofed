import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CharacteristicSplitting
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormDescent
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

class MixedCharGround {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop where
  char0 : CharZero g.Eb
  openE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE

attribute [instance] MixedCharGround.char0

def ForallAmbientFieldOfMixedCharGround (X : AmbientStatement.{u}) : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [MixedCharGround g]
    (e : ℝ) (κ : Type u) [Field κ] [Algebra kk κ] [IsAlgClosed κ] [CharP κ p] [PerfectRing κ p] [TeichmullerExpansion.TeichmullerSeries.NormedFieldModel p e κ] [IsUltrametricDist (TeichmullerExpansion.TeichmullerSeries p e κ)]
    [Algebra g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ)], 0 < e → ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ → IsMixedCharHahnEmbedding g p e κ → X kk g (TeichmullerExpansion.TeichmullerSeries p e κ) p

def CorankInductionStepAtMixedCharGrounds : Prop := ForallAmbientFieldOfMixedCharGround.{u} fun _ _ g Ω _ _ _ _ => CorankInductionStep g.Eb Ω

end Desingularization.SemistableReduction.LevelIdeals
