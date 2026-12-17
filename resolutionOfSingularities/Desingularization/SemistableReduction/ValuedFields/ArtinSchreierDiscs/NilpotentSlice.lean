import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.KummerHom
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.NilpotentSubstitution
universe u

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting

theorem slice_isNilpotent {p : ℕ} [Fact p.Prime] : AdditiveCurves.nilpotentSlice.{u} p := by
  intro O _ _ _ σ _ _ v i hnil hu
  exact HigherOrderTerms.isNilpotent p v i hnil hu

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
