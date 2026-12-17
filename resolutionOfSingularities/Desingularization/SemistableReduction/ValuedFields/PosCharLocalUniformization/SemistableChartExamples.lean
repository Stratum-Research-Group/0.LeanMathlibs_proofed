import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.Examples

noncomputable abbrev exampleRelation (O : Type u) [CommRing O] (r : ℕ) (π : O) : MvPolynomial (Fin (r + 1)) O :=
  (∏ i : Fin (r + 1), (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) O)) - MvPolynomial.C π

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.Examples
