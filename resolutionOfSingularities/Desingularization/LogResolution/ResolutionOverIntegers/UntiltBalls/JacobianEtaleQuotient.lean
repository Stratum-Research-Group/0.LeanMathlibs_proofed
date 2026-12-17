import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayGradedRing

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open MvPolynomial Algebra

section
variable {P : Type*} [CommRing P] {N : ℕ} (f : Fin N → MvPolynomial (Fin N) P)

abbrev QuotRelations := MvPolynomial (Fin N) P ⧸ Ideal.span (Set.range f)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
