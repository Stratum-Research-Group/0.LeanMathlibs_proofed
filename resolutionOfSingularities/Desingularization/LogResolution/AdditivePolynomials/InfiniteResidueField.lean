import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.GenericInducedMatrix
universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma charP_normResidueField : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') p := by
  have hp := (Fact.out : p.Prime)
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h0 : ((p : subfieldIntegers U) : U.K') = 0 := by
    push_cast
    exact CharP.cast_eq_zero _ p
  have h1 : (p : subfieldIntegers U) = 0 := Subtype.ext h0
  rw [← map_natCast (IsLocalRing.residue (subfieldIntegers U)) p, h1, map_zero]

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end
