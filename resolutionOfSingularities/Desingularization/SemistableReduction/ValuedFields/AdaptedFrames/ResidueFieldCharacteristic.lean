import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CocycleInvariantField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.PerfectBaseField.FiniteSeparableExtension
universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma residueField_charP : CharP (residue U.K') p := by
  have hp := (Fact.out : p.Prime)
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h0 : ((p : integralStalk U) : U.K') = 0 := by
    push_cast; exact CharP.cast_eq_zero _ p
  have h1 : (p : integralStalk U) = 0 := Subtype.ext h0
  rw [← map_natCast (IsLocalRing.residue (integralStalk U)) p, h1, map_zero]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
