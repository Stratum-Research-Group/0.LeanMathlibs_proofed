import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.GenericActionMatrix
universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma charP_residueField : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') p := by
  have hp := (Fact.out : p.Prime)
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h0 : ((p : integers U) : U.K') = 0 := by
    push_cast
    exact CharP.cast_eq_zero _ p
  have h1 : (p : integers U) = 0 := Subtype.ext h0
  rw [← map_natCast (IsLocalRing.residue (integers U)) p, h1, map_zero]

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
