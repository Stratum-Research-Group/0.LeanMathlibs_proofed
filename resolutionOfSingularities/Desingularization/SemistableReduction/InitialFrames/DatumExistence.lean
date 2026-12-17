import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.SeparableRelationGenerators
import Desingularization.SemistableReduction.InitialFrames.BoundedDegreeRelations
universe u

namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

theorem existsSeparableRelationGenerators_of_restrictionIsometric {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRF : RestrictionIsometric k p) : ExistsSeparableRelationGenerators k p := by
  intro K P _ _ _ _ _ η n n' j m T hfin
  have hR := hRF K P η n n' j m T hfin
  exact SeparableRelations.exists_isSeparableRelationGenerators T hfin hR.1 hR.2.2.1

theorem datumExists_of_restrictionIsometric {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRF : RestrictionIsometric k p) (κ : DiscQuotientKind) : DatumExists k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hFr hs Y F
  obtain ⟨r, b, hb⟩ := existsSeparableRelationGenerators_of_restrictionIsometric hRF K P η n 0 j (n - j) Y.T hFr.vff.1
  exact SeparableRelations.nonempty_framedDatum_of_isSeparableRelationGenerators Y.T.toTangentSetting F b hb

end Desingularization.SemistableReduction.AffinoidFrames
