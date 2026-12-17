import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RelationDefinition
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RelationIdeal
universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

theorem exists_defining_relation {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRF : ResidueFieldProperties k p) : definingRelation k p := by
  intro K P _ _ _ _ _ η n n' j m T hfin
  have hR := hRF K P η n n' j m T hfin
  exact SeparatingTranscendenceBasis.relation_eq_def T hfin hR.1 hR.2.2.1

theorem exists_approximationData {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRF : ResidueFieldProperties k p) (κ : ExtensionKind) : ChartDatumExists k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hFr hs Y F
  obtain ⟨r, b, hb⟩ := exists_defining_relation hRF K P η n 0 j (n - j) Y.T hFr.vff.1
  exact SeparatingTranscendenceBasis.exists_of_relation Y.T.toReductionSetting F b hb

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
