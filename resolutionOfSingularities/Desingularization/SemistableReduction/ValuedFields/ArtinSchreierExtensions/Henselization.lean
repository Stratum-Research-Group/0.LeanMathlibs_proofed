import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationClosure
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.NewtonPolygon
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicClosureValuation
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

theorem henselization_isHenselian {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : trivialValuation k Ω w) : HenselizationUniversalProperty k Ω w :=
  HenselizationClosure.henselization_isHenselian_of_closure w

theorem newtonPolygon_slopes_eq_valuation_roots {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : trivialValuation k Ω w) : NewtonPolygon Ω w :=
  HenselizationClosure.newtonPolygon_slopes_of_roots w

theorem exists_extension_algebraicClosure {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : trivialValuation k Ω w) : AlgebraicClosureExtension k Ω w :=
  HenselizationClosure.valuation_extension_algebraicClosure w

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
