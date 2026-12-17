import Foliation.AllRanks.Local.TerminalCase.LocalizingElement

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Statement

theorem localizingElementExists {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] : SaturatingElementExists (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hT
  exact exists_isWeakLocalizingElement hT

end Foliation.AllRanks.Local.TerminalCase
