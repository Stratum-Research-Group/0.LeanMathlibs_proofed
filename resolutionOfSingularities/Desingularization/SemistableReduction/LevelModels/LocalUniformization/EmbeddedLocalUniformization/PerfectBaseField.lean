import Mathlib

namespace Desingularization.SemistableReduction.TerminalPresentations

class PerfectBaseField (k : Type*) [Field k] : Prop where
  perfect : PerfectField k

instance (priority := 90) PerfectBaseField.instPerfectField (k : Type*) [Field k] [h : PerfectBaseField k] :
    PerfectField k := h.perfect

instance (priority := 90) PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed (k : Type*) [Field k] [IsAlgClosed k] :
    PerfectBaseField k :=
  ⟨inferInstance⟩

theorem PerfectBaseField.of_perfectField (k : Type*) [Field k] [PerfectField k] : PerfectBaseField k :=
  ⟨inferInstance⟩

end Desingularization.SemistableReduction.TerminalPresentations
