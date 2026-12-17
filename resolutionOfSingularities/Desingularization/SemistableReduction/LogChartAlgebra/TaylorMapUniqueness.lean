import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.SubstitutionLinearPart
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra

universe u

theorem taylorMapUniqueUpToReparametrization (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k)
    (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) : TaylorMapUniqueUpToReparametrization k := by
  intro K _ _ π R hR hπ C C' τ τ' hτ hτ'
  classical
  obtain ⟨cc, hcc, hf⟩ := TaylorCoordinateChange.exists_subst_eq_of_isLogTranslation hTP hMonoidMonomialsAreMonomial hTaylorPreservesMonomialDivisor π R hR hπ C C' τ τ' hτ.1 hτ.2 hτ'.1 hτ'.2
  obtain ⟨cc', hcc', hf'⟩ := TaylorCoordinateChange.exists_subst_eq_of_isLogTranslation hTP hMonoidMonomialsAreMonomial hTaylorPreservesMonomialDivisor π R hR hπ C' C τ' τ hτ'.1 hτ'.2 hτ.1 hτ.2
  have ha : HasSubst cc := hasSubst_of_constantCoeff_zero fun s => (hcc s).2
  have ha' : HasSubst cc' := hasSubst_of_constantCoeff_zero fun s => (hcc' s).2
  have hid := TaylorCoordinateChange.eq_X_of_subst_fixes_isTaylorMap C.e C.y C.W τ hτ (fun i => subst cc (cc' i))
    (fun i => constantCoeff_subst_eq_zero ha (fun s => (hcc s).2) (hcc' i).2)
    (fun f => by
      conv_lhs => rw [hf, hf']
      rw [subst_comp_subst_apply ha' ha])
  have hcard : Fintype.card (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) =
      Fintype.card (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) := by
    have h1 := C.dim
    have h2 := C'.dim
    have : C.r + C.c + C.d = C'.r + C'.c + C'.d := by exact_mod_cast h1.symm.trans h2
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨cc, ⟨hcc, Fintype.equivOfCardEq hcard, TaylorCoordinateChange.isUnit_det_linearCoeff_of_subst_eq_X hSA R cc cc' hcc hcc' hid _⟩, hf⟩

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
