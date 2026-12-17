import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorMapLinearPart
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem taylorMapsDifferByReparam_of_taylorMapExistsUniqueAtPoint (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hTaylorPreservesMonomial : TaylorMapPreservesMonomialDivisors k) (hMonomialsMemMono : MonomialsMemMono k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) : TaylorMapsDifferByReparam k := by
  intro K _ _ π R hR hπ C C' τ τ' hτ hτ'
  classical
  obtain ⟨cc, hcc, hf⟩ := TaylorCoordinateChange.exists_taylor_eq_subst hTP hMonomialsMemMono hTaylorPreservesMonomial π R hR hπ C C' τ τ' hτ.1 hτ.2 hτ'.1 hτ'.2
  obtain ⟨cc', hcc', hf'⟩ := TaylorCoordinateChange.exists_taylor_eq_subst hTP hMonomialsMemMono hTaylorPreservesMonomial π R hR hπ C' C τ' τ hτ'.1 hτ'.2 hτ.1 hτ.2
  have ha : HasSubst cc := hasSubst_of_constantCoeff_zero fun s => (hcc s).2
  have ha' : HasSubst cc' := hasSubst_of_constantCoeff_zero fun s => (hcc' s).2
  have hid := TaylorCoordinateChange.eq_X_of_subst_taylorMap_eq C.e C.y C.W τ hτ (fun i => subst cc (cc' i))
    (fun i => constantCoeff_subst_eq_zero ha (fun s => (hcc s).2) (hcc' i).2)
    (fun f => by
      conv_lhs => rw [hf, hf']
      rw [subst_comp_subst_apply ha' ha])
  have hcard : Fintype.card (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) =
      Fintype.card (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) := by
    have : C.r + C.c + C.d = C'.r + C'.c + C'.d := Desingularization.LogResolution.FFiniteRings.PDegree.IsPDegree.unique C.dim C'.dim
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨cc, ⟨hcc, Fintype.equivOfCardEq hcard, TaylorCoordinateChange.isUnitIn_det_linearPart_of_subst_eq_X hSA R cc cc' hcc hcc' hid _⟩, hf⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
