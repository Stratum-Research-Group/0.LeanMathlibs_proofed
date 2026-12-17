import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LaurentMonomialUnits
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.SpanImageOfParameters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResidueMapExistence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialArithmetic
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.HeightOneLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ResidueAlgHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open IsLocalRing
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def parameterCoords {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) : Fin (C.r + C.c) → R :=
  Fin.append (fun i => ⟨C.e i, (baseUnits_mem_nonUnitsIn C hC i).1⟩) (fun l => ⟨C.y l, (freeParams_mem_nonUnitsIn C l).1⟩)

theorem coe_comp_parameterCoords {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) :
    ((↑) : R → K) ∘ parameterCoords C hC = Fin.append (fun i => (C.e i : K)) C.y := by
  funext m
  induction m using Fin.addCases with
  | left i => simp [parameterCoords, Fin.append_left]
  | right l => simp [parameterCoords, Fin.append_right]

theorem span_range_parameterCoords_eq_maximalIdeal {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hC : IsSimpleNormalCrossings C) [IsLocalRing R] :
    Ideal.span (Set.range (parameterCoords C hC)) = maximalIdeal R := by
  have h1 := nonUnitsIn_eq_spanIn_baseUnits_freeParams C hC
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.nonUnitsIn_eq_image_maximalIdeal R, ← range_finAppend, ← coe_comp_parameterCoords C hC, Set.range_comp,
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.spanIn_image_coe] at h1
  exact SetLike.coe_injective ((Set.image_injective.2 Subtype.coe_injective) h1).symm

theorem ringKrullDim_eq_numMonomials_add_numFreeParams [Desingularization.LogResolution.FFiniteCharPos k] (hDP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint k) {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)
    (hR : IsPoint R) [IsLocalRing R] : ringKrullDim R = (C.r + C.c : ℕ) := by
  have hp : 1 < ringExpChar K := C.dim.1
  have hκ := Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.hasPDegree_residueField_of_isResiduePBasisLift (R := R) C.W C.res hp
  obtain ⟨-, -, -, -, hfr, -, hEssFiniteType⟩ := (subalgebraSpec_properties k).pt hR
  haveI := hEssFiniteType
  haveI := hfr
  haveI : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
  haveI : Algebra.EssFiniteType k (ResidueField R) :=
    inferInstanceAs (Algebra.EssFiniteType k (R ⧸ maximalIdeal R))
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast (k := k) (K := K)
  obtain ⟨h, d', hdim, hd', hsum⟩ := hDP K R n hR hn
  obtain ⟨d1, hd1, e1⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_iff_exists_trdeg_eq.1 C.dim
  obtain ⟨d2, hd2, e2⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_iff_exists_trdeg_eq.1 hκ
  have h1 : d1 = n := by exact_mod_cast hd1.symm.trans hn
  have h2 : d2 = d' := by exact_mod_cast hd2.symm.trans hd'
  rw [hdim]
  congr 1
  omega

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
