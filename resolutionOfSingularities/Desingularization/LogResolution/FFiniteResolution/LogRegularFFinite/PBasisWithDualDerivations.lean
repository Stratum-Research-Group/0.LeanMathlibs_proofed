import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.WallRelativeEquivalence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

universe u

theorem exists_pBasisWithDualDerivations (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : ExistsPBasisWithDualDerivations k := by
  intro K _ _ hK
  have hpc := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  have : Fact (ringExpChar k).Prime := ⟨hpc.1⟩
  have : CharP k (ringExpChar k) := hpc.2
  have he := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (ringExpChar k) k
    (Desingularization.LogResolution.FrobeniusFinite.finite_frobenius_of_charP k _)).1
  obtain ⟨e, hs⟩ := he
  obtain ⟨s, hsB⟩ := hs
  have : Algebra.EssFiniteType k K := hK
  obtain ⟨d, hdd⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast (k := k) (K := K)
  have hP := Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k K d hdd
  refine ⟨e, s, fun m => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation hsB m, d + Desingularization.LogResolution.FFiniteRings.PDegree.pDegree k, ?_⟩
  refine ⟨hsB, ?_, ?_⟩
  · intro m m'
    rw [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dualDerivation_apply_basis hsB m' m]
    by_cases h : m = m'
    · subst h
      simp
    · simp [h, Ne.symm h]
  · first
    | exact hP
    | exact hP.2

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
