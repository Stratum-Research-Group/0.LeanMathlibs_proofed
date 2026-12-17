import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CotangentSpaceDerivations
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisLift
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSeriesDerivation
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem exists_isResiduePBasisLift_isPBasis (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K]
    (z : Subalgebra k K) [IsLocalRing z] (hz : IsPoint z) :
    ∃ (d' : ℕ) (w : Fin d' → z), IsResiduePBasisLift z (fun i => (w i : K)) ∧
      Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar K) (fun i => IsLocalRing.residue z (w i)) := by
  obtain ⟨-, -, -, -, -, -, hess⟩ := hB.pt hz
  have : Algebra.FiniteType z (IsLocalRing.ResidueField z) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId z _) IsLocalRing.residue_surjective
  have : Algebra.EssFiniteType z (IsLocalRing.ResidueField z) := Algebra.EssFiniteType.of_finiteType _ _
  have : Algebra.EssFiniteType k (IsLocalRing.ResidueField z) := Algebra.EssFiniteType.comp k z _
  have hpk : 1 < ringExpChar k := Desingularization.LogResolution.FFiniteCharPos.pos
  have hKk : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  have hκk : ringExpChar (IsLocalRing.ResidueField z) = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k _
  haveI : Fact (ringExpChar K).Prime := ⟨hKk ▸ (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).1⟩
  haveI : CharP k (ringExpChar k) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).2
  haveI : CharP (IsLocalRing.ResidueField z) (ringExpChar K) := by
    rw [hKk]; exact charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField z)).injective _
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast (k := k) (K := IsLocalRing.ResidueField z)
  obtain ⟨-, t, ht⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k _ d hd
  let L : (IsLocalRing.ResidueField z) → z := Function.surjInv IsLocalRing.residue_surjective
  have hL : ∀ x, IsLocalRing.residue z (L x) = x :=
    fun x => Function.surjInv_eq IsLocalRing.residue_surjective x
  have ht' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar K) t := by rw [hKk, ← hκk]; exact ht
  have e : (fun i => IsLocalRing.residue z (L (t i))) = t := funext fun i => hL (t i)
  refine ⟨d + Desingularization.LogResolution.FFiniteRings.PDegree.pDegree k, fun i => L (t i), ?_, by rw [e]; exact ht'⟩
  refine ExistsHomogeneousLogCoord.isResiduePBasisLift_of_isPBasis_residue z _ (fun i => (L (t i)).2) ?_
  have e' : (fun i => IsLocalRing.residue z ⟨(L (t i) : K), (L (t i)).2⟩) = t :=
    funext fun i => hL (t i)
  rw [e']; exact ht'

theorem charP_ringExpChar_and_prime {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]
    (z : Subalgebra k K) [IsLocalRing z] (σ : Type) :
    CharP z (ringExpChar K) ∧
      CharP (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z))) (ringExpChar K) ∧
      (ringExpChar K).Prime := by
  have hpk : 1 < ringExpChar k := Desingularization.LogResolution.FFiniteCharPos.pos
  have hKk : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  haveI : CharP k (ringExpChar k) := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).2
  have hz : CharP z (ringExpChar K) := by
    rw [hKk]; exact charP_of_injective_algebraMap (algebraMap k z).injective _
  haveI hκ : CharP (IsLocalRing.ResidueField z) (ringExpChar K) := by
    rw [hKk]; exact charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField z)).injective _
  haveI hM : CharP (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ringExpChar K) :=
    charP_of_injective_algebraMap
      (algebraMap (IsLocalRing.ResidueField z) (MvPowerSeries σ (IsLocalRing.ResidueField z))).injective _
  refine ⟨hz, ?_, hKk ▸ (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hpk).1⟩
  exact charP_of_injective_algebraMap
    (IsFractionRing.injective (MvPowerSeries σ (IsLocalRing.ResidueField z))
      (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z)))) _

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
