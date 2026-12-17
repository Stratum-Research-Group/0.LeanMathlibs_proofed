import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GeometricRegularityCriteria
universe u

open TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity

theorem isNoetherianRing_of_faithfullyFlat (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsNoetherianRing B] : IsNoetherianRing A := by
  have hB : WellFoundedGT (Ideal B) := isNoetherian_iff'.1 (isNoetherianRing_iff.1 inferInstance)
  have hm : StrictMono (fun I : Ideal A => I.map (algebraMap A B)) := by
    intro I J hIltJ
    refine lt_of_le_of_ne (Ideal.map_mono hIltJ.le) ?_
    intro h
    exact hIltJ.ne (Ideal.map_injective_of_faithfullyFlat (A := A) (B := B) h)
  exact isNoetherianRing_iff.2 (isNoetherian_iff'.2 hm.wellFoundedGT)

theorem isRegularRing_of_faithfullyFlat (hD : RegularOfFlatLocalHom.{u}) (A B : Type u) [CommRing A]
    [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] [IsRegularRing B] : IsRegularRing A := by
  have := isNoetherianRing_of_faithfullyFlat A B
  rw [isRegularRing_iff]
  intro P hP
  obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B) ⟨P, hP⟩
  have hPQ : P = q.asIdeal.comap (algebraMap A B) := (congrArg PrimeSpectrum.asIdeal hq).symm
  have hf : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have hg := RingHom.Flat.localRingHom hf q.asIdeal P hPQ
  let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime q.asIdeal) :=
    (Localization.localRingHom P q.asIdeal (algebraMap A B) hPQ).toAlgebra
  have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime q.asIdeal) := hg
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime q.asIdeal)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  exact hD (Localization.AtPrime P) (Localization.AtPrime q.asIdeal)
    (IsRegularRing.isRegularLocalRing_localization q.asIdeal)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity
