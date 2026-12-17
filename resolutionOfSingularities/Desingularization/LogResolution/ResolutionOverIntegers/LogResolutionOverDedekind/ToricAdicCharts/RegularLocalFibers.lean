import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.MaximalIdealPowFlat
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PushoutFiberRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularityDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularOfFlatFormallyEtale
import Mathlib.RingTheory.RingHom.Flat
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus

open IsLocalRing AdicCompletion CategoryTheory

universe u

theorem hasRegularLocalFibers_of_isRegularAlgebra {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.IsRegularAlgebra A B) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasRegularLocalFibers (algebraMap A B) := by
  have hpo : IsPushout (CommRingCat.ofHom (algebraMap A A)) (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (RingHom.id B)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, CommRingCat.ofHom_id]
    exact IsPushout.id_horiz _
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.hasRegularLocalFibersOfPushout A B A B (algebraMap A B) (RingHom.id B) hpo h

theorem eval_algebraMap_eq_mk {O : Type u} [CommRing O] (I : Ideal O) (n : ℕ) (o : O) :
    evalₐ I n (algebraMap O (AdicCompletion I O) o) = Ideal.Quotient.mk _ o := by
  rw [AdicCompletion.algebraMap_apply, evalₐ_of]; rfl

theorem exists_comap_eq_isRegularLocalRing_of_flat {R O : Type u} [CommRing R] [CommRing O] [IsLocalRing R] [IsLocalRing O] [IsNoetherianRing R]
    [IsNoetherianRing O] (φ : R →+* O) [IsLocalHom φ] (hf : φ.Flat)
    (happ : ∀ o : O, ∃ x : R, φ x - o ∈ maximalIdeal O ^ 2)
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.IsRegularAlgebra R (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion R))
    (p : Ideal R) [p.IsPrime] (hp : IsRegularLocalRing (Localization.AtPrime p)) :
    ∃ (w : Ideal O) (_ : w.IsPrime), w.comap φ = p ∧ IsRegularLocalRing (Localization.AtPrime w) := by
  classical
  let C := AdicCompletion (maximalIdeal O) O
  haveI : IsNoetherianRing C := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion.isNoetherianRing_adicCompletion_maximalIdeal O
  let ψ : R →+* C := (algebraMap O C).comp φ
  letI : Algebra R C := ψ.toAlgebra
  have hψ : algebraMap R C = ψ := rfl
  have hmax := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialMaximalIdeal.map_maximalIdeal_eq φ happ
  have hJ : (maximalIdeal R).map (algebraMap R C) = maximalIdeal C := by
    rw [hψ, ← Ideal.map_map, hmax, maximalIdeal_eq_map]
  haveI : IsAdicComplete ((maximalIdeal R).map (algebraMap R C)) C := by rw [hJ]; infer_instance
  have hs : ∀ (n : ℕ) (c : C), ∃ a : R, c - algebraMap R C a ∈ ((maximalIdeal R).map (algebraMap R C)) ^ n := by
    intro n c
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (evalₐ (maximalIdeal O) n c)
    obtain ⟨a, ha⟩ := exists_sub_mem_maximalIdeal_pow φ happ n o
    refine ⟨a, ?_⟩
    rw [hJ]
    have h1 : c - algebraMap O C o ∈ maximalIdeal C ^ n := by
      apply mem_maximalIdeal_pow_of_eval_eq_zero
      rw [_root_.map_sub, ← ho, eval_algebraMap_eq_mk, sub_self]
    have h2 : algebraMap O C (o - φ a) ∈ maximalIdeal C ^ n := by
      rw [maximalIdeal_eq_map, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
    have := add_mem h1 h2
    rw [hψ]
    convert this using 1
    simp only [ψ, RingHom.comp_apply, _root_.map_sub]
    ring
  have hi : ∀ (n : ℕ) (a : R), algebraMap R C a ∈ ((maximalIdeal R).map (algebraMap R C)) ^ n →
      a ∈ maximalIdeal R ^ n := by
    intro n a ha
    rw [hJ, maximalIdeal_eq_map, ← Ideal.map_pow] at ha
    apply mem_maximalIdeal_pow_of_flat φ happ hf n a
    haveI : Module.FaithfullyFlat O C := Module.FaithfullyFlat.of_flat_of_isLocalHom
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := C) (maximalIdeal O ^ n), Ideal.mem_comap]
    exact ha
  obtain ⟨e, he⟩ := exists_ringEquiv_adicCompletion (maximalIdeal R) hs hi
  have hG' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.IsRegularAlgebra R C :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion.isRegularAlgebra_of_ringEquiv (RingEquiv.refl R) e (fun a => by rw [he]; rfl) hG
  haveI : Module.Flat R C := hG'.1
  haveI : IsLocalHom (algebraMap R C) := by rw [hψ]; infer_instance
  haveI : Module.FaithfullyFlat R C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := C) p
  have hPp : P.comap (algebraMap R C) = p := hPo.over.symm
  have hfib := hasRegularLocalFibers_of_isRegularAlgebra hG' P
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime P) :=
    (Localization.localRingHom p P (algebraMap R C) hPp.symm).toAlgebra
  haveI : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  haveI : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P) :=
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) P p hPp.symm
  haveI : IsNoetherianRing (Localization.AtPrime p) := IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  haveI : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hideal : (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) =
      (P.comap (algebraMap R C)).map ((algebraMap C (Localization.AtPrime P)).comp (algebraMap R C)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hPp]
    congr 1
    ext x
    exact Localization.localRingHom_to_map p P (algebraMap R C) hPp.symm x
  have hfib' : IsRegularLocalRing (Localization.AtPrime P ⧸
      (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p) (Localization.AtPrime P))) := by
    rw [hideal]; exact hfib
  have hCP : IsRegularLocalRing (Localization.AtPrime P) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity.isRegularLocalRing_of_flat_of_closedFiber (Localization.AtPrime p) (Localization.AtPrime P) hfib' hp
  let w : Ideal O := P.comap (algebraMap O C)
  haveI hw : w.IsPrime := Ideal.comap_isPrime _ P
  refine ⟨w, hw, ?_, ?_⟩
  · show (P.comap (algebraMap O C)).comap φ = p
    rw [Ideal.comap_comap]; exact hPp
  · letI : Algebra (Localization.AtPrime w) (Localization.AtPrime P) :=
      (Localization.localRingHom w P (algebraMap O C) rfl).toAlgebra
    haveI : IsLocalHom (algebraMap (Localization.AtPrime w) (Localization.AtPrime P)) :=
      Localization.isLocalHom_localRingHom _ _ _ _
    haveI : Module.Flat (Localization.AtPrime w) (Localization.AtPrime P) :=
      RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) P w rfl
    haveI : IsNoetherianRing (Localization.AtPrime w) := IsLocalization.isNoetherianRing w.primeCompl _ inferInstance
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.regularOfFlatLocalHom (Localization.AtPrime w) (Localization.AtPrime P) hCP

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus
