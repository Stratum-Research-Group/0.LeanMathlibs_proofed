import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularLocalFibersOfSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PushoutFiberRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularityDescent
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularParameterExtension
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LinearIndependentCotangent
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsCartier
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace RegularParameterDescent

section

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]

theorem exists_span_singleton_eq_of_radical_map_eq_span [IsRegularLocalRing B] (hFib : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasRegularLocalFibers (algebraMap A B))
    (I : Ideal A) (hI : I.radical = I) (r : B) (hrm : r ∈ maximalIdeal B)
    (hr2 : r ∉ maximalIdeal B ^ 2)
    (hrad : (I.map (algebraMap A B)).radical = Ideal.span {r}) :
    ∃ s : A, I = Ideal.span {s} ∧ ∃ c : B, IsUnit c ∧ algebraMap A B s = c * r := by
  classical
  have hFF : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hAreg : IsRegularLocalRing A := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.regularOfFlatLocalHom A B inferInstance
  have hQp : (Ideal.span {r} : Ideal B).IsPrime := by
    have : IsRegularLocalRing (B ⧸ Ideal.span ({r} : Set B)) :=
      IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hrm hr2
    rw [← Ideal.Quotient.isDomain_iff_prime]; exact IsRegularLocalRing.isDomain _
  have hr0 : r ≠ 0 := by rintro rfl; exact hr2 (Ideal.zero_mem _)
  have hcomap : (Ideal.span {r} : Ideal B).comap (algebraMap A B) = I := by
    rw [← hrad, Ideal.comap_radical, Ideal.comap_map_eq_self_of_faithfullyFlat, hI]
  have hIp : I.IsPrime := hcomap ▸ Ideal.comap_isPrime _ _
  have hIne : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.map_bot, Ideal.radical_bot_of_isReduced] at hrad
    exact hr0 (Ideal.span_singleton_eq_bot.mp hrad.symm)
  have hlies : (Ideal.span {r} : Ideal B).LiesOver I := ⟨hcomap.symm⟩
  have hQht : (Ideal.span {r} : Ideal B).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {r}) _
      (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
  have hIhtle : I.height ≤ 1 := by
    have := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown I (Ideal.span {r} : Ideal B)
    calc I.height ≤ (Ideal.span {r} : Ideal B).height := by rw [this]; exact le_self_add
      _ ≤ 1 := hQht
  have hIht : I.height = 1 := by
    refine le_antisymm hIhtle ?_
    have h := Ideal.height_add_one_le_of_lt_of_isPrime (I := (⊥ : Ideal A)) (J := I)
      (bot_lt_iff_ne_bot.mpr hIne)
    simpa using h
  have hUFD : UniqueFactorizationMonoid A := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing A).2
  have hpr : I.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hIht
  set s := Submodule.IsPrincipal.generator I with hsdef
  have hIs : I = Ideal.span {s} := (Ideal.span_singleton_generator I).symm
  refine ⟨s, hIs, ?_⟩
  have hs0 : s ≠ 0 := fun h => hIne (by rw [hIs, h, Ideal.span_singleton_eq_bot])
  have hsQ : algebraMap A B s ∈ Ideal.span {r} := by
    rw [← Ideal.mem_comap, hcomap, hIs]; exact Ideal.mem_span_singleton_self s
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hsQ
  have hb0 : b ≠ 0 := by
    rintro rfl; apply hs0; apply hinj; rw [← hb]; simp
  have hbQ : b ∉ Ideal.span {r} := by
    have := hQp
    have hF := hFib (Ideal.span ({r} : Set B))
    rw [hcomap, hIs, Ideal.map_span, Set.image_singleton, RingHom.comp_apply, ← hb, map_mul] at hF
    set L := Localization.AtPrime (Ideal.span ({r} : Set B))
    have hLd : IsDomain L := IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span ({r} : Set B)))
    have hLi : Function.Injective (algebraMap B L) :=
      IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span ({r} : Set B)))
    have hdom : IsDomain (L ⧸ Ideal.span {algebraMap B L b * algebraMap B L r}) :=
      IsRegularLocalRing.isDomain _
    have hP := (Ideal.Quotient.isDomain_iff_prime _).1 hdom
    have hbL : algebraMap B L b ≠ 0 := fun h => hb0 (hLi (by rw [h, map_zero]))
    have hrL : algebraMap B L r ≠ 0 := fun h => hr0 (hLi (by rw [h, map_zero]))
    rcases hP.mem_or_mem (Ideal.mem_span_singleton_self _) with h | h
    · exfalso
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
      have h1 : c * algebraMap B L r = 1 := by
        have h2 : algebraMap B L b * (c * algebraMap B L r - 1) = 0 := by linear_combination hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hbL)
      have hu : IsUnit (algebraMap B L r) := ⟨⟨_, c, by rw [mul_comm]; exact h1, h1⟩, rfl⟩
      rw [IsLocalization.AtPrime.isUnit_to_map_iff L (Ideal.span ({r} : Set B))] at hu
      exact hu (Ideal.mem_span_singleton_self r)
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
      have h1 : c * algebraMap B L b = 1 := by
        have h2 : algebraMap B L r * (c * algebraMap B L b - 1) = 0 := by linear_combination hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hrL)
      have hu : IsUnit (algebraMap B L b) := ⟨⟨_, c, by rw [mul_comm]; exact h1, h1⟩, rfl⟩
      rwa [IsLocalization.AtPrime.isUnit_to_map_iff L (Ideal.span ({r} : Set B))] at hu
  refine ⟨b, ?_, hb.symm⟩
  by_contra hbu
  have hUniqueFactorizationMonoid : UniqueFactorizationMonoid B := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing B).2
  obtain ⟨q, hq, hqb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb0
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hqI : (Ideal.span {q} : Ideal B).IsPrime := (Ideal.span_singleton_prime hqp.ne_zero).2 hqp
  have hmap : I.map (algebraMap A B) ≤ Ideal.span {q} := by
    rw [hIs, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton, ← hb]
    exact Dvd.dvd.mul_right hqb r
  have hrq : r ∈ Ideal.span {q} := by
    have h1 : (I.map (algebraMap A B)).radical ≤ Ideal.span {q} :=
      (Ideal.radical_mono hmap).trans_eq hqI.radical
    rw [hrad] at h1; exact h1 (Ideal.mem_span_singleton_self r)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hrq
  have hrp : Prime r := (Ideal.span_singleton_prime hr0).1 hQp
  rcases hrp.irreducible.isUnit_or_isUnit hc with h | h
  · exact hq.not_isUnit h
  · apply hbQ
    rw [Ideal.mem_span_singleton]
    have hrq' : r ∣ q := (h.dvd_mul_right).mp (hc ▸ dvd_refl r)
    exact dvd_trans hrq' hqb

theorem isRegularLocalRing_closedFiber_of_hasRegularLocalFibers (hFib : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasRegularLocalFibers (algebraMap A B)) :
    IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
  have hQ := hFib (maximalIdeal B)
  have hcm : (maximalIdeal B).comap (algebraMap A B) = maximalIdeal A :=
    ((local_hom_TFAE (algebraMap A B)).out 1 5).mp (inferInstance : IsLocalHom (algebraMap A B))
  rw [hcm] at hQ
  let e := IsLocalization.atUnits B (maximalIdeal B).primeCompl
    (S := Localization.AtPrime (maximalIdeal B))
    (fun y hy => (IsUnit.mem_submonoid_iff y).mpr (by by_contra h; exact hy h))
  refine IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv
    ((maximalIdeal A).map (algebraMap A B))
    ((maximalIdeal A).map ((algebraMap B (Localization.AtPrime (maximalIdeal B))).comp (algebraMap A B)))
    e.toRingEquiv ?_).symm
  rw [Ideal.map_map]
  congr 1

theorem mem_maximalIdeal_and_isPrime_of_isRegularParameterSystem {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ} {x : Fin n → R}
    (hx : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n x) (i : Fin n) :
    x i ∈ maximalIdeal R ∧ x i ∉ maximalIdeal R ^ 2 ∧ (Ideal.span ({x i} : Set R)).IsPrime := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependentCotangent_of_isRegularParameterSystem x hx
  have hli := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependent_toCotangent_iff x hI.1).mpr hI
  exact ⟨hI.1 i, IsRegularLocalRing.notMem_maximalIdeal_sq x hI.1 hli i,
    IsRegularLocalRing.isPrime_span_singleton x hI.1 hli i⟩

theorem isRegularLocalRing_and_exists_isRegularParameterSystem_map [IsRegularLocalRing A] (hF : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)))
    {ι : Type*} {n : ℕ} (r : Fin n → A) (hr : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A n r) (e : ι ↪ Fin n) :
    IsRegularLocalRing B ∧ ∃ (n' : ℕ) (r' : Fin n' → B) (e' : ι ↪ Fin n'),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem B n' r' ∧
      ∀ i, ((Ideal.span ({r (e i)} : Set A)).map (algebraMap A B)).radical = Ideal.span {r' (e' i)} := by
  obtain ⟨d, t, hB, hspan, hdim⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension.exists_regular_parameters_extension_of_flat hF n r hr.1 hr.2.symm
  have hr' : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem B (n + d)
      (Fin.append (fun i => algebraMap A B (r i)) t) := ⟨hspan, hdim.symm⟩
  refine ⟨hB, n + d, _, e.trans (Fin.castAddEmb d), hr', fun i => ?_⟩
  have hval : Fin.append (fun i => algebraMap A B (r i)) t ((e.trans (Fin.castAddEmb d)) i) =
      algebraMap A B (r (e i)) := by
    simp [Fin.castAddEmb]
  rw [hval, Ideal.map_span, Set.image_singleton]
  have hp := (mem_maximalIdeal_and_isPrime_of_isRegularParameterSystem hr' (Fin.castAdd d (e i))).2.2
  simp only [Fin.append_left] at hp
  exact hp.radical

theorem exists_isRegularParameterSystem_of_radical_map_eq_span [IsRegularLocalRing B] (hFib : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasRegularLocalFibers (algebraMap A B))
    {ι : Type*} [Fintype ι] {n' : ℕ} (r' : Fin n' → B)
    (hr' : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem B n' r') (e' : ι ↪ Fin n') (I : ι → Ideal A)
    (hI : ∀ i, (I i).radical = I i)
    (hrad : ∀ i, ((I i).map (algebraMap A B)).radical = Ideal.span {r' (e' i)}) :
    ∃ (n : ℕ) (r : Fin n → A) (e : ι ↪ Fin n),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A n r ∧ ∀ i, I i = Ideal.span {r (e i)} := by
  classical
  have hAreg : IsRegularLocalRing A := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.regularOfFlatLocalHom A B inferInstance
  have hmem := fun i => mem_maximalIdeal_and_isPrime_of_isRegularParameterSystem hr' (e' i)
  choose s hs c hc hsc using fun i =>
    exists_span_singleton_eq_of_radical_map_eq_span hFib (I i) (hI i) (r' (e' i)) (hmem i).1 (hmem i).2.1 (hrad i)
  set σ := Fintype.equivFin ι
  set k := Fintype.card ι
  let x : Fin k → A := fun j => s (σ.symm j)
  let y : Fin k → B := fun j => r' (e' (σ.symm j))
  have hI' := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependentCotangent_of_isRegularParameterSystem r' hr'
  have hli := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependent_toCotangent_iff r' hI'.1).mpr hI'
  have hy : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.LinearIndependentCotangent y := by
    have hym : ∀ j, y j ∈ maximalIdeal B := fun j => hI'.1 _
    refine (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependent_toCotangent_iff y hym).mp ?_
    exact hli.comp (fun j => e' (σ.symm j)) (e'.injective.comp σ.symm.injective)
  have hxm : ∀ j, x j ∈ maximalIdeal A := by
    intro j
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (algebraMap A B)]
    intro hu
    have hu' : IsUnit (c (σ.symm j) * y j) := by
      have := hsc (σ.symm j); rw [this] at hu; exact hu
    exact (IsLocalRing.mem_maximalIdeal _).mp (hy.1 j) (isUnit_of_mul_isUnit_right hu')
  have hx : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.LinearIndependentCotangent x := by
    refine ⟨hxm, fun a ha j => ?_⟩
    have hcm : (maximalIdeal B).comap (algebraMap A B) = maximalIdeal A :=
      ((local_hom_TFAE (algebraMap A B)).out 1 5).mp (inferInstance : IsLocalHom (algebraMap A B))
    have hle : (maximalIdeal A ^ 2).map (algebraMap A B) ≤ maximalIdeal B ^ 2 := by
      have h1 : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
        Ideal.map_le_iff_le_comap.mpr hcm.ge
      rw [Ideal.map_pow, pow_two, pow_two]
      exact Ideal.mul_mono h1 h1
    have h2 : algebraMap A B (∑ i, a i * x i) ∈ maximalIdeal B ^ 2 := hle (Ideal.mem_map_of_mem _ ha)
    have h3 : algebraMap A B (∑ i, a i * x i) = ∑ i, (algebraMap A B (a i) * c (σ.symm i)) * y i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hsc (σ.symm i), mul_assoc]
    rw [h3] at h2
    have h4 := hy.2 _ h2 j
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h4 ⊢
    intro hu
    exact h4 (((isUnit_map_iff (algebraMap A B) _).mpr hu).mul (hc (σ.symm j)))
  obtain ⟨l, z, hz⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.exists_isRegularParameterSystem_append x hx
  refine ⟨k + l, Fin.append x z, σ.toEmbedding.trans (Fin.castAddEmb l), hz, fun i => ?_⟩
  have hval : Fin.append x z ((σ.toEmbedding.trans (Fin.castAddEmb l)) i) = s i := by
    simp [Fin.castAddEmb, x]
  rw [hval, hs i]

end

section

theorem stalkIdeal_eq_hironakaStalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal, iSup_subtype]
  rfl

theorem stalkIdeal_vanishingIdeal_radical {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (x : X) :
    (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x).radical =
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, ← Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier.stalkIdeal_radical,
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier.radical_vanishingIdeal]

theorem stalkIdeal_vanishingIdeal_preimageCloseds {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (T : TopologicalSpace.Closeds Y) (y : Y') :
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds g T)) y =
      ((stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) (g.base y)).map (g.stalkMap y).hom).radical := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, stalkIdeal_eq_hironakaStalkIdeal, preimageCloseds,
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier.vanishingIdeal_preimage_eq_radical_comap g T,
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier.stalkIdeal_radical, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap]

theorem stalkMap_flat_and_hasRegularLocalFibers_of_isPullback (R : Type u) [CommRing R] [IsNoetherianRing R] (O : Type u) [CommRing O]
    [IsNoetherianRing O] (φ : R →+* O) (hfl : letI := φ.toAlgebra; Module.Flat R O)
    (hgr : letI := φ.toAlgebra; Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasNoetherianGeometricallyRegularFibers R O)
    (Y Y' : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of R)) (g : Y' ⟶ Y)
    (h : Y' ⟶ Spec (CommRingCat.of O)) (hpb : IsPullback g h f (Spec.map (CommRingCat.ofHom φ)))
    [LocallyOfFiniteType f] (y : Y') :
    IsNoetherianRing (Y.presheaf.stalk (g.base y)) ∧ IsNoetherianRing (Y'.presheaf.stalk y) ∧
      (g.stalkMap y).hom.Flat ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasRegularLocalFibers (g.stalkMap y).hom := by
  let := φ.toAlgebra
  obtain ⟨e, he⟩ : ∃ e : Y' ≅ pullback f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.specMap R O),
      e.hom ≫ pullback.fst f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.specMap R O) = g :=
    ⟨hpb.isoPullback, hpb.isoPullback_hom_fst⟩
  subst he
  have : Flat (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.specMap R O) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion.flat_specMap R O
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian Y' :=
    LocallyOfFiniteType.isLocallyNoetherian (e.hom ≫ pullback.snd f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.specMap R O))
  refine ⟨inferInstance, inferInstance, Flat.stalkMap _ y, ?_⟩
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.stalkMapHasRegularLocalFibersOfPullback_of_pushout Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.hasRegularLocalFibersOfPushout R O ⟨hfl, hgr⟩ Y f (e.hom.base y)
  rw [Scheme.Hom.stalkMap_comp]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion.hasRegularLocalFibers_of_ringEquiv _ (pullback.fst f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.specMap R O) |>.stalkMap
    (e.hom.base y)).hom (RingEquiv.refl _) (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv.symm
    (fun c => ?_) (fun Q _ => hF Q)
  exact ((asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv.symm_apply_apply _).symm

end

end RegularParameterDescent

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
