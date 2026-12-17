import Desingularization.FunctorialResolution.Ingredients.LocalCentersAndGlobalCenters
import Desingularization.FunctorialResolution.RegularLocus
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.InitialTowerRule

theorem isBlowup_id_top (X : Scheme.{u}) : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (𝟙 X) (⊤ : X.IdealSheafData) := by
  refine ⟨?_, fun W g _ => ⟨g, Category.comp_id g, fun h hh => by simpa using hh⟩⟩
  rw [Scheme.IdealSheafData.comap_id]
  intro x
  obtain ⟨U, hU, hxU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨⟨U, hU⟩, 1, hxU, one_mem _, ?_⟩
  simp [Scheme.IdealSheafData.ideal_top]

theorem isRegularLocalRing_localization_minimal {A : Type u} [CommRing A] [IsReduced A] [IsNoetherianRing A] (q : Ideal A)
    [q.IsPrime] (hq : q ∈ (⊥ : Ideal A).minimalPrimes) : IsRegularLocalRing (Localization.AtPrime q) := by
  have hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = ⊥ := by
    have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime q) q ⊥ hq
    rw [Ideal.map_bot, Localization.AtPrime.map_eq_maximalIdeal] at h
    rw [← h]
    simpa [nilradical] using nilradical_eq_zero (Localization.AtPrime q)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hm, Submodule.spanFinrank_bot]
  exact_mod_cast ringKrullDim_nonneg_of_nontrivial

private theorem isRegularLocalRing_of_isLocalization_atPrime {R S : Type*} [CommRing R] [CommRing S]
    {_ : Algebra R S} (q : Ideal R) [q.IsPrime] [IsRegularLocalRing (Localization.AtPrime q)]
    (_ : IsLocalization.AtPrime S q) : IsRegularLocalRing S :=
  IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) S).toRingEquiv

theorem dense_regularLocus {k : Type u} [Field k] (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k)) [IsReduced X]
    [LocallyOfFiniteType s] : Dense {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ (⟨U, hU⟩ : X.Opens) from hx)
  have hVa : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ (hVa.primeIdealOf ⟨x, hxV⟩).asIdeal)
  have hqp : q.IsPrime := hq.isPrime
  let P : PrimeSpectrum Γ(X, V) := ⟨q, hqp⟩
  have hy : hVa.fromSpec P ∈ V := by
    have h : hVa.fromSpec P ∈ Set.range hVa.fromSpec := ⟨_, rfl⟩
    rwa [hVa.range_fromSpec] at h
  have hp : hVa.primeIdealOf ⟨_, hy⟩ = P :=
    hVa.fromSpec.isOpenEmbedding.injective (hVa.fromSpec_primeIdealOf _)
  have hloc := hVa.isLocalization_stalk ⟨_, hy⟩
  rw [hp] at hloc
  have := isRegularLocalRing_localization_minimal q hq
  exact ⟨_, hVU hy, isRegularLocalRing_of_isLocalization_atPrime q hloc⟩

noncomputable def trivialTower (X : Scheme.{u}) : Desingularization.Functorial.BlowupTower X where
  stage := fun _ => X
  toBase := fun _ => 𝟙 X
  blowupMap := fun _ => 𝟙 X
  center := fun _ => ⊤
  isIso_toBase_zero := inferInstance
  blowupMap_comp_toBase := fun _ => by simp
  isBlowup := fun _ => isBlowup_id_top X

theorem exists_initial_tower_rule : Desingularization.FunctorialResolution.Ingredients.ExistsInitialTowerRule.{u} := by
  intro k _ _ p _ _
  refine ⟨⟨fun V => trivialTower V.scheme, fun V => ?_, fun V W a => ?_, fun V h => absurd h (lt_irrefl 0)⟩⟩
  · have := V.reduced
    have := V.locally_of_finite_type
    refine ⟨⟨{x | IsRegularLocalRing (V.scheme.presheaf.stalk x)},
      regularLocus_isOpen k V.scheme V.structureMap⟩, fun x => Iff.rfl, fun i => ?_⟩
    refine ⟨?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · show ((⊤ : V.scheme.IdealSheafData).support : Set V.scheme) ⊆ _
      rw [Scheme.IdealSheafData.support_top]
      exact Set.empty_subset _
    · show IsNowhereDense ((⊤ : V.scheme.IdealSheafData).support : Set V.scheme)
      rw [Scheme.IdealSheafData.support_top]
      simp
    · exact (inferInstance : IsProper (𝟙 V.scheme))
    · exact V.reduced
    · exact dense_regularLocus V.scheme V.structureMap
    · exact (inferInstance : IsIso (𝟙 V.scheme ∣_ _))
  · exact ⟨fun _ => a.f, fun i => ⟨IsPullback.id_vert a.f, fun h hh => (Category.comp_id h).symm.trans hh,
      by simp [trivialTower], (Scheme.IdealSheafData.comap_top a.f).symm⟩⟩

end Desingularization.FunctorialResolution.InitialTowerRule
