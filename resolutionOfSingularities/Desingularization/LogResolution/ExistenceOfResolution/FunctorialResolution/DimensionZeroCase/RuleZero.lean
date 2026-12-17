import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpennessRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpennessRegularLocusSupplementOverIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.RuleZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.isBlowupAlong_id_top (X : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (𝟙 X) (⊤ : X.IdealSheafData) := by
  refine ⟨?_, fun W g _ => ⟨g, by simp, fun h hh => by simpa using hh⟩⟩
  rw [Scheme.IdealSheafData.comap_top]
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  refine ⟨⟨U, hU⟩, 1, hx, one_mem _, ?_⟩
  simp [Ideal.span_singleton_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.isRegularLocalRing_of_mem_minimalPrimes {A : Type u} [CommRing A] [IsReduced A] [IsNoetherianRing A] (q : Ideal A)
    [q.IsPrime] (hq : q ∈ (⊥ : Ideal A).minimalPrimes) : IsRegularLocalRing (Localization.AtPrime q) := by
  have hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) = ⊥ := by
    have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime q) q ⊥ hq
    rw [Ideal.map_bot, IsLocalization.AtPrime.map_eq_maximalIdeal] at h
    rw [← h]
    exact Ideal.radical_bot_of_isReduced
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hm, Submodule.spanFinrank_bot]
  simpa using (ringKrullDim_nonneg_of_nontrivial (R := Localization.AtPrime q))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.nonempty_stalk_ringEquiv_localization {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    Nonempty (S.presheaf.stalk (hU.fromSpec p) ≃+* Localization.AtPrime p.asIdeal) := by
  have hp : hU.fromSpec p ∈ U := by
    have h1 : hU.fromSpec p ∈ Set.range hU.fromSpec := Set.mem_range_self (f := hU.fromSpec) p
    rw [hU.range_fromSpec] at h1
    exact h1
  let _ : Algebra Γ(S, U) (S.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hU.fromSpec p, hp⟩
  have _ : IsLocalization.AtPrime (S.presheaf.stalk (hU.fromSpec p)) p.asIdeal :=
    hU.isLocalization_stalk' p hp
  exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl (S.presheaf.stalk (hU.fromSpec p))
    (Localization.AtPrime p.asIdeal)).toRingEquiv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.dense_regular_locus (X : Scheme.{u}) [IsReduced X] [IsLocallyNoetherian X] :
    Dense {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨U, hU⟩) hx
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hxV' : x ∈ (V : Set X) := hxV
  rw [← hV.range_fromSpec] at hxV'
  obtain ⟨p, rfl⟩ := hxV'
  have := p.isPrime
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal Γ(X, V)) ≤ p.asIdeal)
  have : q.IsPrime := hq.1.1
  let y : PrimeSpectrum Γ(X, V) := ⟨q, this⟩
  refine ⟨hV.fromSpec y, hVU ?_, ?_⟩
  · have h1 : hV.fromSpec y ∈ Set.range hV.fromSpec := Set.mem_range_self (f := hV.fromSpec) y
    rw [hV.range_fromSpec] at h1
    exact h1
  · obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.nonempty_stalk_ringEquiv_localization hV y
    have : IsRegularLocalRing (Localization.AtPrime y.asIdeal) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.isRegularLocalRing_of_mem_minimalPrimes q hq
    exact IsRegularLocalRing.of_ringEquiv e.symm

local instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.isNoetherianRing_uLift_int : IsNoetherianRing (ULift.{u} ℤ) :=
  isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.isLocallyNoetherian_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian V.X := by
  have := V.lft
  exact LocallyOfFiniteType.isLocallyNoetherian V.s

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.trivialTower (X : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X where
  Y := fun _ => X
  p := fun _ => 𝟙 X
  π := fun _ => 𝟙 X
  c := fun _ => ⊤
  p_zero := inferInstance
  π_p := fun _ => by simp
  blowup := fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.isBlowupAlong_id_top X

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonempty_tower_rule_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.InitialTowerRuleExists.{u} := by
  refine ⟨{ T := fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.trivialTower V.X, ok := ?_, func := ?_, covers := fun _ h => absurd h (lt_irrefl 0) }⟩
  · intro V
    have := V.reduced
    have := V.lft
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.isLocallyNoetherian_intVariety V
    refine ⟨⟨{x | IsRegularLocalRing (V.X.presheaf.stalk x)}, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.regularLocusOpen_of_finiteType_int V.X V.s V.lft⟩,
      fun x => Iff.rfl, fun i => ⟨?_, ?_, fun _ => rfl, ?_, V.reduced, ?_, ?_⟩⟩
    · change ((⊤ : V.X.IdealSheafData).support : Set V.X) ⊆ _
      rw [Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
      exact Set.empty_subset _
    · change IsNowhereDense ((⊤ : V.X.IdealSheafData).support : Set V.X)
      rw [Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
      exact isNowhereDense_empty
    · change IsProper (𝟙 V.X)
      infer_instance
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.dense_regular_locus V.X
    · change IsIso (𝟙 V.X ∣_ _)
      infer_instance
  · intro V W a
    refine ⟨fun _ => a.f, fun i => ⟨IsPullback.id_vert a.f, fun h hh => ?_, ?_, ?_⟩⟩
    · exact (Category.comp_id h).symm.trans hh
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.trivialTower]
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.trivialTower, Scheme.IdealSheafData.comap_top]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.RuleZero
