import Desingularization.FunctorialResolution.SetupOverBase.StepConditions
import Desingularization.FunctorialResolution.SetupOverBase.TowerConditions
import Desingularization.FunctorialResolution.SetupOverBase.GlobalSections
import Desingularization.FunctorialResolution.SmoothStabilityOfCenters
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

def HasReesTubeSetup (k : Type u) [Field k] {A : Type u} (B' : Type u) [CommRing A] [CommRing B'] [Algebra k B']
    (φ : A →+* B') (𝔞 IS : Ideal A) : Prop :=
  ∃ (Q : BigradedData B' (FractionRing B')) (q m : ℕ) (dom : IsDomain (powerSubalgebra k Q.baseIdeal q))
    (S : @Desingularization.FunctorialResolution.JetTubes.JetSetup k _ B' (FractionRing B') _ _ _ _ Q q m dom)
    (_ : @Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeCover k _ B' (FractionRing B') _ _ _ _ Q q m dom S),
    IsReesData Q ((𝔞.map φ) ^ 1 * (IS.map φ) ^ 1) (IS.map φ) ∧ S.groupoidIdeal = S.jetData.basisChangeIdeal k

def ReesTubeSetupNearPrime : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Type u) [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [IsReduced A] (𝔞 IS : Ideal A), IS.IsPrime →
    NormalizedBlowupSmoothAway k (K := FractionRing A) 𝔞 IS → (∃ s ∈ 𝔞, s ∈ nonZeroDivisors A) → (∃ s ∈ IS, s ∈ nonZeroDivisors A) →
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra k B) (_ : IsScalarTower k A B)
      (_ : Algebra.FiniteType k B) (_ : IsReduced B) (h : B),
      (algebraMap A B).Smooth ∧ (IS.map (algebraMap A B)).IsPrime ∧
      (IS.map (algebraMap A B)).comap (algebraMap A B) = IS ∧ h ∉ IS.map (algebraMap A B) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'] [Algebra k B'] [IsScalarTower k B B'] [IsLocalization.Away h B']
        [Algebra.FiniteType k B'] [IsReduced B'], HasReesTubeSetup k B' ((algebraMap B B').comp (algebraMap A B)) 𝔞 IS

attribute [local instance] globalSectionsAlgebra

theorem setupOverBase_of_ringStage (hR : ReesTubeSetupNearPrime.{u}) (hNblB : TowerNormalizedBlowupSmoothOff.{u}) (hNzd : TowerIdealsHaveNonZeroDivisors.{u}) :
    TowerSetupOverBase.{u} := by
  intro k _ _ p _ _ j R W w T
  haveI := T.isAffine
  haveI := globalSections_finiteType W
  haveI := globalSections_isReduced W
  have hprime : (singularLocusIdeal R W).IsPrime := by
    rw [T.singularIdeal_eq_prime]; exact (primeOfPoint W T.isAffine w).isPrime
  obtain ⟨hs1, hs2⟩ := hNzd k p j R W T.isAffine T.towerIdeal T.towerIdeal_normalizes
  obtain ⟨B, _, _, _, _, _, _, h, hsm, hPB, hcB, hh, hB'⟩ :=
    hR k p Γ(W.scheme, ⊤) T.towerIdeal (singularLocusIdeal R W) hprime
      (hNblB k p j R W T.isAffine T.towerIdeal T.towerIdeal_normalizes) hs1 hs2
  haveI : IsScalarTower k Γ(W.scheme, ⊤) (Localization.Away h) := inferInstance
  haveI : Algebra.FiniteType k (Localization.Away h) :=
    haveI := IsLocalization.Away.finitePresentation (S := Localization.Away h) h
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hsmh : (algebraMap Γ(W.scheme, ⊤) (Localization.Away h)).Smooth := by
    rw [IsScalarTower.algebraMap_eq Γ(W.scheme, ⊤) B (Localization.Away h)]
    exact hsm.comp (RingHom.Smooth.holdsForLocalizationAway (Localization.Away h) h)
  obtain ⟨hPh, hch⟩ := map_isPrime_and_comap_eq_of_away (B := Localization.Away h) h _ hPB hh
  have hmap : (singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) (Localization.Away h)) =
      ((singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) B)).map (algebraMap B (Localization.Away h)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hPh' : ((singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) (Localization.Away h))).IsPrime := by
    rw [hmap]; exact hPh
  have hch' : ((singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) (Localization.Away h))).comap
      (algebraMap Γ(W.scheme, ⊤) (Localization.Away h)) = singularLocusIdeal R W := by
    rw [hmap, IsScalarTower.algebraMap_eq Γ(W.scheme, ⊤) B (Localization.Away h), ← Ideal.comap_comap, hch, hcB]
  obtain ⟨w', hw', hgen', hIS', hISmap⟩ :=
    exists_generic_point_on_smooth_cover p R W w T.isGeneric T.singularIdeal_eq_prime (Localization.Away h) hsmh hPh' hch'
  letI : Algebra B Γ((specVariety (k := k) (Localization.Away h)).scheme, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away h))).inv.hom.comp (algebraMap B (Localization.Away h))).toAlgebra
  haveI : IsScalarTower k B Γ((specVariety (k := k) (Localization.Away h)).scheme, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [algebraMap_globalSections_specVariety, IsScalarTower.algebraMap_apply k B (Localization.Away h)]
      rfl
  haveI : IsLocalization.Away h Γ((specVariety (k := k) (Localization.Away h)).scheme, ⊤) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers h)
      (AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away h))).symm.commRingCatIsoToRingEquiv)
        (fun _ => rfl))
  haveI := globalSections_finiteType (specVariety (k := k) (Localization.Away h))
  haveI := globalSections_isReduced (specVariety (k := k) (Localization.Away h))
  obtain ⟨Q, q, m, dom, S, Tc, hRees, hJ⟩ := hB' Γ((specVariety (k := k) (Localization.Away h)).scheme, ⊤)
  have hφ : (algebraMap B Γ((specVariety (k := k) (Localization.Away h)).scheme, ⊤)).comp (algebraMap Γ(W.scheme, ⊤) B) =
      (specSmoothHom W (Localization.Away h) hsmh).f.appTop.hom := by
    rw [specSmoothHom_globalSections]
    ext x
    show _ = (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away h))).inv.hom
      (algebraMap Γ(W.scheme, ⊤) (Localization.Away h) x)
    rw [IsScalarTower.algebraMap_apply Γ(W.scheme, ⊤) B (Localization.Away h)]
    rfl
  rw [hφ] at hRees
  refine ⟨specVariety (k := k) (Localization.Away h), specSmoothHom W (Localization.Away h) hsmh, w', hw', ⟨{
    isAffine := inferInstance
    isGeneric := hgen'
    towerIdeal := T.towerIdeal.map (specSmoothHom W (Localization.Away h) hsmh).f.appTop.hom
    towerIdeal_normalizes := ?_
    towerIdeal_canonical := ?_
    idealExponent := 1
    singularExponent := 1
    one_le_idealExponent := le_rfl
    one_le_singularExponent := le_rfl
    reesData := Q
    isRees := ?_
    frobeniusPower := q
    jetOrder := m
    isDomain_powerSubring := dom
    jetSetup := S
    jetTube := Tc
    singularIdeal_eq_prime := hIS'
    jetIdeal_eq := hJ }⟩⟩
  · exact normalized_tower_center_smooth_stable k p j R W _ T.isAffine inferInstance T.towerIdeal _ T.towerIdeal_normalizes
  · intro Y hY b₁ b₂
    have hc := T.towerIdeal_canonical Y hY (b₁.comp (specSmoothHom W (Localization.Away h) hsmh))
      (b₂.comp (specSmoothHom W (Localization.Away h) hsmh))
    simp only [SmoothMorphism.comp_f, Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at hc
    rw [Ideal.map_map, Ideal.map_map]
    exact hc
  · rw [hISmap]; exact hRees

end Desingularization.FunctorialResolution.SetupOverBase
