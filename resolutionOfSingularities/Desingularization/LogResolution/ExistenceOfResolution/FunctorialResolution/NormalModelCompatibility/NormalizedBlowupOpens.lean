import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BlowupAndPullbackDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.Domination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.IdealSheafOpenRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.IdealSheafOpenRestrictionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BirationalModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupPointSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupEqNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegersSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupport
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.NormalizedBlowupOpens
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.isIntegrallyClosed_modelPoint {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    {Wm V : Scheme.{u}} [IsIntegral V] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Wm) (j : V ⟶ Wm) [IsOpenImmersion j]
    (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel V k K) (x : V) : IsIntegrallyClosed (M.point x) := by
  haveI := (hN (j.base x)).2
  have hst : IsIntegrallyClosed (V.presheaf.stalk x) :=
    IsIntegrallyClosed.of_equiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isIntegrallyClosed_stalk_iff_point M x).1 hst

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.normalizedBlowupOpen (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.NormalizedBlowupOpenInModel.{u} p := by
  intro Y JJ Wm m hNBl V ι _ ρ hρ UB _ _ Kf _ _ _ MB MV hC hIC hJ
  obtain ⟨B, b, ν, hb, hνb, hfin, hNorm, -, -, -, -⟩ := hNBl
  subst hνb
  subst hρ
  have hICV : ∀ x, IsIntegrallyClosed (MV.point x) := fun x =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.isIntegrallyClosed_modelPoint hNorm (((ι ≫ ν ≫ b) ⁻¹ᵁ UB).ι ≫ ι) MV x
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.isNoetherianRing_intLocalizationAtPrime.{u} p
  have := MB.ft
  haveI hLN : IsLocallyNoetherian UB := LocallyOfFiniteType.isLocallyNoetherian MB.s
  set J' := JJ.comap UB.ι with hJ'
  have hbU : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (b ∣_ UB) J' := by
    have h0 : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b JJ := hb
    exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isBlowupAlongIdealSheaf_morphismRestrict_restrictIdeal h0 UB
  have hsupp : (J'.support : Set UB) ≠ Set.univ := fun h =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.genericPoint_not_mem_support hJ (by rw [← SetLike.mem_coe, h]; trivial)
  obtain ⟨hint, U0, hU0, -, hiso⟩ := _root_.Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict UB (b ⁻¹ᵁ UB) (b ∣_ UB) J' hbU hsupp
  haveI := hint
  haveI := hiso
  haveI : IsProper (b ∣_ UB) := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hbU
  have hPL := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.pointIsLocal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  have hDU := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.dominatesUniquePoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.birationalModel_pointSpace_subset_blowup MB (b ∣_ UB) U0 hU0 hDU hPL J' hbU
  let X1 : Wm.Opens := ν ⁻¹ᵁ (b ⁻¹ᵁ UB)
  let N : X1.toScheme ⟶ (b ⁻¹ᵁ UB).toScheme := ν ∣_ (b ⁻¹ᵁ UB)
  haveI : IsFinite N := inferInstance
  have hrange : Set.range (((ι ≫ ν ≫ b) ⁻¹ᵁ UB).ι ≫ ι).base ⊆ Set.range X1.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.2
  let jj := IsOpenImmersion.lift X1.ι (((ι ≫ ν ≫ b) ⁻¹ᵁ UB).ι ≫ ι) hrange
  have hfac : jj ≫ X1.ι = ((ι ≫ ν ≫ b) ⁻¹ᵁ UB).ι ≫ ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (jj ≫ X1.ι) := by rw [hfac]; infer_instance
  haveI : IsOpenImmersion jj := IsOpenImmersion.of_comp jj X1.ι
  have hcomp : (jj ≫ N) ≫ (b ∣_ UB) = (ι ≫ ν ≫ b) ∣_ UB := by
    rw [← cancel_mono UB.ι, Category.assoc, morphismRestrict_ι, Category.assoc, morphismRestrict_ι]
    rw [← Category.assoc N, morphismRestrict_ι]
    simp only [Category.assoc]
    rw [reassoc_of% hfac]
  have hC2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV ((jj ≫ N) ≫ (b ∣_ UB)) := by rw [hcomp]; exact hC
  have hC3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.compat_cancel MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.birationalModel MB (b ∣_ UB) U0 hU0) MV (b ∣_ UB) (jj ≫ N)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isFunctionFieldCompatible_birationalModel MB (b ∣_ UB) U0 hU0) hC2
  have hloc : ∀ R ∈ MB.pointSpace, R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R := by rintro _ ⟨x, rfl⟩; exact hPL Kf UB MB x
  have hspan : ∀ R ∈ MB.pointSpace, ∃ T ⊆ (R : Set Kf), MB.idealOfSheaf J' R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.germGenerators MB J' x, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.germGenerators_subset_point MB J' x,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.idealOfSheaf_point_eq_spanIn_germGenerators MB (fun a b h => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.eq_of_point_eq MB hPL hDU h) J' x⟩
  have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.normalizedBlowupEqNormalizationBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf MB.pointSpace (MB.idealOfSheaf J') hloc hspan
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [heq]
    exact ⟨_, hsub ⟨N.base (jj.base v), rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.mem_spec_normalize _ MV N jj hC3 hICV v,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.dominates_of_compat _ MV (jj ≫ N) hC3 v⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨U, hU, hvU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.exists_isAffineOpen_mem v
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.chartOfOpen MV U (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.genericPoint_mem hvU), _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.isNormalAffineChart_chartOfOpen MV hICV hU _,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.point_mem_spec_chartOfOpen MV hU v hvU, ?_⟩
    intro R hR
    obtain ⟨x, -, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.exists_mem_eq_point_of_mem_spec MV hU _ R hR
    exact ⟨x, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.NormalizedBlowupOpens
