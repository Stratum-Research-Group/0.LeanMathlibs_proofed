import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BaseDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BlowupAndPullbackDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.DenseRestrictions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IdealPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IrreducibleComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.RegularStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.TrivialGradingInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ModelsAlongOpenImmersions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.ModelBaseExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncOfNormalCrossingModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BirationalModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupModelDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FlatSeparatedModelSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelPackages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_clopen_integral_neighborhood (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsClopenIntegralNeighborhood.{u} p := by
  intro sB Bs s X ρ hO _hCl K hK W ν hN hW x
  obtain ⟨-, hlftB, -, -, hregB, -⟩ := Bs.X.crs
  obtain ⟨-, -, -, -, hregV, -, hndV, -⟩ := X.crs
  obtain ⟨s', BW, hWc⟩ := hW
  obtain ⟨-, -, -, -, hregW, -⟩ := hWc
  have : IsLocallyNoetherian Bs.X.V := LocallyOfFiniteType.isLocallyNoetherian Bs.X.str
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isReduced_of_isRegularLocalRing hregB
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isReduced_of_isRegularLocalRing hregV
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isReduced_of_isRegularLocalRing hregW
  obtain ⟨UB, hcl, hxU, hirr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.exists_clopen_irreducible_nhds Bs.X.V (fun y => by have := hregB y; infer_instance) (ρ.base x)
  obtain ⟨-, hπ, ⟨U0, hU0, hiso⟩, -⟩ := hO
  have hsuppV : (X.π.support : Set X.V) = ρ.base ⁻¹' (Bs.X.π.support : Set Bs.X.V) := by
    rw [hπ]; simp
  have hdV : Dense ((X.π.support : Set X.V)ᶜ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_compl_of_isNowhereDense X.π.support.isClosed hndV
  have hd0 : Dense ((ρ ⁻¹ᵁ U0 : X.V.Opens) : Set X.V) := by
    have e : ((ρ ⁻¹ᵁ U0 : X.V.Opens) : Set X.V) = (X.π.support : Set X.V)ᶜ := by
      rw [hsuppV]; show ρ.base ⁻¹' (U0 : Set Bs.X.V) = _; rw [hU0]; rfl
    rw [e]; exact hdV
  have hpV : IsPreirreducible (ρ.base ⁻¹' (UB : Set Bs.X.V)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isPreirreducible_preimage_of_isIso_dense ρ U0 hd0 UB.2 hirr.2
  have hiV : IsIrreducible ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V) := ⟨⟨x, hxU⟩, hpV⟩
  have hKs : (K.support : Set X.V) ⊆ X.π.support := hK.1.2.1
  have hdK : Dense ((K.support : Set X.V)ᶜ) := hdV.mono (Set.compl_subset_compl.2 hKs)
  obtain ⟨V', hV'iso, hV'd, hV'pd, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup hN hdK
  have hpW : IsPreirreducible (ν.base ⁻¹' ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isPreirreducible_preimage_of_isIso_dense ν V' hV'pd (ρ ⁻¹ᵁ UB).2 hiV.2
  obtain ⟨y, hyU, hyV'⟩ := hV'd.inter_open_nonempty _ (ρ ⁻¹ᵁ UB).2 hiV.1
  let w := (ν ∣_ V').homeomorph.symm ⟨y, hyV'⟩
  have hw : ν w.1 = y := by
    rw [← morphismRestrict_base_coe]
    have : (ν ∣_ V').homeomorph w = ⟨y, hyV'⟩ := (ν ∣_ V').homeomorph.apply_symm_apply _
    rw [Scheme.Hom.homeomorph_apply] at this
    rw [this]
  have hiW : IsIrreducible ((ν ⁻¹ᵁ ρ ⁻¹ᵁ UB : W.Opens) : Set W) :=
    ⟨⟨w.1, show ν w.1 ∈ ρ ⁻¹ᵁ UB from hw ▸ hyU⟩, hpW⟩
  exact ⟨UB, hcl, hxU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegral_of_isIrreducible UB hirr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegral_of_isIrreducible _ hiV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegral_of_isIrreducible _ hiW⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_compatible_dominating_models (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsCompatibleDominatingModels.{u} p := by
  intro sB Bs s X ρ hO _hCl K hK W ν hN hW UB _ _ _ hcl
  obtain ⟨hsepB, hlftB, hqcB, hflB, -, -, hndB, -⟩ := Bs.X.crs
  obtain ⟨-, hlftV, -, -, -, -, hndV, -⟩ := X.crs
  have : CompactSpace Bs.X.V := QuasiCompact.compactSpace_of_compactSpace Bs.X.str
  have : CompactSpace UB := isCompact_iff_compactSpace.mp hcl.isClosed.isCompact
  have hqc : QuasiCompact (UB.ι ≫ Bs.X.str) := (quasiCompact_iff_compactSpace _).mpr inferInstance
  obtain ⟨Kf, i1, i2, i3, MB, hMB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.modelOfFlatSeparatedFiniteType.{u} p UB (UB.ι ≫ Bs.X.str) inferInstance hqc
    inferInstance inferInstance
  have hρs : ρ ≫ Bs.X.str = X.str := hO.1
  obtain ⟨hsepV, -, hqcV, -⟩ := X.crs
  have := hsepB
  have : LocallyOfFiniteType (ρ ≫ Bs.X.str) := hρs ▸ hlftV
  have : IsSeparated (ρ ≫ Bs.X.str) := hρs ▸ hsepV
  have : QuasiCompact (ρ ≫ Bs.X.str) := hρs ▸ hqcV
  have : LocallyOfFiniteType ρ := locallyOfFiniteType_of_comp ρ Bs.X.str
  have : IsSeparated ρ := IsSeparated.of_comp (f := ρ) (g := Bs.X.str)
  have : QuasiCompact ρ := QuasiCompact.of_comp (f := ρ) (g := Bs.X.str)
  obtain ⟨-, hπ, ⟨U0, hU0, hiso⟩, -⟩ := hO
  have hd0 : Dense ((U0 : Set Bs.X.V)) := by
    rw [hU0]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_compl_of_isNowhereDense Bs.X.π.support.isClosed hndB
  have hi1 : IsIso ((ρ ∣_ UB) ∣_ (UB.ι ⁻¹ᵁ U0)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIso_restrict_restrict ρ UB U0 hiso
  let MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion MB (ρ ∣_ UB) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_restrict_preimage UB U0 hd0)
  have hdV : Dense ((X.π.support : Set X.V)ᶜ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_compl_of_isNowhereDense X.π.support.isClosed hndV
  have hKs : (K.support : Set X.V) ⊆ X.π.support := hK.1.2.1
  have hdK : Dense ((K.support : Set X.V)ᶜ) := hdV.mono (Set.compl_subset_compl.2 hKs)
  obtain ⟨V', hV'iso, hV'd, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup hN hdK
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have : IsProper ν := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hN
  have hi2 : IsIso ((ν ∣_ ρ ⁻¹ᵁ UB) ∣_ ((ρ ⁻¹ᵁ UB).ι ⁻¹ᵁ V')) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIso_restrict_restrict ν (ρ ⁻¹ᵁ UB) V' hV'iso
  let MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.birationalModel MV (ν ∣_ ρ ⁻¹ᵁ UB) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_restrict_preimage (ρ ⁻¹ᵁ UB) V' hV'd)
  exact ⟨Kf, i1, i2, i3, MB, MV, MW, hMB, rfl, rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.compatible_modelAlongOpenImmersion _ _ _ _, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isFunctionFieldCompatible_birationalModel _ _ _ _,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion_dominates _ _ _ _, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.dominates_birationalModel_point _ _ _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_model_package_of_models_and_conditions (p : ℕ) [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsCompatibleDominatingModels.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ModelBaseExists.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ModelPackageSatisfiesConditions.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsModelPackageOnClopen.{u} p := by
  intro sB Bs s X ρ hO hCl K hK W ν hN hW UB _ _ _ hcl
  obtain ⟨Kf, _, _, _, MB, MV, MW, hsB, hsV, hsW, hcBV, hcVW, hdV, hdW⟩ :=
    hM sB Bs s X ρ hO hCl K hK W ν hN hW UB hcl
  obtain ⟨B, hX, hπ, hN', hp⟩ := hB sB Bs UB hcl Kf MB hsB
  have hpk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.IsCompatibleModelTriple Bs X ρ ν UB MB MV MW B := ⟨⟨hcl, hcBV, hX, hπ, hN', hp⟩, hcVW⟩
  exact ⟨Kf, _, _, _, MB, MV, MW, B, hpk,
    hC sB Bs s X ρ hO hCl K hK W ν hN hW UB Kf MB MV MW B hsB hsV hsW hdV hdW hpk⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.model_package_satisfies_conditions_of_snc (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.FunctionFieldModelsAreSnc.{u} p) (hPI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ModelIdealPullback.{u} p) (hNO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.NormalizedBlowupOpenInModel.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ModelPackageSatisfiesConditions.{u} p := by
  intro sB Bs s X ρ hO _hCl K hK W ν hN hW UB _ _ _ Kf _ _ _ MB MV MW B hsB hsV hsW hdV hdW hpk
  obtain ⟨⟨hcl, hcBV, hX, hπ, hBN, hBp⟩, hcVW⟩ := hpk
  obtain ⟨-, -, -, -, hregB, -, hndB, -⟩ := Bs.X.crs
  obtain ⟨-, -, -, -, hregV, -, hndV, -⟩ := X.crs
  obtain ⟨s', BW, hWc⟩ := hW
  obtain ⟨-, -, -, -, hregW, -, -, -, hclW, hunW, hgoodW⟩ := hWc
  obtain ⟨-, hXπ, -, JJ, Wm, m, ι, hNm, hJJ, hιo, hιm⟩ := hO
  have hFX : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X = MB.pointSpace := hX
  have hFπ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π = MB.idealOfSheaf (Bs.X.π.comap UB.ι) := hπ
  have hpullF : ∀ R ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π R = (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π R := fun R hR =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionHypotheses.idealSheafProperties (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)).pull_self (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.var (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.idl hR
  have hvarB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety MB.pointSpace := hFX ▸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.var
  have hicB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegrallyClosed_modelPoint hregB UB MB
  have hicV := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegrallyClosed_modelPoint hregV (ρ ⁻¹ᵁ UB) MV
  have hvarV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety MV.pointSpace := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.isNormalVarietyOfIntegrallyClosed _ Kf _ MV hicV
  have hJne : JJ.comap UB.ι ≠ ⊥ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.comap_ne_bot_of_isNowhereDense JJ hndB hJJ UB
  have hKs : (K.support : Set X.V) ⊆ X.π.support := hK.1.2.1
  have hKne : K.comap (ρ ⁻¹ᵁ UB).ι ≠ ⊥ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.comap_ne_bot_of_isNowhereDense K hndV hKs (ρ ⁻¹ᵁ UB)
  have hidlJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal MB.pointSpace (MB.idealOfSheaf (JJ.comap UB.ι)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCoherentIdealOfIdealSheaf_of_isNoetherianRing _ Kf _ MB _ hJne hvarB
  have hidlK : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal MV.pointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.modelIdeal MV K) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCoherentIdealOfIdealSheaf_of_isNoetherianRing _ Kf _ MV _ hKne hvarV
  have hopV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace MV.pointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup MB.pointSpace (MB.idealOfSheaf (JJ.comap UB.ι))) :=
    hNO Bs.X.V JJ Wm m hNm X.V ι ρ hιm UB Kf MB MV hcBV hicB hJne
  have hopW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace MW.pointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup MV.pointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.modelIdeal MV K)) :=
    hNO X.V K W ν hN W (𝟙 W) ν (Category.id_comp ν) (ρ ⁻¹ᵁ UB) Kf MV MW hcVW hicV hKne
  have heqV : (Bs.X.π.comap UB.ι).comap (ρ ∣_ UB) = X.π.comap (ρ ⁻¹ᵁ UB).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι, Scheme.IdealSheafData.comap_comp, ← hXπ]
  have heqW : (Bs.X.π.comap UB.ι).comap ((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)) =
      (X.π.comap ν).comap (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← hXπ]
  have hcBW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MW ((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.compatibleComp _ Kf _ _ _ MB MV MW _ _ hcBV hcVW
  have hdBW : ∀ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (MW.point w) (MB.point (((ν ∣_ ρ ⁻¹ᵁ UB) ≫ (ρ ∣_ UB)).base w)) := fun w =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dominates_trans (hdW w) (hdV _)
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup MB.pointSpace (MB.idealOfSheaf (JJ.comap UB.ι)), ⟨MB.idealOfSheaf (JJ.comap UB.ι), ⟨hFX ▸ hidlJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariantIdeal_of_trivialGrading _ (hFX ▸ hidlJ), ?_⟩,
    by rw [hFX]⟩, hopV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariantSpace_of_trivialGrading _ hopV, ⟨hidlK, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariantIdeal_of_trivialGrading _ hidlK, ?_⟩, hopW, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.invariantSpace_of_trivialGrading _ hopW, ?_⟩
  · intro R hR
    rw [hpullF R hR, hFπ]
    rw [hFX] at hR
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.cosupportedIn_of_support_subset MB ?_ R hR
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun y hy => hJJ hy
  · rintro _ ⟨v, rfl⟩
    rw [hFX, hFπ, hPI Kf _ _ MB MV (ρ ∣_ UB) hcBV hdV _ v, heqV]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.cosupportedIn_of_support_subset MV ?_ _ ⟨v, rfl⟩
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun y hy => hKs hy
  · obtain ⟨w⟩ := (inferInstance : Nonempty (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB))
    exact ⟨MW.point w, w, rfl⟩
  · rintro _ ⟨w, rfl⟩
    rw [hFX, hFπ]
    have e := hPI Kf _ _ MB MW _ hcBW hdBW (Bs.X.π.comap UB.ι) w
    rw [heqW] at e
    have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.good_of_snc (hS W (X.π.comap ν) BW hregW hclW hunW hgoodW _ (ν ⁻¹ᵁ ρ ⁻¹ᵁ UB).ι Kf MW w)
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular at hg ⊢
    rw [e]
    exact hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_local_model_package_of_clopen_and_package (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsClopenIntegralNeighborhood.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsModelPackageOnClopen.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsLocalModelPackage.{u} p := by
  intro sB Bs s X ρ hO hCl K hK W ν hN hW x
  obtain ⟨UB, hcl, hx, i1, i2, i3⟩ := hC sB Bs s X ρ hO hCl K hK W ν hN hW x
  obtain ⟨Kf, i4, i5, i6, MB, MV, MW, B, hpk, hrest⟩ := hP sB Bs s X ρ hO hCl K hK W ν hN hW UB hcl
  exact ⟨UB, i1, i2, i3, Kf, i4, i5, i6, MB, MV, MW, B, hx, hpk, hrest⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_local_model_package_of_pulled_ideal (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.FunctionFieldModelsAreSnc.{u} p) (hPI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ModelIdealPullback.{u} p)
    (hNO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.NormalizedBlowupOpenInModel.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsLocalModelPackage.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_local_model_package_of_clopen_and_package p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_clopen_integral_neighborhood p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_model_package_of_models_and_conditions p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_compatible_dominating_models p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.model_base_exists_of_snc_models p hS) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.model_package_satisfies_conditions_of_snc p hS hPI hNO))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_local_model_package_of_snc_of_good (p : ℕ) [Fact p.Prime]
    (hG : @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.SncOfPrincipalBoundary.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.isNoetherianRing_intLocalizationAtPrime p)) (hNO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.NormalizedBlowupOpenInModel.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsLocalModelPackage.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_local_model_package_of_pulled_ideal p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.function_field_models_snc_of_snc_of_normal_crossings hG) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.modelIdeal_pullback p) hNO

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelPackages
