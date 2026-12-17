import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.AffineModelCompatibility
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.GlobalSectionsToFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelAgreement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelTransport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.NormalizedBlowupPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.QuotientChartRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IdealPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.Domination
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.NormalizedBlowupOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatios
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatiosSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeLogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupport
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.NormalizedBlowupCondition
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.false_of_nonempty_open_subset_nowhereDense {X : Scheme.{u}} {S : Set X} (hS : IsNowhereDense S) (U : X.Opens) (hU : (U : Set X).Nonempty)
    (h : (U : Set X) ⊆ S) : False := by
  obtain ⟨x, hx⟩ := hU
  have hx' : x ∈ interior (closure S) :=
    interior_mono (h.trans subset_closure) (U.isOpen.interior_eq.symm ▸ hx)
  rw [show interior (closure S) = ∅ from hS] at hx'
  exact hx'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.normalizedBlowup_condition {s' : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s') (K : X.V.IdealSheafData) {W : Scheme.{u}} (ν : W ⟶ X.V)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) [IsOpenImmersion χ.c] (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)]
    (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (hNBl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) (hKs : (K.support : Set X.V) ⊆ X.π.support)
    (hdom : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p})) (hfs : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S, f.FiniteType)
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartModelAgrees ν R MW) (eW : ℕ) (heW : 0 < eW) (tf : R.genericGenerators → R.doubleChart.R)
    (htf : ∀ f, ((tf f : R.doubleChart.R) : R.GenericField) = f)
    (hI : Ideal.span (Set.range fun f => R.doubleChart.ι (tf f)) =
      Ideal.map R.quotientBoundaryMap (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c)) ^ eW))
    (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) : MW.point w ∈ R.genericNormalizedBlowup := by
  have hb : Function.Bijective R.doubleChart.ι := hA.1
  have hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R.doubleChart.R := hA.2.2.2.1
  obtain ⟨fS, hfS⟩ := hfs
  let f0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S ⧸ Ideal.span {χ.C.equation p} := (Ideal.Quotient.mk _).comp fS
  have hft : f0.FiniteType := RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _
    Ideal.Quotient.mk_surjective) hfS
  have hf0 : ∀ c, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) (f0 c) : R.GenericField) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField c := fun c =>
    RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ProjectiveCoordinates.intLocalizationAtPrime_ringHom_ext p (R.doubleChart.R.val.toRingHom.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb).toRingHom.comp f0))
      (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField)) c
  have hfrac := hch.2.1
  set M0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel R.doubleChart.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) f0 hft hf0 hfrac
  have hC0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M0 MW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_compatible ν R MW hb f0 hft hf0 hfrac hT
  set UB : X.V.Opens := χ.c.opensRange
  set eI := χ.c.isoOpensRange
  have hι : eI.inv ≫ χ.c = UB.ι := by
    rw [Iso.inv_comp_eq]; exact (Scheme.Hom.isoOpensRange_hom_ι χ.c).symm
  have hne : Nonempty UB := ⟨⟨χ.c.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base w), ⟨_, rfl⟩⟩⟩
  haveI : IsIntegral UB := isIntegral_of_isOpenImmersion eI.inv
  obtain ⟨MB, hCB, hptB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.exists_model_transport_iso M0 eI.inv
  set ρ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ ⟶ X.V := (ν ⁻¹ᵁ UB).ι ≫ ν
  have hall : ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ, y ∈ ρ ⁻¹ᵁ UB := fun y => by
    show ν.base ((ν ⁻¹ᵁ UB).ι.base y) ∈ UB
    exact y.2
  haveI hj : IsIso (ρ ⁻¹ᵁ UB).ι := by
    rw [isIso_iff_isOpenImmersion_and_epi_base]
    refine ⟨inferInstance, (TopCat.epi_iff_surjective _).2 fun y => ⟨⟨y, hall y⟩, rfl⟩⟩
  haveI : Nonempty (ρ ⁻¹ᵁ UB) := ⟨⟨w, hall w⟩⟩
  haveI : IsIntegral (ρ ⁻¹ᵁ UB) := isIntegral_of_isOpenImmersion (ρ ⁻¹ᵁ UB).ι
  obtain ⟨MV, hCV, hptV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.exists_model_transport_iso MW (ρ ⁻¹ᵁ UB).ι
  have hcomp : (ρ ∣_ UB) ≫ eI.inv = (ρ ⁻¹ᵁ UB).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ := by
    have hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ ≫ χ.c = (ν ⁻¹ᵁ UB).ι ≫ ν := IsOpenImmersion.lift_fac _ _ _
    rw [← cancel_mono χ.c, Category.assoc, hι, morphismRestrict_ι, Category.assoc, hl]
  have hCVB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.compat_cancel M0 MB MV eI.inv (ρ ∣_ UB) hCB ?_
    rw [hcomp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.compatibleComp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField _ _ _ M0 MW MV (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ) (ρ ⁻¹ᵁ UB).ι hC0 hCV
  have hIC : ∀ x, IsIntegrallyClosed (MB.point x) := by
    intro x
    rw [hptB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_point]
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.primeAtPoint_isPrime R.doubleChart.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) (eI.inv.base x)
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isIntegrallyClosed_of_isNormal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isFractionRing_of_isFractionField ?_) ?_
    · intro y
      obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hfrac y
      exact ⟨a, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ ha, b, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ hb', hb0, rfl⟩
    · exact fun y hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt_of_isIntegral hP hch.2.2 y hy
  have hKne : K.comap UB.ι ≠ ⊥ := by
    intro h
    have hsup := congrArg Scheme.IdealSheafData.support h
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_bot] at hsup
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.false_of_nonempty_open_subset_nowhereDense X.crs.2.2.2.2.2.2.1 UB ⟨_, ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).base w, rfl⟩⟩ ?_
    intro y hy
    have h1 : (⟨y, hy⟩ : UB) ∈ ((⊤ : TopologicalSpace.Closeds UB) : Set UB) := trivial
    rw [← hsup] at h1
    exact hKs h1
  have hopen := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.normalizedBlowupOpen p X.V K W ν hNBl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (ν ⁻¹ᵁ UB).ι ρ rfl UB R.GenericField MB MV hCVB hIC hKne
  have hmem : MW.point w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup MB.pointSpace (MB.idealOfSheaf (K.comap UB.ι)) := by
    have h0 := hopen.1 ⟨⟨w, hall w⟩, rfl⟩
    have e : MV.point ⟨w, hall w⟩ = MW.point w := hptV _
    rw [e] at h0
    exact h0
  have hKc : K.comap UB.ι = (K.comap χ.c).comap eI.inv := by
    rw [← hι, Scheme.IdealSheafData.comap_comp]
  have hPL := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.pointIsLocal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  have hDU := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.dominatesUniquePoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  set G : Set R.GenericField := (↑) '' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c))
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField R.doubleChart.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientEquivChartRing R hb) '' ((K.comap χ.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) :
      Set Γ(Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _).1)) = G := by
    simp only [G, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec, Set.image_image]; rfl
  have hdom' : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (MB.point x) (M0.point (eI.inv.base x)) := fun x => by
    rw [hptB]; exact ⟨le_rfl, fun _ h => h⟩
  have hidl : ∀ R' ∈ MB.pointSpace, MB.idealOfSheaf (K.comap UB.ι) R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' G := by
    rintro _ ⟨x, rfl⟩
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.modelIdeal_pullback p R.GenericField _ _ M0 MB eI.inv hCB hdom' (K.comap χ.c) x
    rw [hKc, ← h1, hptB]
    have hset : {f | ∃ R'' ∈ M0.pointSpace, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (M0.point (eI.inv.base x)) R'' ∧
        f ∈ M0.idealOfSheaf (K.comap χ.c) R''} = M0.idealOfSheaf (K.comap χ.c) (M0.point (eI.inv.base x)) := by
      ext f; constructor
      · rintro ⟨_, ⟨y, rfl⟩, hdy, hf⟩
        have hy : y = eI.inv.base x :=
          hDU R.GenericField _ M0 (M0.point (eI.inv.base x)) y (eI.inv.base x) (hPL R.GenericField _ M0 _) hdy ⟨le_rfl, fun _ h => h⟩
        rw [hy] at hf; exact hf
      · intro hf; exact ⟨_, ⟨eI.inv.base x, rfl⟩, ⟨le_rfl, fun _ h => h⟩, hf⟩
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback
    rw [hset, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_spanIn, hG]
  have hspace : MB.pointSpace ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R := by
    rintro _ ⟨x, rfl⟩
    rw [hptB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_point]
    exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.primeAtPoint_isPrime _ _ _, rfl⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CosupportCongruence.normalizedBlowup_congr (J' := fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' G) hidl] at hmem
  have h2 : MW.point w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' G) := by
    obtain ⟨R0, hR0, rest⟩ := hmem
    exact ⟨R0, hspace hR0, rest⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.normalizedBlowupSet_subset_of_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R) G (R.genericGenerators : Set R.GenericField) eW heW ?_ h2
  rintro R' ⟨P, hP, rfl⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.spanIn_generators_eq_pow R hb eW tf htf _ hI _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.NormalizedBlowupCondition
