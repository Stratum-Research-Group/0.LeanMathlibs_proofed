import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.NormalizationExistence
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.NormalizationIsoOverNormalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubschemeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.MorphismRestrictIso
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.SigmaScheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpennessRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpennessRegularLocusSupplementOverIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.NormalizationWithRegularLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.normal_stalk_sigma_iota {σ : Type u} (g : σ → Scheme.{u}) (i : σ) (y : g i)
    (h : IsDomain ((g i).presheaf.stalk y) ∧ IsIntegrallyClosed ((g i).presheaf.stalk y)) :
    IsDomain ((∐ g : Scheme.{u}).presheaf.stalk (Sigma.ι g i y)) ∧
      IsIntegrallyClosed ((∐ g : Scheme.{u}).presheaf.stalk (Sigma.ι g i y)) := by
  obtain ⟨h1, h2⟩ := h
  let φ := (asIso ((Sigma.ι g i).stalkMap y)).commRingCatIsoToRingEquiv
  exact ⟨φ.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv φ.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.regular_stalk_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    IsRegularLocalRing (X.presheaf.stalk (genericPoint X)) := by
  show IsRegularLocalRing X.functionField
  infer_instance

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.exists_finite_normalization_with_regular_locus (hNF : ∀ {Y Y' : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}),
      LocallyOfFiniteType g → ∀ ν : Y' ⟶ Y, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization ν → IsFinite ν)
    (B : Scheme.{u}) [IsNoetherian B] [IsReduced B] (s : B ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (hs : LocallyOfFiniteType s) :
    ∃ (N : Scheme.{u}) (ν : N ⟶ B) (U : B.Opens), IsFinite ν ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme N ∧
      (∀ x : B, x ∈ U ↔ IsRegularLocalRing (B.presheaf.stalk x)) ∧ IsIso (ν ∣_ U) ∧
      Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N) := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  let ι := ↥(irreducibleComponents B)
  have : Finite ι := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  have hres : ∀ c : ι, ∃ (W : Scheme.{u}) (π : W ⟶ B.irreducibleComponent c.1 c.2)
      (U : (B.irreducibleComponent c.1 c.2).Opens), IsIntegral W ∧ IsFinite π ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme W ∧ (U : Set (B.irreducibleComponent c.1 c.2)).Nonempty ∧ IsIso (π ∣_ U) ∧
        ∀ y, y ∈ U ↔ IsRegularLocalRing ((B.irreducibleComponent c.1 c.2).presheaf.stalk y) := by
    intro c
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIntegral_irreducibleComponent B c.1 c.2
    let Z := B.irreducibleComponent c.1 c.2
    have hlft : LocallyOfFiniteType (B.irreducibleComponentι c.1 c.2 ≫ s) := inferInstance
    have : IsLocallyNoetherian Z :=
      LocallyOfFiniteType.isLocallyNoetherian (B.irreducibleComponentι c.1 c.2 ≫ s)
    have : CompactSpace Z :=
      QuasiCompact.compactSpace_of_compactSpace (B.irreducibleComponentι c.1 c.2)
    have : IsNoetherian Z := {}
    let U : Z.Opens := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.regularLocus Z, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.regularLocusOpen_of_finiteType_int Z _ hlft⟩
    have hUn : ∀ x ∈ U, IsDomain (Z.presheaf.stalk x) ∧ IsIntegrallyClosed (Z.presheaf.stalk x) := by
      intro x hx
      have : IsRegularLocalRing (Z.presheaf.stalk x) := hx
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
    obtain ⟨W, π, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.normalizationExists Z
      ⟨U, ⟨genericPoint Z, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.regular_stalk_genericPoint Z⟩, fun x hx => (hUn x hx).2⟩
    have hfin := hNF _ hlft π hN
    exact ⟨W, π, U, hN.1, hfin, hN.2.1, ⟨genericPoint Z, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.regular_stalk_genericPoint Z⟩,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.normalizationIsIsoOverNormalLocus π hN U (fun x hx => (hUn x hx).2), fun y => Iff.rfl⟩
  choose Wc πc Uc hWi hfin hWn hUne hiso hUcReg using hres
  let ιc := fun c : ι => B.irreducibleComponentι c.1 c.2
  let W : Scheme.{u} := ∐ Wc
  let π : W ⟶ B := Sigma.desc fun c => πc c ≫ ιc c
  let U : B.Opens := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.regularLocus B, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.regularLocusOpen_of_finiteType_int B s hs⟩
  have hπι : ∀ c (w : Wc c), π (Sigma.ι Wc c w) = ιc c (πc c w) := by
    intro c w
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]; rfl
  have hrange : ∀ c (y : B.irreducibleComponent c.1 c.2), ιc c y ∈ c.1 := by
    intro c y; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.range_irreducibleComponentι B c.1 c.2).subset ⟨y, rfl⟩
  have hreg_mem : ∀ c (w : Wc c), π (Sigma.ι Wc c w) ∈ U →
      πc c w ∈ Uc c ∧ ιc c (πc c w) ∈ B.irreducibleComponentOpen c.1 := by
    intro c w hw
    rw [hπι] at hw
    have hO := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.mem_irreducibleComponentOpen_of_isRegularLocalRing B c.1 c.2 _ (hrange c _) hw
    exact ⟨(hUcReg c _).mpr ((_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isRegularLocalRing_stalk_irreducibleComponent_iff B c.1 c.2 _ hO).mpr hw), hO⟩
  have : ∀ c, IsFinite (πc c) := hfin
  have : ∀ c, IsProper (πc c ≫ ιc c) := fun c => inferInstance
  have : ∀ c, CompactSpace (Wc c) := fun c =>
    QuasiCompact.compactSpace_of_compactSpace (πc c ≫ ιc c)
  have : CompactSpace W := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.compactSpace_sigma Wc
  have : IsZariskiLocalAtSource @LocallyOfFiniteType := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtSource @LocallyQuasiFinite := HasRingHomProperty.instIsZariskiLocalAtSource
  have : LocallyOfFiniteType π := IsZariskiLocalAtSource.sigmaDesc (fun c => inferInstance)
  have : LocallyQuasiFinite π := IsZariskiLocalAtSource.sigmaDesc (fun c => inferInstance)
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (π ≫ s)
  have hP : IsProper π := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isProper_sigmaDesc Wc _
  have hF : IsFinite π := IsFinite.of_isProper_of_locallyQuasiFinite π
  have hiso' : IsIso (π ∣_ U) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIso_morphismRestrict_of_bijective_of_isIso_stalkMap π U ?_ ?_ ?_
    · intro w w' hw h
      obtain ⟨c, a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w
      obtain ⟨d, b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w'
      obtain ⟨ha, hO⟩ := hreg_mem c a hw
      have hxreg : IsRegularLocalRing (B.presheaf.stalk (ιc c (πc c a))) := by
        rw [← hπι]; exact hw
      have hcd : c = d := by
        apply Subtype.ext
        refine _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponent_eq_of_isDomain_stalk (ιc c (πc c a)) (_root_.IsRegularLocalRing.isDomain _) c.2 d.2
          (hrange c _) ?_
        rw [← hπι, h, hπι]; exact hrange d _
      subst hcd
      rw [hπι, hπι] at h
      have h2 := (ιc c).isEmbedding.injective h
      have := hiso c
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.eq_of_apply_eq_of_isIso_morphismRestrict (πc c) (Uc c) a b ha h2]
    · intro x hx
      let c : ι := ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
      have hxc : x ∈ c.1 := mem_irreducibleComponent
      have hO := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.mem_irreducibleComponentOpen_of_isRegularLocalRing B c.1 c.2 x hxc hx
      obtain ⟨y, hyx⟩ : x ∈ Set.range (ιc c) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.range_irreducibleComponentι B c.1 c.2).symm.subset hxc
      have hO' : ιc c y ∈ B.irreducibleComponentOpen c.1 := by rw [hyx]; exact hO
      have hx' : IsRegularLocalRing (B.presheaf.stalk (ιc c y)) := by rw [hyx]; exact hx
      have hy : y ∈ Uc c := (hUcReg c y).mpr ((_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isRegularLocalRing_stalk_irreducibleComponent_iff B c.1 c.2 y hO').mpr hx')
      have := hiso c
      obtain ⟨w, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_apply_eq_of_isIso_morphismRestrict (πc c) (Uc c) y hy
      exact ⟨Sigma.ι Wc c w, (hπι c w).trans hyx⟩
    · intro w hw
      obtain ⟨c, a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w
      obtain ⟨ha, hO⟩ := hreg_mem c a hw
      have := hiso c
      have h1 : IsIso ((πc c).stalkMap a) := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIso_stalkMap_of_isIso_morphismRestrict (πc c) (Uc c) a ha
      have h2 : IsIso ((ιc c).stalkMap (πc c a)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIso_stalkMap_irreducibleComponentι B c.1 c.2 _ hO
      have h3 : IsIso ((πc c ≫ ιc c).stalkMap a) := by
        rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' h2 h1
      have h4 : IsIso ((Sigma.ι Wc c ≫ π).stalkMap a) := by
        rw [Scheme.Hom.stalkMap_congr_hom _ _ (Sigma.ι_desc _ c) a]
        exact IsIso.comp_isIso' inferInstance h3
      exact IsIso.of_isIso_fac_right (hh := h4) (Scheme.Hom.stalkMap_comp (Sigma.ι Wc c) π a).symm
  have hdense : Dense (π.base ⁻¹' (U : Set B)) := by
    rw [dense_iff_inter_open]
    rintro O hO ⟨w, hwO⟩
    obtain ⟨c, a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w
    have := hWi c
    have hS : (Sigma.ι Wc c ⁻¹' (π.base ⁻¹' (U : Set B))).Nonempty := by
      obtain ⟨x0, hx0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponentOpen_nonempty B c.1 c.2
      have hx0r : x0 ∈ Set.range (ιc c) :=
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.range_irreducibleComponentι B c.1 c.2).symm.subset (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponentOpen_subset B c.1 c.2 hx0)
      obtain ⟨y0, hy0⟩ := hx0r
      have hA : (((ιc c) ⁻¹ᵁ B.irreducibleComponentOpen c.1 : (B.irreducibleComponent c.1 c.2).Opens) :
          Set (B.irreducibleComponent c.1 c.2)).Nonempty :=
        ⟨y0, by show ιc c y0 ∈ B.irreducibleComponentOpen c.1; rw [hy0]; exact hx0⟩
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIntegral_irreducibleComponent B c.1 c.2
      obtain ⟨y, hyU, hyA⟩ := nonempty_preirreducible_inter (Uc c).isOpen
        (ιc c ⁻¹ᵁ B.irreducibleComponentOpen c.1).isOpen (hUne c) hA
      have := hiso c
      obtain ⟨w', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_apply_eq_of_isIso_morphismRestrict (πc c) (Uc c) y hyU
      refine ⟨w', ?_⟩
      show π (Sigma.ι Wc c w') ∈ U
      rw [hπι]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isRegularLocalRing_stalk_irreducibleComponent_iff B c.1 c.2 _ hyA).mp ((hUcReg c _).mp hyU)
    obtain ⟨p, hpO, hpS⟩ := nonempty_preirreducible_inter (hO.preimage (Sigma.ι Wc c).continuous)
      ((U.isOpen.preimage π.continuous).preimage (Sigma.ι Wc c).continuous) ⟨a, hwO⟩ hS
    exact ⟨Sigma.ι Wc c p, hpO, hpS⟩
  refine ⟨W, π, U, hF, fun w => ?_, fun x => Iff.rfl, hiso', hdense⟩
  obtain ⟨c, a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.normal_stalk_sigma_iota Wc c a (hWn c a)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.NormalizationWithRegularLocus
