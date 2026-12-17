import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.NormalizationWithRegularLocus
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.NormalizationExistence
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.NormalizationIsoOverNormalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubschemeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.MorphismRestrictIso
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.SigmaScheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Normalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.exists_normalization_of_regular_dense_open (B : Scheme.{u}) [IsNoetherian B] [IsReduced B] (U : B.Opens)
    (hUr : ∀ x ∈ U, IsRegularLocalRing (B.presheaf.stalk x)) (hUd : Dense (U : Set B))
    (hNF : ∀ (c : ↥(irreducibleComponents B)) (W : Scheme.{u}) (π : W ⟶ B.irreducibleComponent c.1 c.2),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization π → IsFinite π) :
    ∃ (N : Scheme.{u}) (ν : N ⟶ B), IsFinite ν ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme N ∧ IsIso (ν ∣_ U) ∧
      Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N) := by
  let ι := ↥(irreducibleComponents B)
  have : Finite ι := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  let ιc := fun c : ι => B.irreducibleComponentι c.1 c.2
  have hrange : ∀ c (y : B.irreducibleComponent c.1 c.2), ιc c y ∈ c.1 := by
    intro c y; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.range_irreducibleComponentι B c.1 c.2).subset ⟨y, rfl⟩
  have hneC : ∀ c : ι, ((ιc c ⁻¹ᵁ (U ⊓ B.irreducibleComponentOpen c.1) :
      (B.irreducibleComponent c.1 c.2).Opens) : Set (B.irreducibleComponent c.1 c.2)).Nonempty := by
    intro c
    obtain ⟨x0, hx0O, hx0U⟩ := hUd.inter_open_nonempty _ (B.irreducibleComponentOpen c.1).isOpen
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponentOpen_nonempty B c.1 c.2)
    obtain ⟨y0, hy0⟩ : x0 ∈ Set.range (ιc c) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.range_irreducibleComponentι B c.1 c.2).symm.subset (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponentOpen_subset B c.1 c.2 hx0O)
    exact ⟨y0, show ιc c y0 ∈ U ⊓ B.irreducibleComponentOpen c.1 by rw [hy0]; exact ⟨hx0U, hx0O⟩⟩
  have hres : ∀ c : ι, ∃ (W : Scheme.{u}) (π : W ⟶ B.irreducibleComponent c.1 c.2),
      IsIntegral W ∧ IsFinite π ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme W ∧
        IsIso (π ∣_ (ιc c ⁻¹ᵁ (U ⊓ B.irreducibleComponentOpen c.1))) := by
    intro c
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIntegral_irreducibleComponent B c.1 c.2
    let Z := B.irreducibleComponent c.1 c.2
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (ιc c)
    let UZ : Z.Opens := ιc c ⁻¹ᵁ (U ⊓ B.irreducibleComponentOpen c.1)
    have hUn : ∀ y ∈ UZ, IsIntegrallyClosed (Z.presheaf.stalk y) := by
      intro y hy
      have hy' : ιc c y ∈ U ⊓ B.irreducibleComponentOpen c.1 := hy
      have : IsRegularLocalRing (Z.presheaf.stalk y) :=
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isRegularLocalRing_stalk_irreducibleComponent_iff B c.1 c.2 y hy'.2).mpr (hUr _ hy'.1)
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).2
    have hne : (UZ : Set Z).Nonempty := hneC c
    obtain ⟨W, π, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.normalizationExists Z ⟨UZ, hne, hUn⟩
    exact ⟨W, π, hN.1, hNF c W π hN, hN.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.normalizationIsIsoOverNormalLocus π hN UZ hUn⟩
  choose Wc πc hWi hfin hWn hiso using hres
  let W : Scheme.{u} := ∐ Wc
  let π : W ⟶ B := Sigma.desc fun c => πc c ≫ ιc c
  have hπι : ∀ c (w : Wc c), π (Sigma.ι Wc c w) = ιc c (πc c w) := by
    intro c w
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]; rfl
  have hreg_mem : ∀ c (w : Wc c), π (Sigma.ι Wc c w) ∈ U →
      πc c w ∈ ιc c ⁻¹ᵁ (U ⊓ B.irreducibleComponentOpen c.1) := by
    intro c w hw
    rw [hπι] at hw
    exact ⟨hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.mem_irreducibleComponentOpen_of_isRegularLocalRing B c.1 c.2 _ (hrange c _) (hUr _ hw)⟩
  have : ∀ c, IsFinite (πc c) := hfin
  have : ∀ c, IsProper (πc c ≫ ιc c) := fun c => inferInstance
  have : ∀ c, CompactSpace (Wc c) := fun c =>
    QuasiCompact.compactSpace_of_compactSpace (πc c ≫ ιc c)
  have : CompactSpace W := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.compactSpace_sigma Wc
  have : IsZariskiLocalAtSource @LocallyOfFiniteType := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtSource @LocallyQuasiFinite := HasRingHomProperty.instIsZariskiLocalAtSource
  have : LocallyOfFiniteType π := IsZariskiLocalAtSource.sigmaDesc (fun c => inferInstance)
  have : LocallyQuasiFinite π := IsZariskiLocalAtSource.sigmaDesc (fun c => inferInstance)
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have hP : IsProper π := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isProper_sigmaDesc Wc _
  have hF : IsFinite π := IsFinite.of_isProper_of_locallyQuasiFinite π
  have hiso' : IsIso (π ∣_ U) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIso_morphismRestrict_of_bijective_of_isIso_stalkMap π U ?_ ?_ ?_
    · intro w w' hw h
      obtain ⟨c, a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w
      obtain ⟨d, b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w'
      have ha := hreg_mem c a hw
      have hxreg : IsRegularLocalRing (B.presheaf.stalk (ιc c (πc c a))) := hUr _ ha.1
      have hcd : c = d := by
        apply Subtype.ext
        refine _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponent_eq_of_isDomain_stalk (ιc c (πc c a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1 c.2 d.2
          (hrange c _) ?_
        rw [← hπι, h, hπι]; exact hrange d _
      subst hcd
      rw [hπι, hπι] at h
      have h2 := (ιc c).isEmbedding.injective h
      have := hiso c
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.eq_of_apply_eq_of_isIso_morphismRestrict (πc c) _ a b ha h2]
    · intro x hx
      let c : ι := ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
      have hxc : x ∈ c.1 := mem_irreducibleComponent
      have hO := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.mem_irreducibleComponentOpen_of_isRegularLocalRing B c.1 c.2 x hxc (hUr x hx)
      obtain ⟨y, hyx⟩ : x ∈ Set.range (ιc c) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.range_irreducibleComponentι B c.1 c.2).symm.subset hxc
      have hy : y ∈ ιc c ⁻¹ᵁ (U ⊓ B.irreducibleComponentOpen c.1) :=
        show ιc c y ∈ U ⊓ B.irreducibleComponentOpen c.1 by rw [hyx]; exact ⟨hx, hO⟩
      have := hiso c
      obtain ⟨w, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_apply_eq_of_isIso_morphismRestrict (πc c) _ y hy
      exact ⟨Sigma.ι Wc c w, (hπι c w).trans hyx⟩
    · intro w hw
      obtain ⟨c, a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w
      have ha := hreg_mem c a hw
      have := hiso c
      have h1 : IsIso ((πc c).stalkMap a) := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIso_stalkMap_of_isIso_morphismRestrict (πc c) _ a ha
      have h2 : IsIso ((ιc c).stalkMap (πc c a)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIso_stalkMap_irreducibleComponentι B c.1 c.2 _ ha.2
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
      obtain ⟨y, hy⟩ := hneC c
      have := hiso c
      obtain ⟨w', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_apply_eq_of_isIso_morphismRestrict (πc c) _ y hy
      refine ⟨w', ?_⟩
      show π (Sigma.ι Wc c w') ∈ U
      rw [hπι]
      exact hy.1
    obtain ⟨q, hqO, hqS⟩ := nonempty_preirreducible_inter (hO.preimage (Sigma.ι Wc c).continuous)
      ((U.isOpen.preimage π.continuous).preimage (Sigma.ι Wc c).continuous) ⟨a, hwO⟩ hS
    exact ⟨Sigma.ι Wc c q, hqO, hqS⟩
  refine ⟨W, π, hF, fun w => ?_, hiso', hdense⟩
  obtain ⟨c, a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.exists_sigmaι_apply_eq Wc w
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.normal_stalk_sigma_iota Wc c a (hWn c a)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Normalization
