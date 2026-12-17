import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecomposition
import Desingularization.SemistableReduction.SchemeModels.OpennessOfRegularLocus
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModel
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
universe u
namespace ComponentsOfReduced

variable {X : Scheme.{u}}

theorem eq_of_mem_of_isRegularLocalRing {C D : Set X} (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X)
    (x : X) (hxC : x ∈ C) (hxD : x ∈ D) (hr : IsRegularLocalRing (X.presheaf.stalk x)) : C = D := by
  have hdom : IsDomain (X.presheaf.stalk x) := inferInstance
  have hirr : IsIrreducible (Set.range (X.fromSpecStalk x)) := by
    rw [← Set.image_univ]
    haveI : IrreducibleSpace (PrimeSpectrum (X.presheaf.stalk x)) := inferInstance
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (X.presheaf.stalk x))).image _ (X.fromSpecStalk x).continuous.continuousOn
  have key : ∀ E ∈ irreducibleComponents X, x ∈ E → E = closure (Set.range (X.fromSpecStalk x)) := by
    intro E hE hxE
    have hEc : IsClosed E := isClosed_of_mem_irreducibleComponents E hE
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hE.1 hEc
    have hξx : ξ ⤳ x := by
      rw [specializes_iff_mem_closure, hξ.def]
      exact hxE
    have hmem : ξ ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hξx
    have hsub : E ⊆ closure (Set.range (X.fromSpecStalk x)) := by
      rw [← hξ.def]
      exact closure_mono (Set.singleton_subset_iff.mpr hmem)
    exact (hE.eq_of_subset hirr.closure hsub)
  rw [key C hC hxC, key D hD hxD]

theorem isIso_stalkMap_subschemeι_of_subset_support [IsReduced X] (I : X.IdealSheafData) (U : X.Opens) (hU : (U : Set X) ⊆ I.support)
    (y : I.subscheme) (hy : I.subschemeι y ∈ U) : IsIso (I.subschemeι.stalkMap y) := by
  haveI : Surjective (I.subschemeι ∣_ U) := by
    constructor
    rintro ⟨u, hu⟩
    have hu' : u ∈ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hU hu
    obtain ⟨z, rfl⟩ := hu'
    refine ⟨⟨z, hu⟩, ?_⟩
    apply Subtype.ext
    simp only [morphismRestrict_base]
    rfl
  haveI : IsIso (I.subschemeι ∣_ U) := isIso_of_isClosedImmersion_of_surjective _
  have e := morphismRestrictStalkMap I.subschemeι U ⟨y, hy⟩
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp
    (((isIso_iff_isIso_stalkMap (I.subschemeι ∣_ U)).mp inferInstance).2 ⟨y, hy⟩)

theorem isRegularLocalRing_stalk_iff_of_isIso (I : X.IdealSheafData) (y : I.subscheme) (h : IsIso (I.subschemeι.stalkMap y)) :
    IsRegularLocalRing (X.presheaf.stalk (I.subschemeι y)) ↔ IsRegularLocalRing (I.subscheme.presheaf.stalk y) := by
  let e := (asIso (I.subschemeι.stalkMap y)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩

variable (k : Type u) [Field k]

private lemma range_subschemeι_vanishingIdeal' (Z : Closeds X) :
    Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (Z : Set X) := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]

private lemma isIntegral_subscheme_vanishingIdeal' (Z : Closeds X) (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  have hemb := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.isClosedEmbedding
  have hirr : IsIrreducible (Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) := by
    rw [range_subschemeι_vanishingIdeal']
    exact hZ
  haveI : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    (Homeomorph.irreducibleSpace_iff hemb.isEmbedding.toHomeomorph).mpr
      (isIrreducible_iff_irreducibleSpace.mp hirr)
  haveI : IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal X Z
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma isOpen_regularLocus_of_model [Desingularization.PerfectBaseField k] (S : Scheme.{u}) [IsIntegral S]
    (g : S ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g] :
    IsOpen {y : S | IsRegularLocalRing (S.presheaf.stalk y)} := by
  letI : Algebra k S.functionField := RingHom.toAlgebra
    ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom.comp
      (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom))
  exact Desingularization.SemistableReduction.SchemeModels.regularLocusIsOpen k
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k)
    S.functionField S ⟨g, inferInstance, inferInstance, inferInstance, RingHom.id _, Function.bijective_id,
      fun _ => rfl⟩

private lemma isRegularLocalRing_iff_of_components {m : ℕ} (Z : Fin m → Closeds X)
    (hZ : ∀ i, (Z i : Set X) ∈ irreducibleComponents X) (hinj : ∀ i j, (Z i : Set X) = Z j → i = j)
    (hcov : ∀ x : X, ∃ i, x ∈ Z i) [IsReduced X] (i : Fin m)
    (I : X.IdealSheafData) (hIs : (I.support : Set X) = Z i) (y : I.subscheme) :
    IsRegularLocalRing (X.presheaf.stalk (I.subschemeι y)) ↔
      (IsRegularLocalRing (I.subscheme.presheaf.stalk y) ∧ ∀ j ≠ i, I.subschemeι y ∉ Z j) := by
  have hx : I.subschemeι y ∈ (Z i : Set X) := by
    rw [← hIs, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y, rfl⟩
  let W : Set X := ⋃ j ∈ {j : Fin m | j ≠ i}, (Z j : Set X)
  have hW : IsClosed W := (Set.toFinite _).isClosed_biUnion (fun j _ => (Z j).isClosed)
  let U : X.Opens := ⟨Wᶜ, hW.isOpen_compl⟩
  have hU : (U : Set X) ⊆ I.support := by
    intro z hz
    rw [hIs]
    obtain ⟨j, hj⟩ := hcov z
    by_cases hji : j = i
    · subst hji
      exact hj
    · exact absurd (Set.mem_biUnion (show j ∈ {j : Fin m | j ≠ i} from hji) hj) hz
  have hmemU : I.subschemeι y ∈ U ↔ ∀ j ≠ i, I.subschemeι y ∉ Z j := by
    show I.subschemeι y ∈ Wᶜ ↔ _
    simp only [W, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
    constructor
    · intro h j hj hmem
      exact h j hj hmem
    · intro h j hj hmem
      exact h j hj hmem
  constructor
  · intro hr
    have hnot : ∀ j ≠ i, I.subschemeι y ∉ Z j := by
      intro j hj hmem
      exact hj (hinj i j (eq_of_mem_of_isRegularLocalRing (hZ i) (hZ j) _ hx hmem hr)).symm
    exact ⟨(isRegularLocalRing_stalk_iff_of_isIso I y
      (isIso_stalkMap_subschemeι_of_subset_support I U hU y (hmemU.mpr hnot))).mp hr, hnot⟩
  · rintro ⟨hr, hnot⟩
    exact (isRegularLocalRing_stalk_iff_of_isIso I y
      (isIso_stalkMap_subschemeι_of_subset_support I U hU y (hmemU.mpr hnot))).mpr hr

theorem integral_components_of_reduced [Desingularization.PerfectBaseField k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsReduced X] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (m : ℕ) (Z : Fin m → Closeds X)
    (hZ : ∀ i, (Z i : Set X) ∈ irreducibleComponents X) (hinj : ∀ i j, (Z i : Set X) = Z j → i = j)
    (hcov : ∀ x : X, ∃ i, x ∈ Z i) :
    (∀ i, IsIntegral (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme) ∧
    (⨅ i, Scheme.IdealSheafData.vanishingIdeal (Z i)) = ⊥ ∧ (∀ x : X, ∃ i, x ∈ Z i) ∧
    IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} ∧
    Dense {x : X | IsRegularLocalRing (X.presheaf.stalk x)} ∧
    ∀ i (y : (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme),
      (IsRegularLocalRing (X.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base y)) ↔
        (IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme.presheaf.stalk y) ∧
          ∀ j ≠ i, (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base y ∉ Z j)) := by
  have hint : ∀ i, IsIntegral (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme :=
    fun i => isIntegral_subscheme_vanishingIdeal' (Z i) (hZ i).1
  have hiff : ∀ i (y : (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme),
      (IsRegularLocalRing (X.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι y)) ↔
        (IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme.presheaf.stalk y) ∧
          ∀ j ≠ i, (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι y ∉ Z j)) :=
    fun i y => isRegularLocalRing_iff_of_components Z hZ hinj hcov i _
      (Scheme.IdealSheafData.coe_support_vanishingIdeal _) y
  have hrange : ∀ i, Set.range (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι = (Z i : Set X) :=
    fun i => range_subschemeι_vanishingIdeal' (Z i)
  
  have hoff : ∀ i, IsOpen {x : X | ∀ j ≠ i, x ∉ Z j} := by
    intro i
    have : {x : X | ∀ j ≠ i, x ∉ Z j} = (⋃ j ∈ {j : Fin m | j ≠ i}, (Z j : Set X))ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact ⟨fun h j hj hx => h j hj hx, fun h j hj hx => h j hj hx⟩
    rw [this]
    exact ((Set.toFinite _).isClosed_biUnion (fun j _ => (Z j).isClosed)).isOpen_compl
  refine ⟨hint, ?_, hcov, ?_, ?_, hiff⟩
  · have htop : (⨆ i, Z i) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨i, hi⟩ := hcov x
      exact (le_iSup Z i : Z i ≤ ⨆ j, Z j) hi
    rw [← Scheme.IdealSheafData.vanishingIdeal_iSup, htop, Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.nilradical_eq_bot]
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨i, hi⟩ := hcov x
    set I := Scheme.IdealSheafData.vanishingIdeal (Z i) with hI
    haveI := hint i
    have hxr : x ∈ Set.range I.subschemeι := by rw [hrange i]; exact hi
    obtain ⟨y, rfl⟩ := hxr
    have hR : IsOpen {w : I.subscheme | IsRegularLocalRing (I.subscheme.presheaf.stalk w)} :=
      isOpen_regularLocus_of_model k I.subscheme (I.subschemeι ≫ f)
    have hy := (hiff i y).mp hx
    refine ⟨{z : X | ∀ j ≠ i, z ∉ Z j} ∩ (I.subschemeι '' {w | IsRegularLocalRing (I.subscheme.presheaf.stalk w)}ᶜ)ᶜ,
      ?_, ?_, ?_⟩
    · rintro z ⟨hz1, hz2⟩
      have hzr : z ∈ Set.range I.subschemeι := by
        rw [hrange i]
        obtain ⟨j, hj⟩ := hcov z
        by_cases hji : j = i
        · subst hji; exact hj
        · exact absurd hj (hz1 j hji)
      obtain ⟨w, rfl⟩ := hzr
      have hw : IsRegularLocalRing (I.subscheme.presheaf.stalk w) := by
        by_contra hw
        exact hz2 ⟨w, hw, rfl⟩
      exact (hiff i w).mpr ⟨hw, hz1⟩
    · exact (hoff i).inter (I.subschemeι.isClosedEmbedding.isClosedMap _ hR.isClosed_compl).isOpen_compl
    · refine ⟨hy.2, ?_⟩
      rintro ⟨w, hw, hwy⟩
      rw [I.subschemeι.isClosedEmbedding.injective hwy] at hw
      exact hw hy.1
  · intro x
    obtain ⟨i, hi⟩ := hcov x
    set I := Scheme.IdealSheafData.vanishingIdeal (Z i) with hI
    haveI := hint i
    set η := genericPoint I.subscheme
    have hreg : IsRegularLocalRing (I.subscheme.presheaf.stalk η) :=
      inferInstanceAs (IsRegularLocalRing I.subscheme.functionField)
    have hsub : (Z i : Set X) ⊆ closure {I.subschemeι η} := by
      rw [← hrange i]
      rintro _ ⟨w, rfl⟩
      rw [← specializes_iff_mem_closure]
      exact ((genericPoint_spec I.subscheme).specializes (Set.mem_univ w)).map I.subschemeι.continuous
    have hnot : ∀ j ≠ i, I.subschemeι η ∉ Z j := by
      intro j hj hmem
      have h1 : closure {I.subschemeι η} ⊆ (Z j : Set X) :=
        closure_minimal (Set.singleton_subset_iff.mpr hmem) (Z j).isClosed
      exact hj (hinj i j ((hZ i).eq_of_subset (hZ j).1 (hsub.trans h1))).symm
    have hηreg : I.subschemeι η ∈ {x : X | IsRegularLocalRing (X.presheaf.stalk x)} :=
      (hiff i η).mpr ⟨hreg, hnot⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hηreg) (hsub hi)

end ComponentsOfReduced

open ComponentsOfReduced in
theorem existsIntegralComponentDecomposition_of_perfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.RegularSncBlowups.ExistsIntegralComponentDecomposition k := by
  intro X f _ _ _ _
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsNoetherian X := ⟨⟩
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  let s := hfin.toFinset
  let e : s ≃ Fin s.card := s.equivFin
  have hmem : ∀ j : Fin s.card, ((e.symm j : s) : Set X) ∈ irreducibleComponents X :=
    fun j => hfin.mem_toFinset.mp (e.symm j).2
  let Z : Fin s.card → Closeds X := fun j =>
    ⟨(e.symm j : s), isClosed_of_mem_irreducibleComponents _ (hmem j)⟩
  have hZ : ∀ i, (Z i : Set X) ∈ irreducibleComponents X := hmem
  have hinj : ∀ i j, (Z i : Set X) = Z j → i = j := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  have hcov : ∀ x : X, ∃ i, x ∈ Z i := by
    intro x
    refine ⟨e ⟨irreducibleComponent x, hfin.mem_toFinset.mpr (irreducibleComponent_mem_irreducibleComponents x)⟩, ?_⟩
    show x ∈ ((e.symm (e _) : s) : Set X)
    rw [Equiv.symm_apply_apply]
    exact mem_irreducibleComponent
  exact ⟨s.card, Z, integral_components_of_reduced k X f s.card Z hZ hinj hcov⟩

end Desingularization.SemistableReduction.RegularSncBlowups
