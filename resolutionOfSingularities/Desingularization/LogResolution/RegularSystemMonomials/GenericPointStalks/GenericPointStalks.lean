import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.SemistableReduction.RegularSncBlowups.ComponentsOfReduced.ComponentsOfReducedSchemes
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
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
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals
universe u

namespace GenericPointStalks

theorem stalkSpecializes_genericPoint_injective {X : Scheme.{u}} [IsIntegral X] (x : X) :
    Function.Injective (X.presheaf.stalkSpecializes (genericPoint_specializes x)) := by
  intro a b hab
  have hinj := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  exact hinj hab

theorem ker_stalkMap_eq_comap {Y Z : Scheme.{u}} [IsIntegral Z] (F : Z ⟶ Y) [IsPreimmersion F] (t : Z) :
    RingHom.ker (F.stalkMap t).hom =
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (F.base (genericPoint Z)))).comap
        (Y.presheaf.stalkSpecializes ((genericPoint_specializes t).map F.continuous)).hom := by
  let _ : Field (Z.presheaf.stalk (genericPoint Z)) := (inferInstance : Field Z.functionField)
  have hsurj : Function.Surjective (F.stalkMap (genericPoint Z)).hom :=
    F.stalkMap_surjective (genericPoint Z)
  have hmax : RingHom.ker (F.stalkMap (genericPoint Z)).hom =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk (F.base (genericPoint Z))) :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)
  have hsq := Scheme.Hom.stalkSpecializes_stalkMap F (genericPoint Z) t (genericPoint_specializes t)
  ext a
  rw [RingHom.mem_ker, Ideal.mem_comap, ← hmax, RingHom.mem_ker]
  have h2 : (F.stalkMap (genericPoint Z)).hom
      ((Y.presheaf.stalkSpecializes ((genericPoint_specializes t).map F.continuous)).hom a) =
      (Z.presheaf.stalkSpecializes (genericPoint_specializes t)).hom ((F.stalkMap t).hom a) := by
    have := congrArg (fun φ => CommRingCat.Hom.hom φ a) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using this
  rw [h2]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply stalkSpecializes_genericPoint_injective t
    rw [map_zero]
    exact h

theorem isRegularLocalRing_quotient_of_surjective {A B : Type u} [CommRing A] [CommRing B] [IsRegularLocalRing B] (φ : A →+* B)
    (hs : Function.Surjective φ) (P : Ideal A) (hP : RingHom.ker φ = P) : IsRegularLocalRing (A ⧸ P) := by
  subst hP
  exact IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs).symm

end GenericPointStalks

open GenericPointStalks in
theorem exists_generic_points_of_reduced_ideal (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) (I : Y.IdealSheafData) [IsReduced I.subscheme]
    (hI : I ≠ ⊥) :
    ∃ (h : ℕ) (η : Fin h → Y) (ISg : Y.IdealSheafData),
      (∀ y, y ∈ I.support ↔ ∃ i, η i ⤳ y) ∧ (∀ i j, η i ⤳ η j → i = j) ∧
      (∀ y, y ∈ ISg.support ↔ y ∈ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I) ∧ (∀ i, η i ∉ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I) ∧
      (∀ i, η i ≠ genericPoint Y) ∧
      (∀ y i j, i ≠ j → η i ⤳ y → η j ⤳ y → y ∈ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I) ∧
      ∀ i y (hy : η i ⤳ y), y ∉ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I →
        IsRegularLocalRing (Y.presheaf.stalk y ⧸
          (IsLocalRing.maximalIdeal (Y.presheaf.stalk (η i))).comap (Y.presheaf.stalkSpecializes hy).hom) := by
  classical
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ f)
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace (I.subschemeι ≫ f)
  have : AlgebraicGeometry.IsNoetherian I.subscheme := AlgebraicGeometry.IsNoetherian.mk
  have hfin : (irreducibleComponents I.subscheme).Finite := finite_irreducibleComponents_of_isNoetherian
  have : Finite (irreducibleComponents I.subscheme) := hfin.to_subtype
  let e : Fin (Nat.card (irreducibleComponents I.subscheme)) ≃ irreducibleComponents I.subscheme :=
    (Finite.equivFin _).symm
  let Z : Fin (Nat.card (irreducibleComponents I.subscheme)) → TopologicalSpace.Closeds I.subscheme :=
    fun i => ⟨(e i).1, isClosed_of_mem_irreducibleComponents _ (e i).2⟩
  have hZmem : ∀ i, (Z i : Set I.subscheme) ∈ irreducibleComponents I.subscheme := fun i => (e i).2
  have hmax : ∀ i, Maximal IsIrreducible (Z i : Set I.subscheme) := hZmem
  have hZinj : ∀ i j, (Z i : Set I.subscheme) = Z j → i = j :=
    fun i j hij => e.injective (Subtype.ext hij)
  have hZcov : ∀ x : I.subscheme, ∃ i, x ∈ Z i := by
    intro x
    refine ⟨e.symm ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩
    show x ∈ ((e (e.symm ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩)).1 :
      Set I.subscheme)
    rw [e.apply_symm_apply]
    exact mem_irreducibleComponent
  obtain ⟨hint, -, -, hopen, hdense, hregW⟩ :=
    Desingularization.SemistableReduction.RegularSncBlowups.ComponentsOfReduced.integral_components_of_reduced
      k I.subscheme (I.subschemeι ≫ f) _ Z hZmem hZinj hZcov
  let g : Fin (Nat.card (irreducibleComponents I.subscheme)) → I.subscheme := fun i =>
    have := hint i
    (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.base
      (genericPoint (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme)
  have hg : ∀ i, IsGenericPoint (g i) (Z i : Set I.subscheme) := by
    intro i
    have := hint i
    have h1 := (genericPoint_spec (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme).image
      (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι.continuous
    have h2 : closure ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι '' Set.univ) =
        (Z i : Set I.subscheme) := by
      rw [Set.image_univ, Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal, (Z i).isClosed.closure_eq]
    rw [← h2]
    exact h1
  have hemb := I.subschemeι.isEmbedding
  have hind := hemb.isInducing
  have hηsupp : ∀ i, I.subschemeι.base (g i) ∈ (I.support : Set Y) := by
    intro i
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨g i, rfl⟩
  have hsing : ∀ x : I.subscheme, I.subschemeι.base x ∈ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I ↔
      ¬ IsRegularLocalRing (I.subscheme.presheaf.stalk x) := by
    intro x
    show I.subschemeι.base x ∈
      (I.subschemeι '' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus I.subscheme) ↔ _
    rw [Set.mem_image]
    constructor
    · rintro ⟨x', hx', hxx'⟩
      have hx'x : x' = x := hemb.injective hxx'
      subst hx'x
      exact hx'
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hSgclosed : IsClosed (Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I) := by
    show IsClosed (I.subschemeι '' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus I.subscheme)
    exact I.subschemeι.isClosedEmbedding.isClosedMap _ hopen.isClosed_compl
  have greg : ∀ i, IsRegularLocalRing (I.subscheme.presheaf.stalk (g i)) := by
    intro i
    let V : Set I.subscheme := ⋂ j ∈ {j | j ≠ i}, (Z j : Set I.subscheme)ᶜ
    have hVo : IsOpen V := (Set.toFinite _).isOpen_biInter (fun j _ => (Z j).isClosed.isOpen_compl)
    have hgV : g i ∈ V := by
      refine Set.mem_iInter₂.2 fun j hji => ?_
      intro hgj
      have hsub : (Z i : Set I.subscheme) ⊆ Z j := by
        rw [← (hg i).def]
        exact closure_minimal (Set.singleton_subset_iff.2 hgj) (Z j).isClosed
      exact hji (hZinj i j (Maximal.eq_of_subset (hmax i) (hmax j).1 hsub)).symm
    obtain ⟨x, hxV, hxreg⟩ := hdense.inter_open_nonempty V hVo ⟨g i, hgV⟩
    obtain ⟨j, hxj⟩ := hZcov x
    have hji : j = i := by
      by_contra hne
      exact (Set.mem_iInter₂.1 hxV j hne) hxj
    rw [hji] at hxj
    exact ((hg i).specializes hxj).mem_open hopen hxreg
  refine ⟨Nat.card (irreducibleComponents I.subscheme), fun i => I.subschemeι.base (g i),
    Scheme.IdealSheafData.vanishingIdeal ⟨_, hSgclosed⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      have hy' : y ∈ (I.support : Set Y) := hy
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy'
      obtain ⟨x, rfl⟩ := hy'
      obtain ⟨i, hi⟩ := hZcov x
      exact ⟨i, ((hg i).specializes hi).map I.subschemeι.continuous⟩
    · rintro ⟨i, hi⟩
      show y ∈ (I.support : Set Y)
      exact hi.mem_closed I.support.isClosed (hηsupp i)
  · intro i j hij
    have hij' : g i ⤳ g j := (hind.specializes_iff (x := g i) (y := g j)).1 hij
    have hsub : (Z j : Set I.subscheme) ⊆ Z i := by
      rw [← (hg j).def]
      exact closure_minimal (Set.singleton_subset_iff.2 ((hg i).specializes_iff_mem.1 hij')) (Z i).isClosed
    exact (hZinj j i (Maximal.eq_of_subset (hmax j) (hmax i).1 hsub)).symm
  · intro y
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Iff.rfl
  · intro i hmem
    exact ((hsing (g i)).1 hmem) (greg i)
  · intro i heq
    apply Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.genericPoint_not_mem_support hI
    show genericPoint Y ∈ (I.support : Set Y)
    rw [← heq]
    exact hηsupp i
  · intro y i j hij hi hj
    have hy : y ∈ (I.support : Set Y) := hi.mem_closed I.support.isClosed (hηsupp i)
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy
    obtain ⟨x, rfl⟩ := hy
    have hxi : x ∈ (Z i : Set I.subscheme) :=
      (hg i).specializes_iff_mem.1 ((hind.specializes_iff (x := g i) (y := x)).1 hi)
    have hxj : x ∈ (Z j : Set I.subscheme) :=
      (hg j).specializes_iff_mem.1 ((hind.specializes_iff (x := g j) (y := x)).1 hj)
    refine (hsing x).2 fun hreg => hij (hZinj i j ?_)
    exact Desingularization.SemistableReduction.RegularSncBlowups.ComponentsOfReduced.eq_of_mem_of_isRegularLocalRing
      (hZmem i) (hZmem j) x hxi hxj hreg
  · intro i y hy hyns
    have hy' : y ∈ (I.support : Set Y) := hy.mem_closed I.support.isClosed (hηsupp i)
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy'
    obtain ⟨x, hxy⟩ := hy'
    have hy2 : I.subschemeι.base (g i) ⤳ I.subschemeι.base x := by
      rw [hxy]
      exact hy
    have hxi : x ∈ (Z i : Set I.subscheme) :=
      (hg i).specializes_iff_mem.1 ((hind.specializes_iff (x := g i) (y := x)).1 hy2)
    have hxreg : IsRegularLocalRing (I.subscheme.presheaf.stalk x) := by
      by_contra hn
      apply hyns
      rw [← hxy]
      exact (hsing x).2 hn
    have hx' : x ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hxi
    obtain ⟨t, rfl⟩ := hx'
    have := hint i
    have hWreg : IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme.presheaf.stalk t) :=
      ((hregW i t).1 hxreg).1
    have htrans : ∀ (p q y₁ y₂ : Y) (_ : p = q) (_ : y₁ = y₂) (h₁ : p ⤳ y₁) (h₂ : q ⤳ y₂),
        IsRegularLocalRing (Y.presheaf.stalk y₁ ⧸
          (IsLocalRing.maximalIdeal (Y.presheaf.stalk p)).comap (Y.presheaf.stalkSpecializes h₁).hom) →
        IsRegularLocalRing (Y.presheaf.stalk y₂ ⧸
          (IsLocalRing.maximalIdeal (Y.presheaf.stalk q)).comap (Y.presheaf.stalkSpecializes h₂).hom) := by
      intro p q y₁ y₂ hp hy₁ h₁ h₂ hr
      subst hp hy₁
      exact hr
    have hsurj : Function.Surjective (((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι ≫ I.subschemeι).stalkMap t).hom :=
      Scheme.Hom.stalkMap_surjective _ t
    have hker := ker_stalkMap_eq_comap ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι ≫ I.subschemeι) t
    have key := isRegularLocalRing_quotient_of_surjective
      (((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι ≫ I.subschemeι).stalkMap t).hom hsurj _ hker
    have hp : ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι ≫ I.subschemeι).base
        (genericPoint (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme) = I.subschemeι.base (g i) := by
      rfl
    have hq : ((Scheme.IdealSheafData.vanishingIdeal (Z i)).subschemeι ≫ I.subschemeι).base t = y := by
      rw [← hxy]
      rfl
    exact htrans _ _ _ _ hp hq _ hy key

end Desingularization.LogResolution.RegularSystemMonomials
