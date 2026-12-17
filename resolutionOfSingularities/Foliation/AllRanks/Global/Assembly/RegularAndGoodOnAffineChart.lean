import Mathlib
import Foliation.AllRanks.Global.Assembly.SchemeSectionBridge
import Foliation.AllRanks.Global.Assembly.SubalgebraLocalizationDerivations
import Foliation.Compat.Regularity.RegularLocusOpen
import Foliation.Compat.Algebra.DimensionFormula
import Foliation.AllRanks.Global.Assembly.DerivationQuotientLocalization
import Foliation.AllRanks.Global.Assembly.DirectSummandGoodLocal

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Assembly

open AlgebraicGeometry CategoryTheory IsLocalRing Statement RationalCharts Local.GoodLocus

section Conj

variable {k O O' : Type u} [Field k] [CommRing O] [Algebra k O] [IsLocalRing O] [CommRing O'] [Algebra k O']
  [IsLocalRing O']

private noncomputable def derivationAlgEquivConj (φ : O ≃ₐ[k] O') :
    Derivation k O O ≃ₛₗ[(φ.toRingEquiv : O →+* O')] Derivation k O' O' where
  toFun := conjDerivation φ
  invFun := conjDerivation φ.symm
  map_add' := conjDerivation_add φ
  map_smul' c δ := conjDerivation_smul φ c δ
  left_inv := conjDerivation_symm_conjDerivation φ
  right_inv δ' := by simpa using conjDerivation_symm_conjDerivation φ.symm δ'

theorem exists_isChartCompletionMap_of_conj (φ : O ≃ₐ[k] O') {TT : Submodule O (Derivation k O O)}
    {TT' : Submodule O' (Derivation k O' O')} (h1 : ∀ δ ∈ TT, conjDerivation φ δ ∈ TT')
    (h2 : ∀ δ' ∈ TT', conjDerivation φ.symm δ' ∈ TT) (h : ∃ C, IsCompl TT C) : ∃ C', IsCompl TT' C' := by
  obtain ⟨C, hC⟩ := h
  let e := derivationAlgEquivConj φ
  have hmap : TT.map e.toLinearMap = TT' := by
    ext δ'
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      exact h1 δ hδ
    · intro hδ'
      refine ⟨conjDerivation φ.symm δ', h2 δ' hδ', ?_⟩
      show conjDerivation φ (conjDerivation φ.symm δ') = δ'
      simpa using conjDerivation_symm_conjDerivation φ.symm δ'
  refine ⟨C.map e.toLinearMap, ?_⟩
  rw [← hmap]
  exact (Submodule.orderIsoMapComap e).isCompl hC

end Conj

section Pt

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
  (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))

theorem isChartCompletionMap_foliationStalk_iff_subringTangent_stalkSubalgebra (y : X) :
    letI := functionFieldAlgebra f
    letI := stalkAlgebra f y
    (∃ C, IsCompl (foliationStalk f F y) C) ↔ ∃ C, IsCompl (foliationTangentSubmodule F (Curves.GaloisCharts.stalkSubalgebra f y)) C := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  have h1 := conj_foliationStalk_mem_subringTangent f F y
  have h2 := conj_subringTangent_mem_foliationStalk f F y
  constructor
  · exact exists_isChartCompletionMap_of_conj (stalkEquivLocalSubalgebra f y) h1 h2
  · refine exists_isChartCompletionMap_of_conj (stalkEquivLocalSubalgebra f y).symm h2 ?_
    intro δ hδ
    rw [AlgEquiv.symm_symm]
    exact h1 δ hδ

end Pt

section Loc

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (F : Submodule K (Derivation k K K))

theorem isChartCompletionMap_localizeDerivationModule_iff_subringTangent_localization (S : Subalgebra k K) (hS : S.FG) (Q : Ideal S) [Q.IsPrime] :
    (∃ C, IsCompl (localizeDerivationModule (foliationTangentSubmodule F S) Q) C) ↔ ∃ C, IsCompl (foliationTangentSubmodule F (localizationAt S Q)) C := by
  constructor
  · exact exists_isChartCompletionMap_of_conj (localizationAtPrimeEquivSubalgebraLocalization S Q) (conj_localizeDerivationModule_mem_subringTangent_localization F S Q)
      (conj_subringTangent_localization_mem_localizeDerivationModule F S hS Q)
  · exact exists_isChartCompletionMap_of_conj (localizationAtPrimeEquivSubalgebraLocalization S Q).symm (conj_subringTangent_localization_mem_localizeDerivationModule F S hS Q)
      (conj_symm_symm_localizeDerivationModule_mem_subringTangent_localization F S Q)

theorem isRegularLocalRing_congr_subalgebra (R R' : Subalgebra k K) (h : R = R') : IsRegularLocalRing R ↔ IsRegularLocalRing R' := by
  subst h
  exact Iff.rfl

theorem isChartCompletionMap_subringTangent_congr (R R' : Subalgebra k K) (h : R = R') :
    (∃ C, IsCompl (foliationTangentSubmodule F R) C) ↔ ∃ C, IsCompl (foliationTangentSubmodule F R') C := by
  subst h
  exact Iff.rfl

theorem isFreeStronglyGoodAtSubring_congr_iff (R R' : Subalgebra k K) (h : R = R') : IsFreeStronglyGoodAtSubring F R ↔ IsFreeStronglyGoodAtSubring F R' := by
  subst h
  exact Iff.rfl

end Loc

section Pt2

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
  (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))

theorem isRegularPointOfFoliation_iff_sectionSubalgebra_localization [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (y : X) (hy : y ∈ U) :
    letI := functionFieldAlgebra f
    IsRegularPointOfFoliation f F y ↔ IsRegularLocalRing (Localization.AtPrime (vanishingPrimeOfPoint f U y hy)) ∧
      ∃ C, IsCompl (localizeDerivationModule (foliationTangentSubmodule F (sectionSubalgebra f U)) (vanishingPrimeOfPoint f U y hy)) C := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  have hS := sectionSubalgebra_fg f U hU
  have he := stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime f U hU y hy
  refine Iff.and ((isRegularLocalRing_stalk_iff_stalkSubalgebra f y).trans ((isRegularLocalRing_congr_subalgebra _ _ he).trans (isRegularLocalRing_subalgebraLocalization_iff _ _))) ?_
  exact (isChartCompletionMap_foliationStalk_iff_subringTangent_stalkSubalgebra f F y).trans ((isChartCompletionMap_subringTangent_congr F _ _ he).trans (isChartCompletionMap_localizeDerivationModule_iff_subringTangent_localization F _ hS _).symm)

theorem isFreeStronglyGoodStalk_iff_sectionSubalgebra_localization [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (y : X) (hy : y ∈ U) :
    letI := functionFieldAlgebra f
    IsFreeStronglyGoodStalk f F y ↔
      Module.Free (Localization.AtPrime (vanishingPrimeOfPoint f U y hy))
        (localizeDerivationModule (foliationTangentSubmodule F (sectionSubalgebra f U)) (vanishingPrimeOfPoint f U y hy)) ∧
      Module.Finite (Localization.AtPrime (vanishingPrimeOfPoint f U y hy))
        (localizeDerivationModule (foliationTangentSubmodule F (sectionSubalgebra f U)) (vanishingPrimeOfPoint f U y hy)) ∧
      IsStronglyGood (localizeDerivationModule (foliationTangentSubmodule F (sectionSubalgebra f U)) (vanishingPrimeOfPoint f U y hy)) := by
  letI := functionFieldAlgebra f
  have hS := sectionSubalgebra_fg f U hU
  have he := stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime f U hU y hy
  exact (isFreeStronglyGoodStalk_iff_isFreeStronglyGoodAtSubring_stalkSubalgebra f F y).trans ((isFreeStronglyGoodAtSubring_congr_iff F _ _ he).trans (isFreeStronglyGoodAtSubring_subalgebraLocalization_iff_localizeDerivationModule F _ hS _))

end Pt2

end Foliation.AllRanks.Global.Assembly
