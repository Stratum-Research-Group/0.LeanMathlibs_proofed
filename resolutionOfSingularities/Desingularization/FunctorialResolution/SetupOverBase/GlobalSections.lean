import Desingularization.FunctorialResolution.SetupOverBase.SpecVariety
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.FunctorialResolution

universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

variable {k : Type u} [Field k]

attribute [local instance] globalSectionsAlgebra

lemma globalSections_finiteType (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] : Algebra.FiniteType k Γ(W.scheme, ⊤) := by
  have h1 : W.structureMap.appTop.hom.FiniteType :=
    HasRingHomProperty.iff_of_isAffine.mp W.locally_of_finite_type
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, by simp⟩)
  rw [globalSectionsAlgebra.eq_1]
  exact h1.comp h2

lemma globalSections_isReduced (W : Desingularization.Functorial.Variety k) : IsReduced Γ(W.scheme, ⊤) := by
  haveI := W.reduced
  exact AlgebraicGeometry.IsReduced.component_reduced ⊤

lemma map_isPrime_and_comap_eq_of_away {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (g : A) [IsLocalization.Away g B]
    (P : Ideal A) (hP : P.IsPrime) (hg : g ∉ P) :
    (P.map (algebraMap A B)).IsPrime ∧ (P.map (algebraMap A B)).comap (algebraMap A B) = P := by
  have hd : Disjoint (Submonoid.powers g : Set A) (P : Set A) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact hg (hP.mem_of_pow_mem n hx)
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) B P hP hd,
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) B hP hd⟩

lemma algebraMap_globalSections_specVariety (C : Type u) [CommRing C] [Algebra k C] [Algebra.FiniteType k C] [IsReduced C] (c : k) :
    algebraMap k Γ((specVariety (k := k) C).scheme, ⊤) c = (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (algebraMap k C c) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k C))
  exact (congrArg (fun f => CommRingCat.Hom.hom f c) h).symm

end Desingularization.FunctorialResolution.SetupOverBase
