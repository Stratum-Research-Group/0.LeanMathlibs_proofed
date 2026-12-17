import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate (p : ℕ) [Fact p.Prime] (R : ℕ) (d : Fin R) : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R, ⊤) :=
  (Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ (X (Sum.inl d)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates {n : ℕ} (e : Fin n → Fin R) (S : Finset (Fin n)) : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R, ⊤) :=
  ∑ i ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate p R (e i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMap_map_ΓSpecIso_inv {A B : CommRingCat.{u}} (f : A ⟶ B) (a : A) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso A).inv a) = (Scheme.ΓSpecIso B).inv (f a) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel {B : Type u} [CommRing B] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* B) :
    Spec (CommRingCat.of B) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R :=
  Spec.map (CommRingCat.ofHom φ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_isClosedImmersion {B : Type u} [CommRing B] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* B) (hφ : Function.Surjective φ) :
    IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ) :=
  IsClosedImmersion.spec_of_surjective _ hφ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_modelCoordinate {B : Type u} [CommRing B] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* B) (k : Fin 2) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R k) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (φ (Ideal.Quotient.mk _ (X (Sum.inr k)))) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMap_map_ΓSpecIso_inv _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_coordinate {B : Type u} [CommRing B] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* B) (d : Fin R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate p R d) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (φ (Ideal.Quotient.mk _ (X (Sum.inl d)))) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMap_map_ΓSpecIso_inv _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_sumOfCoordinates {B : Type u} [CommRing B] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* B) {n : ℕ} (e : Fin n → Fin R)
    (S : Finset (Fin n)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (∑ i ∈ S, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i))))) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_coordinate φ (e i)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)] (S : Finset (Fin n)) :
    (∀ i, A i) →+* (∀ i : S, A i) :=
  RingHom.pi fun i => Pi.evalRingHom A i.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_apply {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)] (S : Finset (Fin n)) (x : ∀ i, A i)
    (i : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S x i = x i.1 := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_surjective {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)] (S : Finset (Fin n)) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S) := by
  classical
  intro y
  refine ⟨fun i => if h : i ∈ S then y ⟨i, h⟩ else 0, ?_⟩
  funext i
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_apply, i.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_sum_single_one {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)] (S S' : Finset (Fin n)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S (∑ i ∈ S', Pi.single i 1) = fun i => if i.1 ∈ S' then 1 else 0 := by
  classical
  funext i
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_apply, Finset.sum_apply]
  simp

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
