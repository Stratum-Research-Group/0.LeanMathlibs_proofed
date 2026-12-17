import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.Generators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.PieceMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.ClosedEmbedding
open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_disjoint {R n : ℕ} {A : Fin n → Type u} [∀ i, CommRing (A i)]
    (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (e : Fin n → Fin R)
    (he : ∀ i, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1) {S S' : Finset (Fin n)}
    (h : Disjoint S S') : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) ∩ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S') = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx, hx'⟩
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_subset_basicOpen φ e he (le_refl S') hx'
  have hempty := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_inter_basicOpen_eq_empty φ e he h
  exact (Set.eq_empty_iff_forall_notMem.mp hempty) x ⟨hx, hb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_specMapToModel_inter_basicOpen {R n : ℕ} {A : Fin n → Type u} [∀ i, CommRing (A i)]
    (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (e : Fin n → Fin R)
    (he : ∀ i, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1) (S : Finset (Fin n)) :
    Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ) ∩ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)) =
      Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) := by
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_specMapToModel_inter_basicOpen_subset φ e he S).antisymm ?_
  intro x hx
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_subset φ S hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_subset_basicOpen φ e he (le_refl S) hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_closed_embedding_product_in_semistable_model {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra.FiniteType ℤ (A i)]
    (t s : ∀ i, A i) (hts : ∀ i, t i * s i = (p : A i)) :
    ∃ (R : ℕ) (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i))) (d : Fin R) (e : Fin n → Fin R),
      Function.Surjective φ ∧
      φ (Ideal.Quotient.mk _ (X (Sum.inr 0))) = (fun i => algebraMap (A i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i)) (t i)) ∧
      φ (Ideal.Quotient.mk _ (X (Sum.inr 1))) = (fun i => algebraMap (A i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i)) (s i)) ∧
      φ (Ideal.Quotient.mk _ (X (Sum.inl d))) = 0 ∧
      (∀ i, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1) ∧
      IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ.toRingHom) ∧
      (∀ S, IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ.toRingHom S)) ∧
      (∀ i, IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap φ.toRingHom i)) ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ.toRingHom).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) =
        (Scheme.ΓSpecIso _).inv (fun i => algebraMap (A i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i)) (t i)) ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ.toRingHom).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) =
        (Scheme.ΓSpecIso _).inv (fun i => algebraMap (A i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i)) (s i)) ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ.toRingHom).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate p R d) = 0 ∧
      (∀ S, Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ.toRingHom) ∩ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)) =
        Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ.toRingHom S)) ∧
      (∀ S S', Disjoint S S' →
        Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ.toRingHom S) ∩ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ.toRingHom S') = ∅) := by
  have : ∀ i, Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i)) := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.intPrimeLocalization_finiteType p (A i)
  obtain ⟨R, φ, hs, h0, h1, ⟨d, hd⟩, ⟨e, he⟩⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_surjection_from_semistable_algebra (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i))
    (fun i => algebraMap (A i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i)) (t i)) (fun i => algebraMap (A i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p (A i)) (s i))
    (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.intPrimeLocalization_mul_eq_prime p (A i) (hts i))
  have he' : ∀ i, φ.toRingHom (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1 := he
  refine ⟨R, φ, d, e, hs, h0, h1, hd, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_isClosedImmersion _ hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_isClosedImmersion _ hs,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap_isClosedImmersion _ hs, ?_, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_specMapToModel_inter_basicOpen _ e he',
    fun S S' h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_disjoint _ e he' h⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_modelCoordinate]; exact congrArg _ h0
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_modelCoordinate]; exact congrArg _ h1
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_coordinate]; simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hd, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.ClosedEmbedding
