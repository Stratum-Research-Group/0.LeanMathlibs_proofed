import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.PieceMaps
open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {n : ℕ} {A : Fin n → Type u} [∀ i, CommRing (A i)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (S : Finset (Fin n)) :
    Spec (CommRingCat.of (∀ i : S, A i)) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S).comp φ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (i : Fin n) :
    Spec (CommRingCat.of (A i)) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel ((Pi.evalRingHom A i).comp φ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_eq (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (S : Finset (Fin n)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S)) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel, ← Spec.map_comp]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_isClosedImmersion (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (hφ : Function.Surjective φ) (S : Finset (Fin n)) :
    IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_isClosedImmersion _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_surjective A S).comp hφ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap_isClosedImmersion (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (hφ : Function.Surjective φ) (i : Fin n) :
    IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap φ i) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_isClosedImmersion _ ((Function.surjective_eval i).comp hφ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_subset (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (S : Finset (Fin n)) :
    Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) ⊆ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨_, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_eq]; rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_sumOfCoordinates (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (e : Fin n → Fin R)
    (he : ∀ i, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1) (S S' : Finset (Fin n)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S') =
      (Scheme.ΓSpecIso (CommRingCat.of (∀ i : S, A i))).inv (fun i => if i.1 ∈ S' then 1 else 0) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_sumOfCoordinates, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_sum_single_one A S S']
  congr 1
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_subset_basicOpen (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (e : Fin n → Fin R)
    (he : ∀ i, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1) {S S' : Finset (Fin n)} (h : S ⊆ S') :
    Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S') : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)) := by
  rintro _ ⟨y, rfl⟩
  have h1 : (fun i : S => if i.1 ∈ S' then (1 : A i.1) else 0) = 1 := by
    funext i; simp [h i.2]
  have : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S ⁻¹ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S') := by
    rw [Scheme.preimage_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_sumOfCoordinates φ e he, h1, map_one,
      Scheme.basicOpen_of_isUnit _ isUnit_one]
    trivial
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_inter_basicOpen_eq_empty (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (e : Fin n → Fin R)
    (he : ∀ i, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1) {S S' : Finset (Fin n)}
    (h : Disjoint S S') :
    Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) ∩ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S') : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  have h0 : (fun i : S => if i.1 ∈ S' then (1 : A i.1) else 0) = 0 := by
    funext i; simp [Finset.disjoint_left.mp h i.2]
  have : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S ⁻¹ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S') := hy
  rw [Scheme.preimage_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_sumOfCoordinates φ e he, h0, map_zero, Scheme.basicOpen_zero] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_specMapToModel_inter_basicOpen_subset (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, A i)) (e : Fin n → Fin R)
    (he : ∀ i, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1) (S : Finset (Fin n)) :
    Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ) ∩ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)) ⊆
      Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) := by
  classical
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  set eS : ∀ i, A i := ∑ i ∈ S, Pi.single i 1 with heS
  have hy' : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel φ ⁻¹ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S) := hy
  rw [Scheme.preimage_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_sumOfCoordinates] at hy'
  simp only [he] at hy'
  rw [basicOpen_eq_of_affine] at hy'
  have hne : eS ∉ y.asIdeal := (PrimeSpectrum.mem_basicOpen _ _).mp hy'
  have hker : (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S) : Set (∀ i, A i)) ⊆ y.asIdeal := by
    intro a ha
    have ha' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S a = 0 := ha
    have hmul : a * eS = 0 := by
      funext i
      simp only [Pi.mul_apply, heS, Finset.sum_apply, Pi.zero_apply]
      by_cases hi : i ∈ S
      · have := congrFun ha' ⟨i, hi⟩
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_apply] at this
        simp [this]
      · simp [hi]
    have h0 : a * eS ∈ y.asIdeal := hmul ▸ y.asIdeal.zero_mem
    exact (y.isPrime.mem_or_mem h0).resolve_right hne
  have hz : y ∈ Set.range (PrimeSpectrum.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S)) := by
    rw [range_comap_of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict A S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict_surjective A S)]
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr hker
  obtain ⟨z, hz⟩ := hz
  exact ⟨z, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_eq, ← hz]; rfl⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.PieceMaps
