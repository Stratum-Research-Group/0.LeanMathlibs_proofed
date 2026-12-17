import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.DivisorReesCoaction
universe u

section

open AddMonoidAlgebra

noncomputable section

section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_comp_mapRingHom (φ : R →+* S) (ψ : S →+* T) {G : Type*} [AddMonoid G] (F : AddMonoidAlgebra R G) :
    mapRingHom G ψ (mapRingHom G φ F) = mapRingHom G (ψ.comp φ) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c => simp only [mapRingHom_single, RingHom.comp_apply]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.single_finset_sum {G : Type*} [AddMonoid G] {ι : Type*} (ν : G) (s : Finset ι) (f : ι → R) :
    (single ν (∑ i ∈ s, f i) : AddMonoidAlgebra R G) = ∑ i ∈ s, single ν (f i) :=
  map_sum (singleAddHom ν) f s

end

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single (ν : ℕ × ℕ) (p : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.FractionLaurent A r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r (single ν p) = single ν (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r p) :=
  mapRingHom_single _ _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mem_range_bigradedEmbedding (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) {f : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedMonomialFractionField A r} (hf : f ∈ Q.bigradedAlgebra) : f ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r).range := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨ν, y, hy, rfl⟩ := hx
    obtain ⟨p, hp⟩ := (hQ ν y hy).1
    exact ⟨single ν p, by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, hp]; rfl⟩
  | algebraMap a =>
    refine ⟨single 0 (single 0 (algebraMap A (FractionRing A) a)), ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant]; rfl
  | add x y _ _ hx hy => exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r).range.add_mem hx hy
  | mul x y _ _ hx hy => exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r).range.mul_mem hx hy

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbeddingEquivRange (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r ≃+* (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r).range :=
  RingEquiv.ofBijective (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r).rangeRestrict
    ⟨fun x y h => _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_equivRange_symm (y : (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r).range) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbeddingEquivRange A r).symm y) = y := by
  have := congrArg Subtype.val ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbeddingEquivRange A r).apply_symm_apply y)
  exact this

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) : Q.bigradedAlgebra →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r :=
  (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbeddingEquivRange A r).symm.toRingHom.comp ((Q.bigradedAlgebra.val.toRingHom).codRestrict (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r).range fun f => _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mem_range_bigradedEmbedding Q hQ f.2)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_reesToBigradedLaurent (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (f : Q.bigradedAlgebra) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f) = f := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_equivRange_symm _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent_eq (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) {f : Q.bigradedAlgebra} {y : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r y = f) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f = y :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_injective ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_reesToBigradedLaurent Q hQ f).trans h.symm)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorLaurentCoaction (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r) : Q.bigradedAlgebra →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedMonomialFractionField A r) (ℤ × ℤ) :=
  (mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r)).comp ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra (F : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ)) : Prop := ∀ g, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r (F.coeff g) ∈ Q.bigradedAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_add {F G : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ)} (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q F) (hG : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q G) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q (F + G) := fun g => by
  rw [coeff_add, Finsupp.add_apply, map_add]; exact Q.bigradedAlgebra.add_mem (hF g) (hG g)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_mul {F G : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ)} (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q F) (hG : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q G) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q (F * G) := fun g => by
  classical
  rw [coeff_mul]
  simp only [Finsupp.sum, map_sum]
  refine Q.bigradedAlgebra.sum_mem fun a _ => Q.bigradedAlgebra.sum_mem fun b _ => ?_
  split_ifs
  · rw [map_mul]; exact Q.bigradedAlgebra.mul_mem (hF a) (hG b)
  · rw [map_zero]; exact Q.bigradedAlgebra.zero_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_single {g : ℤ × ℤ} {y : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r} (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r y ∈ Q.bigradedAlgebra) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q (single g y) := fun g' => by
  classical
  rw [coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hy
  · rw [map_zero]; exact Q.bigradedAlgebra.zero_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_sum {ι : Type*} (s : Finset ι) (F : ι → AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ)) (h : ∀ i ∈ s, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q (F i)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]; intro g
    rw [coeff_zero, Finsupp.zero_apply, map_zero]; exact Q.bigradedAlgebra.zero_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_add Q (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_divisorCoaction (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r) (f : Q.bigradedAlgebra) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.CoeffsInReesAlgebra Q (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f)) := by
  obtain ⟨z, hz⟩ := f
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨ν, y, hy, rfl⟩ := hx
    have hℓ : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ ⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y, Q.bigradedMonomial_mem hy⟩ = single ν (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent y) :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent_eq Q hQ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_toLaurent (hQ ν y hy).1]; rfl)
    rw [hℓ, ← sum_coeff_single (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent y), Finsupp.sum, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.single_finset_sum, map_sum]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_sum Q _ _ fun n _ => ?_
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_single]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_single Q ?_
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single]
    exact Q.bigradedMonomial_mem ((hQ ν y hy).2 n)
  | algebraMap a =>
    have hℓ : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ ⟨algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedMonomialFractionField A r) a, Q.bigradedAlgebra.algebraMap_mem a⟩ =
        single 0 (single 0 (algebraMap A (FractionRing A) a)) :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent_eq Q hQ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant]; rfl)
    rw [hℓ, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_single]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_single Q ?_
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant]
    exact Q.bigradedAlgebra.algebraMap_mem a
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, RingHom.map_add, RingHom.map_add]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_add Q ihx ihy
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_mul Q ihx ihy

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap : AddMonoidAlgebra Q.bigradedAlgebra (ℤ × ℤ) →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedMonomialFractionField A r) (ℤ × ℤ) :=
  mapRingHom (ℤ × ℤ) Q.bigradedAlgebra.val.toRingHom

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q) := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_injective Subtype.val_injective

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorLaurentCoaction_mem_range (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r) (f : Q.bigradedAlgebra) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorLaurentCoaction Q hQ D f ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q).range := by
  refine ⟨∑ g ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f)).coeff.support,
    single g ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f)).coeff g), _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeffsInReesAlgebra_divisorCoaction Q hQ D f g⟩, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorLaurentCoaction, RingHom.comp_apply, RingHom.comp_apply]
  conv_rhs => rw [← sum_coeff_single (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f)), Finsupp.sum, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap, mapRingHom_single, mapRingHom_single]
  rfl

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMapEquivRange : AddMonoidAlgebra Q.bigradedAlgebra (ℤ × ℤ) ≃+* (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q).range :=
  RingEquiv.ofBijective (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q).rangeRestrict
    ⟨fun x y h => _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_injective Q (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r) : Q.bigradedAlgebra →+* AddMonoidAlgebra Q.bigradedAlgebra (ℤ × ℤ) :=
  (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMapEquivRange Q).symm.toRingHom.comp ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorLaurentCoaction Q hQ D).codRestrict (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q).range (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorLaurentCoaction_mem_range Q hQ D))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_divisorReesCoaction (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r) (f : Q.bigradedAlgebra) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D f) = _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorLaurentCoaction Q hQ D f :=
  congrArg Subtype.val ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMapEquivRange Q).apply_symm_apply _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_isTorusCoaction (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.IsTorusCoaction (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D) := by
  constructor
  · intro f
    apply Subtype.ext
    have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.counit_mapRingHom Q.bigradedAlgebra.val.toRingHom (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D f)
    have h2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.counit_mapRingHom (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f))
    have h3 : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D f) = mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f)) := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_divisorReesCoaction Q hQ D f
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap] at h3
    rw [h3, h2, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.counit_divisorCoaction, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_reesToBigradedLaurent] at h1
    exact h1.symm
  · intro f
    apply _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_injective Q)
    have hc : (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ) = Q.bigradedAlgebra.val.toRingHom := RingHom.ext (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_reesToBigradedLaurent Q hQ)
    have h1 : mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D f) = _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f) := by
      apply _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_injective _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_injective
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_comp_mapRingHom, hc]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_divisorReesCoaction Q hQ D f
    have hV : (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D) = _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorLaurentCoaction Q hQ D := RingHom.ext (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_divisorReesCoaction Q hQ D)
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_comp_mapRingHom, hV]
    change _ = mapRingHom (ℤ × ℤ) (mapRingHom (ℤ × ℤ) Q.bigradedAlgebra.val.toRingHom) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction _)
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.comultiplication_mapRingHom]
    change _ = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap Q _)
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_divisorReesCoaction]
    show mapRingHom (ℤ × ℤ) ((mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r)).comp ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D f) =
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction (mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ f)))
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_comp_mapRingHom, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_comp_mapRingHom, h1, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_coassoc, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.comultiplication_mapRingHom]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_el (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r) {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) {n : Fin r → ℤ} (hn : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D (Q.generator hx) = single (n D, 0) (Q.generator hx) := by
  apply _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_injective Q
  obtain ⟨c, hc⟩ := hn
  have hℓ : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ (Q.generator hx) = single ν (single n c) := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent_eq Q hQ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, ← hc]; rfl)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_divisorReesCoaction, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap, mapRingHom_single]
  show mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ (Q.generator hx))) = _
  rw [hℓ, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_single, mapRingHom_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, ← hc]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_algebraMap (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r) (a : A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D (algebraMap A Q.bigradedAlgebra a) = single 0 (algebraMap A Q.bigradedAlgebra a) := by
  apply _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_injective Q
  have hℓ : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ (algebraMap A Q.bigradedAlgebra a) = single 0 (single 0 (algebraMap A (FractionRing A) a)) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent_eq Q hQ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant]; rfl)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap_divisorReesCoaction, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesCoeffMap, mapRingHom_single]
  show mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesToBigradedLaurent Q hQ (algebraMap A Q.bigradedAlgebra a))) = _
  rw [hℓ, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_single, mapRingHom_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant]
  rfl

end

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.DivisorReesCoaction
