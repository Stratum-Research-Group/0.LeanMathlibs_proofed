import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ChartCoaction
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.DivisorReesCoaction
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.WeightProjections
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

section

open Classical in
def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection (P : (Fin r → ℤ) → Prop) (y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := ∑ m ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights y).filter P, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m y

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.sum_mem_range_laurentEmbedding {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : ∀ i ∈ s, f i ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) :
    ∑ i ∈ s, f i ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by rw [map_zero, Finset.sum_empty]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨a, ha⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨a + b, by rw [map_add, ha, hb]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_sum {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : ∀ i ∈ s, f i ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (∑ i ∈ s, f i) = ∑ i ∈ s, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ← map_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, coeff_zero, Finsupp.zero_apply,
      single_zero, map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_add (h i (Finset.mem_insert_self i s))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.sum_mem_range_laurentEmbedding s f fun j hj => h j (Finset.mem_insert_of_mem hj)), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem_range (P : (Fin r → ℤ) → Prop) (y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection P y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.sum_mem_range_laurentEmbedding _ _ fun m _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component m y)

open Classical in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_weightProjection (P : (Fin r → ℤ) → Prop) {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (m : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection P y) = if P m then _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m y else 0 := by
  classical
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_sum _ _ (fun m _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component m y))]
  simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component _ y) m]
  rw [Finset.sum_ite_eq]
  by_cases hm : m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights y
  · by_cases hP : P m
    · rw [if_pos (Finset.mem_filter.2 ⟨hm, hP⟩), if_pos hP]
    · rw [if_neg (fun h => hP (Finset.mem_filter.1 h).2), if_neg hP]
  · rw [if_neg (fun h => hm (Finset.mem_filter.1 h).1), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_eq_zero_of_not_mem hm]
    split_ifs <;> rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ext_weightComponent {y y' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (hy' : y' ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r))
    (h : ∀ m, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m y = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m y') : y = y' := by
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_toLaurent hy, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_toLaurent hy']
  congr 1
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  have e := h m
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component at e
  have e2 := congrArg (fun q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => q.coeff m) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.laurentToMonomialFractionField_injective e)
  simpa using e2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_weightProjection (P₁ P₂ : (Fin r → ℤ) → Prop) {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection P₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection P₁ y) = _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection (fun m => P₁ m ∧ P₂ m) y := by
  classical
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ext_weightComponent (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem_range _ _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem_range _ _) fun m => ?_
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_weightProjection _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem_range _ _), _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_weightProjection _ hy, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_weightProjection _ hy]
  by_cases h₁ : P₁ m <;> by_cases h₂ : P₂ m <;> simp [h₁, h₂]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_eq_weightComponent {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (p : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection (fun m => ∀ D ∈ (Finset.univ : Finset (Fin r)), m D = p D) y = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component p y := by
  classical
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ext_weightComponent (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem_range _ _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component p y)) fun m => ?_
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_weightProjection _ hy, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component p y)]
  by_cases hm : m = p
  · subst hm; simp
  · rw [if_neg hm, if_neg (fun h : (∀ D ∈ (Finset.univ : Finset (Fin r)), m D = p D) =>
      hm (funext fun D => h D (Finset.mem_univ D)))]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (P : (Fin r → ℤ) → Prop) {ν : ℕ × ℕ} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hy : y ∈ Q.piece ν) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection P y ∈ Q.piece ν :=
  Submodule.sum_mem _ fun m _ => (hQ ν y hy).2 m

end

variable (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesElement_congr {ν : ℕ × ℕ} {x x' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) (hx' : x' ∈ Q.piece ν) (h : x = x') :
    Q.generator hx = Q.generator hx' := by
  subst h; rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesElement_sum {ν : ℕ × ℕ} {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : ∀ i, f i ∈ Q.piece ν)
    (hs : ∑ i ∈ s, f i ∈ Q.piece ν) : Q.generator hs = ∑ i ∈ s, Q.generator (h i) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.single_finset_sum ν s f

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeff_finset_sum {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι) (F : ι → AddMonoidAlgebra R (ℤ × ℤ))
    (g : ℤ × ℤ) : (∑ i ∈ s, F i).coeff g = ∑ i ∈ s, (F i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coeff_add, Finsupp.add_apply, ih]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_el_eq_sum (D : Fin r) {ν : ℕ × ℕ} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Q.piece ν) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D (Q.generator hy) = ∑ m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights y, single (m D, 0) (Q.generator ((hQ ν y hy).2 m)) := by
  have hs : ∑ m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights y, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m y ∈ Q.piece ν := Submodule.sum_mem _ fun m _ => (hQ ν y hy).2 m
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesElement_congr Q hy hs (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component (hQ ν y hy).1).symm, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesElement_sum Q _ _ (fun m => (hQ ν y hy).2 m), RingHom.map_finsetSum]
  exact Finset.sum_congr rfl fun m _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_el Q hQ D _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component m y)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.WeightProjections
