import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.TorusCoaction
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.SubalgebraCoaction
universe u

section

open AddMonoidAlgebra

noncomputable section

section

variable {B C D : Type*} [CommRing B] [CommRing C] [CommRing D]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.liftOfRange (j : C →+* D) (hj : Function.Injective j) (v : B →+* D) (hv : ∀ b, v b ∈ Set.range j) : B →+* C where
  toFun b := (hv b).choose
  map_one' := hj (by rw [(hv 1).choose_spec, map_one, map_one])
  map_mul' a b := hj (by rw [(hv _).choose_spec, map_mul, map_mul, (hv a).choose_spec, (hv b).choose_spec])
  map_zero' := hj (by rw [(hv 0).choose_spec, map_zero, map_zero])
  map_add' a b := hj (by rw [(hv _).choose_spec, map_add, map_add, (hv a).choose_spec, (hv b).choose_spec])

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.liftOfRange_spec (j : C →+* D) (hj : Function.Injective j) (v : B →+* D) (hv : ∀ b, v b ∈ Set.range j) (b : B) :
    j (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.liftOfRange j hj v hv b) = v b := (hv b).choose_spec

variable {G : Type*} [AddCommMonoid G]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mapRingHom_injective (i : B →+* C) (hi : Function.Injective i) :
    Function.Injective (AddMonoidAlgebra.mapRingHom G i) := by
  intro x y h
  refine coeff_injective (Finsupp.ext fun m => hi ?_)
  have := congrArg (fun z => z.coeff m) h
  simpa only [coeff_mapRingHom] using this

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coactionOfInjective (i : B →+* C) (hi : Function.Injective i) (F : B → AddMonoidAlgebra B G)
    (ρ : B →+* AddMonoidAlgebra C G) (hF : ∀ b, AddMonoidAlgebra.mapRingHom G i (F b) = ρ b) :
    B →+* AddMonoidAlgebra B G where
  toFun := F
  map_one' := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mapRingHom_injective i hi (by rw [hF, map_one, map_one])
  map_mul' a b := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mapRingHom_injective i hi (by rw [hF, map_mul, map_mul, hF, hF])
  map_zero' := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mapRingHom_injective i hi (by rw [hF, map_zero, map_zero])
  map_add' a b := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mapRingHom_injective i hi (by rw [hF, map_add, map_add, hF, hF])

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coactionOfInjective_spec (i : B →+* C) (hi : Function.Injective i) (F : B → AddMonoidAlgebra B G)
    (ρ : B →+* AddMonoidAlgebra C G) (hF : ∀ b, AddMonoidAlgebra.mapRingHom G i (F b) = ρ b) (b : B) :
    AddMonoidAlgebra.mapRingHom G i (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coactionOfInjective i hi F ρ hF b) = ρ b := hF b

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistByCoaction (γ : B →+* AddMonoidAlgebra B G) (φ : B →+* D) (χ : Multiplicative G →* D) : B →+* D :=
  (AddMonoidAlgebra.liftNCRingHom φ χ fun _ _ => Commute.all _ _).comp γ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistByCoaction_of_eq_single (γ : B →+* AddMonoidAlgebra B G) (φ : B →+* D) (χ : Multiplicative G →* D) {b : B} {n : G}
    (h : γ b = single n b) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistByCoaction γ φ χ b = φ b * χ (Multiplicative.ofAdd n) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistByCoaction, RingHom.comp_apply, h, liftNCRingHom_single]

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : ∀ x ∈ X, x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) : X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.liftOfRange (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_injective X.val.toRingHom fun x => hX x x.2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToMonomialFractionField_subalgebraToLaurent (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : ∀ x ∈ X, x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (x : X) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent X hX x) = x := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.liftOfRange_spec _ _ _ _ x

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent_eq (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : ∀ x ∈ X, x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (x : X) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent X hX x = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := by
  conv_rhs => rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToMonomialFractionField_subalgebraToLaurent X hX x]
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent_embedding]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent_injective (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : ∀ x ∈ X, x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) :
    Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent X hX) := fun a b h => Subtype.ext (by rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToMonomialFractionField_subalgebraToLaurent X hX a, h, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToMonomialFractionField_subalgebraToLaurent])

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoactionFun (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) (x : X) : AddMonoidAlgebra X (Fin r → ℤ) :=
  ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), single n ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x, (hX x x.2).2 n⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoactionFun_spec (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) (x : X) :
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent X fun y hy => (hX y hy).1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoactionFun X hX x) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction (FractionRing A) r (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent X (fun y hy => (hX y hy).1) x) := by
  classical
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoactionFun, RingHom.map_finsetSum]
  refine coeff_injective (Finsupp.ext fun m => ?_)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_torusCoaction, coeff_sum, Finsupp.finsetSum_apply]
  simp only [mapRingHom_single, coeff_single]
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent_eq]
  by_cases hm : m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
  · rw [Finset.sum_eq_single m (fun b _ hb => by rw [Finsupp.single_apply, if_neg hb])
      (fun h => absurd hm h), Finsupp.single_eq_same, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent_eq]
    show _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = _
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent_embedding]
  · rw [Finset.sum_eq_zero (fun b hb => by
      rw [Finsupp.single_apply, if_neg (fun (h : b = m) => hm (h ▸ hb))])]
    rw [Finsupp.notMem_support_iff.1 hm, single_zero]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoaction (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) : X →+* AddMonoidAlgebra X (Fin r → ℤ) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coactionOfInjective (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent X fun y hy => (hX y hy).1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent_injective X _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoactionFun X hX)
    ((_root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction (FractionRing A) r).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent X fun y hy => (hX y hy).1)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoactionFun_spec X hX)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoaction_of_homogeneous (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) {x : X} {m : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) m) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoaction X hX x = single m x := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mapRingHom_injective _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent_injective X fun y hy => (hX y hy).1) ?_
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoaction, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coactionOfInjective_spec, RingHom.comp_apply, mapRingHom_single]
  refine h.elim fun c hc => ?_
  have hl : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent X (fun y hy => (hX y hy).1) x = single m c := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraToLaurent_eq, hc, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent_embedding]
  rw [hl, _root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction_single]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) {R : Type*} [CommRing R] (φ : X →+* R)
    (χ : Multiplicative (Fin r → ℤ) →* R) : X →+* R :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistByCoaction (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoaction X hX) φ χ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom_of_homogeneous (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) {R : Type*} [CommRing R] (φ : X →+* R)
    (χ : Multiplicative (Fin r → ℤ) →* R) {x : X} {m : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) m) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom X hX φ χ x = φ x * χ (Multiplicative.ofAdd m) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistByCoaction_of_eq_single _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.subalgebraCoaction_of_homogeneous X hX h)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom_apply (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) {R : Type*} [CommRing R] (φ : X →+* R)
    (χ : Multiplicative (Fin r → ℤ) →* R) (x : X) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom X hX φ χ x = ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), φ ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x, (hX x x.2).2 n⟩ * χ (Multiplicative.ofAdd n) := by
  have hx : x = ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), (⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x, (hX x x.2).2 n⟩ : X) :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component (hX x x.2).1).symm)
  conv_lhs => rw [hx]
  rw [RingHom.map_finsetSum]
  exact Finset.sum_congr rfl fun n _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom_of_homogeneous X hX φ χ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component n _)

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.SubalgebraCoaction
