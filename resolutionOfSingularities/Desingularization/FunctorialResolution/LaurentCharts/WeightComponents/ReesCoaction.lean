import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.TorusCoaction
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.SubalgebraCoaction
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.ReesCoaction
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

section

variable {K : Type u} [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coeff_mem_piece (s : Q.bigradedAlgebra) (ν : ℕ × ℕ) : (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν ∈ Q.piece ν := by
  classical
  refine (show ∀ s' ∈ Q.bigradedAlgebra, ∀ ν, s'.coeff ν ∈ Q.piece ν from fun s' hs => ?_) s s.2 ν
  induction hs using Algebra.adjoin_induction with
  | mem f hf =>
    intro ν
    refine hf.elim fun μ h => h.elim fun x hx => ?_
    rw [hx.2, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hx.1
    · exact zero_mem _
  | algebraMap a =>
    intro ν
    show (single (0 : ℕ × ℕ) (algebraMap A K a)).coeff ν ∈ Q.piece ν
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ a Q.one_mem_piece
    · exact zero_mem _
  | add f g _ _ hf hg =>
    intro ν
    rw [coeff_add, Finsupp.add_apply]
    exact add_mem (hf ν) (hg ν)
  | mul f g _ _ hf hg =>
    intro ν
    rw [coeff_mul]
    simp only [Finsupp.sum]
    refine Submodule.sum_mem _ fun m₁ _ => Submodule.sum_mem _ fun m₂ _ => ?_
    split_ifs with h
    · exact h ▸ Q.mul_mem_piece _ _ _ _ (hf m₁) (hg m₂)
    · exact zero_mem _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coe_reesElement {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    ((Q.generator hx : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = single ν x := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.eq_sum_reesElement_coeff (f : Q.bigradedAlgebra) :
    f = ∑ ν ∈ (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support, Q.generator (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coeff_mem_piece Q f ν) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  conv_lhs => rw [← sum_coeff_single (f : AddMonoidAlgebra K (ℕ × ℕ))]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_sum {ν : ℕ × ℕ} {ι : Type*} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ Q.piece ν)
    (hs : ∑ i ∈ s, g i ∈ Q.piece ν) : Q.generator hs = ∑ i ∈ s, Q.generator (h i) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact map_sum (singleAddHom ν) g s

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_congr {ν : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν) (h : x = y) : Q.generator hx = Q.generator hy := by
  subst h; rfl

end

variable (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (ℕ × ℕ) →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ) :=
  AddMonoidAlgebra.mapRingHom (ℕ × ℕ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField (A := A) (r := r)) := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mapRingHom_injective _ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_injective

include hQ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_laurentToFractionField (f : Q.bigradedAlgebra) :
    (f : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField (A := A) (r := r)) := by
  refine ⟨ofCoeff (Finsupp.mapRange _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent_embedding (A := A) (r := r) 0 ▸ by rw [map_zero])
    (f : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)).coeff), ?_⟩
  refine coeff_injective (Finsupp.ext fun ν => ?_)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField, coeff_mapRingHom, coeff_ofCoeff, Finsupp.mapRange_apply]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_toLaurent (hQ ν _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coeff_mem_piece Q f ν)).1

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesToLaurent : Q.bigradedAlgebra →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (ℕ × ℕ) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.liftOfRange _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField_injective Q.bigradedAlgebra.val.toRingHom (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_laurentToFractionField Q hQ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField_reesToLaurent (f : Q.bigradedAlgebra) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesToLaurent Q hQ f) = (f : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.liftOfRange_spec _ _ _ _ f

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.bigradingCharacter : Multiplicative (ℕ × ℕ) →*
    AddMonoidAlgebra (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (ℕ × ℕ)) (Fin r → ℤ) where
  toFun ν := single 0 (single (Multiplicative.toAdd ν) 1)
  map_one' := rfl
  map_mul' a b := by rw [single_mul_single, single_mul_single, add_zero, mul_one, toAdd_mul]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentWeightCoaction : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (ℕ × ℕ) →+*
    AddMonoidAlgebra (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (ℕ × ℕ)) (Fin r → ℤ) :=
  liftNCRingHom ((AddMonoidAlgebra.mapRingHom (Fin r → ℤ) AddMonoidAlgebra.singleZeroRingHom).comp
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction (FractionRing A) r)) _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.bigradingCharacter fun _ _ => Commute.all _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentWeightCoaction_single (ν : ℕ × ℕ) (n : Fin r → ℤ) (c : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentWeightCoaction (single ν (single n c) : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (ℕ × ℕ)) =
      single n (single ν (single n c)) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentWeightCoaction, liftNCRingHom_single, RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.torusCoaction_single, mapRingHom_single]
  show single n (single 0 (single n c)) * single 0 (single ν 1) = _
  rw [single_mul_single, single_mul_single, add_zero, zero_add, mul_one]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition : Q.bigradedAlgebra →+* AddMonoidAlgebra (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) (Fin r → ℤ) :=
  (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentWeightCoaction.comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesToLaurent Q hQ))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition_el_of_homogeneous {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition Q hQ (Q.generator hx) = single n (single ν x) := by
  refine h.elim fun c hc => ?_
  have hl : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesToLaurent Q hQ (Q.generator hx) = single ν (single n c) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField_injective (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField_reesToLaurent, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coe_reesElement, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField, mapRingHom_single, hc])
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition, RingHom.comp_apply, RingHom.comp_apply, hl, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentWeightCoaction_single, mapRingHom_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.laurentToFractionField,
    mapRingHom_single, ← hc]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition_el {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition Q hQ (Q.generator hx) = ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x, single n (single ν (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x)) := by
  have h1 : Q.generator hx = ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x, Q.generator ((hQ ν x hx).2 n) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_sum Q (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x) (fun n => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x) (fun n => (hQ ν x hx).2 n) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component (hQ ν x hx).1).symm ▸ hx) ▸
      _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_congr Q _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component (hQ ν x hx).1).symm
  rw [h1, RingHom.map_finsetSum]
  exact Finset.sum_congr rfl fun n _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition_el_of_homogeneous Q hQ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component n x)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoactionFun (f : Q.bigradedAlgebra) : AddMonoidAlgebra Q.bigradedAlgebra (Fin r → ℤ) :=
  ∑ ν ∈ (f : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)).coeff.support,
    ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights ((f : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)).coeff ν),
      single n (Q.generator ((hQ ν _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coeff_mem_piece Q f ν)).2 n))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoactionFun_spec (f : Q.bigradedAlgebra) :
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) Q.bigradedAlgebra.val.toRingHom (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoactionFun Q hQ f) = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition Q hQ f := by
  conv_rhs => rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.eq_sum_reesElement_coeff Q f]
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoactionFun, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_sum, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition_el]
  exact Finset.sum_congr rfl fun n _ => by rw [mapRingHom_single]; rfl

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoaction : Q.bigradedAlgebra →+* AddMonoidAlgebra Q.bigradedAlgebra (Fin r → ℤ) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.coactionOfInjective Q.bigradedAlgebra.val.toRingHom Subtype.val_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoactionFun Q hQ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition Q hQ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoactionFun_spec Q hQ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoaction_el_of_homogeneous {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoaction Q hQ (Q.generator hx) = single n (Q.generator hx) := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mapRingHom_injective Q.bigradedAlgebra.val.toRingHom Subtype.val_injective ?_
  refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoactionFun_spec Q hQ (Q.generator hx)).trans ?_
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesWeightDecomposition_el_of_homogeneous Q hQ hx h, mapRingHom_single]
  rfl

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom {R : Type*} [CommRing R] (φ : Q.bigradedAlgebra →+* R) (χ : Multiplicative (Fin r → ℤ) →* R) : Q.bigradedAlgebra →+* R :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistByCoaction (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoaction Q hQ) φ χ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom_el_of_homogeneous {R : Type*} [CommRing R] (φ : Q.bigradedAlgebra →+* R) (χ : Multiplicative (Fin r → ℤ) →* R)
    {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom Q hQ φ χ (Q.generator hx) = φ (Q.generator hx) * χ (Multiplicative.ofAdd n) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistByCoaction_of_eq_single _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesCoaction_el_of_homogeneous Q hQ hx h)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_eq_sum_components {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) :
    Q.generator hx = ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x, Q.generator ((hQ ν x hx).2 n) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_sum Q (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x) (fun n => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x) (fun n => (hQ ν x hx).2 n) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component (hQ ν x hx).1).symm ▸ hx) ▸
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_congr Q _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component (hQ ν x hx).1).symm

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom_el {R : Type*} [CommRing R] (φ : Q.bigradedAlgebra →+* R) (χ : Multiplicative (Fin r → ℤ) →* R)
    {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom Q hQ φ χ (Q.generator hx) = ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x, φ (Q.generator ((hQ ν x hx).2 n)) * χ (Multiplicative.ofAdd n) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_eq_sum_components Q hQ hx, map_sum]
  exact Finset.sum_congr rfl fun n _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom_el_of_homogeneous Q hQ φ χ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component n x)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.ReesCoaction
