import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
universe u

section

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map (b : A →+* B) (φ : FractionRing A →+* FractionRing B)
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap B _ (b x)) : Function.Injective b := by
  intro x y hxy
  apply IsFractionRing.injective A (FractionRing A)
  apply φ.injective
  rw [hφ, hφ, hxy]

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (b : A →+* B) (hb : Function.Injective b) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r :=
  IsFractionRing.map (A := MvPolynomial (Fin r) A) (B := MvPolynomial (Fin r) B)
    (j := MvPolynomial.map b) (MvPolynomial.map_injective b hb)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap_mvPolynomial (b : A →+* B) (hb : Function.Injective b) (x : MvPolynomial (Fin r) A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb (algebraMap _ _ x) = algebraMap _ _ (MvPolynomial.map b x) :=
  IsLocalization.map_eq (M := nonZeroDivisors (MvPolynomial (Fin r) A)) (S := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (T := nonZeroDivisors (MvPolynomial (Fin r) B)) (Q := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (MvPolynomial.map_injective b hb)) x

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp (b : A →+* B) (hb : Function.Injective b) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb).comp (algebraMap (MvPolynomial (Fin r) A) _) =
      (algebraMap (MvPolynomial (Fin r) B) _).comp (MvPolynomial.map b) :=
  RingHom.ext fun x => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap_mvPolynomial b hb x

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap (φ : FractionRing A →+* FractionRing B) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r :=
  AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_fieldAlgebraMap (b : A →+* B) (hb : Function.Injective b) (φ : FractionRing A →+* FractionRing B)
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap B _ (b x)) (c : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r c) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField B r (φ c) := by
  have key := IsLocalization.ringHom_ext (nonZeroDivisors A)
    (j := (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r)) (k := (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField B r).comp φ) (RingHom.ext fun a => by
      simp only [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField, IsFractionRing.lift_algebraMap, hφ]
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap_mvPolynomial]; simp)
  exact congrArg (fun f => f c) key

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_monomialVariable (b : A →+* B) (hb : Function.Injective b) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_algebraMap_mvPolynomial, MvPolynomial.map_X]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_inverseMonomialHom (b : A →+* B) (hb : Function.Injective b) (n : Multiplicative (Fin r → ℤ)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r n) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom B r n := by
  show _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b hb (∏ D, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ^ (Multiplicative.toAdd n D)) = ∏ D, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ^ (Multiplicative.toAdd n D)
  rw [map_prod]
  exact Finset.prod_congr rfl fun D _ => by rw [map_zpow₀, map_inv₀, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_monomialVariable]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_laurentToMonomialFractionField (b : A →+* B) (hb : Function.Injective b) (φ : FractionRing A →+* FractionRing B)
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap B _ (b x)) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap b hb (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ x) := by
  have key : (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := r) b hb).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ) := by
    refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun n => ?_)
    · simp only [RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single]
      rw [map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_fieldAlgebraMap b hb φ hφ, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_inverseMonomialHom]
    · simp only [RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, map_one]
      rw [map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_inverseMonomialHom]
      simp
  exact congrArg (fun f => f x) key

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
