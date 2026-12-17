import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonicRoots
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
universe u

section

open Polynomial

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ≠ 0 := fun h =>
  MvPolynomial.X_ne_zero D (IsFractionRing.injective (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h.trans (map_zero _).symm))

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) : Multiplicative (Fin r → ℤ) →* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r where
  toFun n := ∏ D, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ^ (Multiplicative.toAdd n D)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun D _ => zpow_add₀ (inv_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero D)) _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.injective_constantsToMonomialFractionField : Function.Injective
    ((algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).comp (MvPolynomial.C (σ := Fin r))) :=
  (IsFractionRing.injective (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).comp (MvPolynomial.C_injective (Fin r) A)

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) : FractionRing A →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  IsFractionRing.lift (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.injective_constantsToMonomialFractionField (A := A) (r := r))

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  AddMonoidAlgebra.liftNCRingHom (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r) fun _ _ => Commute.all _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single (n : Fin r → ℤ) (c : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single n c) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r c * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r (Multiplicative.ofAdd n) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant (a : A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single 0 (algebraMap A _ a)) =
    algebraMap (MvPolynomial (Fin r) A) _ (MvPolynomial.C a) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, ofAdd_zero, map_one, mul_one, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField, IsFractionRing.lift_algebraMap]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := FractionRing A) D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, map_one, one_mul]
  have h : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r (Multiplicative.ofAdd (Pi.single D 1)) = (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ := by
    show ∏ D', (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D')⁻¹ ^ ((Pi.single D 1 : Fin r → ℤ) D') = (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹
    rw [Finset.prod_eq_single D (fun D' _ h => by rw [Pi.single_eq_of_ne h, zpow_zero])
      (fun h => absurd (Finset.mem_univ D) h), Pi.single_eq_same, zpow_one]
  rw [h, inv_mul_cancel₀ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero D)]

end

section

open Polynomial

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_adjoin_int_image_iff {k A : Type u} [Field k] [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
    (ι : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hR : (R : Set _) ⊆ S) (y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :
    y ∈ Algebra.adjoin ℤ (ι '' S) ↔ ∃ x ∈ Algebra.adjoin k S, ι x = y := by
  have hS : Set.range (algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ S = S :=
    Set.union_eq_right.2 fun x hx => hx.elim fun a ha => hR (ha ▸ R.algebraMap_mem a)
  have hZ : Subring.closure (Set.range (algebraMap ℤ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ ι '' S) = Subring.closure (ι '' S) := by
    refine le_antisymm (Subring.closure_le.2 (Set.union_subset (fun z hz => hz.elim fun m hm => ?_)
      Subring.subset_closure)) (Subring.closure_mono Set.subset_union_right)
    rw [← hm, eq_intCast]
    exact intCast_mem _ m
  rw [Algebra.mem_adjoin_iff, hZ, ← RingHom.map_closure, Subring.mem_map]
  refine exists_congr fun x => and_congr_left fun _ => ?_
  rw [Algebra.mem_adjoin_iff, hS]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedGradedBlowup_eq : _root_.Desingularization.FunctorialResolution.LaurentCharts.NormalizedBlowupTransport.{u} := by
  intro k A _ _ _ _ r ι hinj hC hU R G c n _
  let S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := (R : Set _) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G
  let R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := Algebra.adjoin k S
  let B : Subalgebra ℤ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := Algebra.adjoin ℤ (ι '' S)
  have hRS : (R : Set _) ⊆ S := Set.subset_union_left
  have hB : ∀ z : R', ι z ∈ B := fun z => (_root_.Desingularization.FunctorialResolution.LaurentCharts.mem_adjoin_int_image_iff ι R S hRS _).2 ⟨z, z.2, rfl⟩
  let φ : R' →+* B := (ι.comp (algebraMap R' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))).codRestrict B hB
  have hφ : (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).comp φ = ι.comp (algebraMap R' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := RingHom.ext fun _ => rfl
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact IsIntegral.map_of_comp_eq φ ι hφ (R := R') hx
  · intro hy
    obtain ⟨p, hpm, hpe⟩ := hy
    have hyr : y ∈ Set.range ι := by
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.mem_range_of_monic_eval_eq_zero ι hC hU (p.map (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) (hpm.map _) (fun i => ?_) y ?_
      · rw [coeff_map]
        refine ((_root_.Desingularization.FunctorialResolution.LaurentCharts.mem_adjoin_int_image_iff ι R S hRS _).1 (p.coeff i).2).elim fun x hx => ⟨x, hx.2⟩
      · rw [eval_map]; exact hpe
    refine hyr.elim fun x hx => ⟨x, ?_, hx⟩
    have hl : p ∈ lifts φ := (lifts_iff_coeff_lifts _).2 fun i =>
      ((_root_.Desingularization.FunctorialResolution.LaurentCharts.mem_adjoin_int_image_iff ι R S hRS _).1 (p.coeff i).2).elim fun z hz => ⟨⟨z, hz.1⟩, Subtype.ext hz.2⟩
    refine (lifts_and_natDegree_eq_and_monic hl hpm).elim fun q hq => ?_
    refine ⟨q, hq.2.2, hinj ?_⟩
    rw [hom_eval₂, hx, map_zero, ← hφ, ← eval₂_map, hq.1]
    exact hpe

end

end Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
