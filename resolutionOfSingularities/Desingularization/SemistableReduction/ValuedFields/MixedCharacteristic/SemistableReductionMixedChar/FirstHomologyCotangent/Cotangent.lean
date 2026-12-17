import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Extension
open Algebra Polynomial
open scoped TensorProduct
universe u w
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

variable {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
  [IsScalarTower A B B']

theorem coeff_sum_fin {R : Type*} [CommRing R] {n : ℕ} (y : Fin n → R) (j : Fin n) :
    (∑ i : Fin n, C (y i) * X ^ (i : ℕ)).coeff (j : ℕ) = y j := by
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro i _ hi
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun e => hi (Fin.ext e.symm)), mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

noncomputable def toExtension (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) : P.Ring[X] →+* (extension P h).Ring :=
  RingHom.id _

theorem image_tmul (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) (i : ℕ) (y : P.ker)
    (hk : toExtension P h (C (y : P.Ring) * X ^ i) ∈ (extension P h).ker) :
    z ^ i • Extension.Cotangent.map (extensionHom P h) (.mk y) = .mk ⟨toExtension P h (C (y : P.Ring) * X ^ i), hk⟩ := by
  have hz : z ^ i = algebraMap (extension P h).Ring B' (toExtension P h (X ^ i)) := by
    refine Eq.trans ?_ (ext_algebraMap P h (X ^ i)).symm
    rw [Polynomial.map_pow, map_X, map_pow, aeval_X]
  rw [hz, algebraMap_smul, Extension.Cotangent.map_mk, ← map_smul]
  congr 1
  apply Subtype.ext
  change toExtension P h (X ^ i) * toExtension P h (C (y : P.Ring)) = _
  rw [← map_mul, mul_comm]

set_option maxHeartbeats 1600000 in
theorem mem_ker_term (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) (i : ℕ) (y : P.ker) :
    toExtension P h (C (y : P.Ring) * X ^ i) ∈ (extension P h).ker := by
  have hF : evalHom P z (C (y : P.Ring) * X ^ i) = 0 := by
    rw [evalHom_apply]
    have hy0 : algebraMap P.Ring B (y : P.Ring) = 0 := y.2
    rw [Polynomial.map_mul, Polynomial.map_C, hy0, C_0, zero_mul, map_zero]
  exact hF

theorem cotangent_injective (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) :
    Function.Injective ((Extension.Cotangent.map (extensionHom P h)).liftBaseChange B') := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨b, rfl⟩ := TensorProduct.eq_repr_basis_left h.adjunction.basis x
  rw [Finsupp.sum_fintype _ _ (fun i => TensorProduct.tmul_zero _ _)] at hx ⊢
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton P.Cotangent := Module.subsingleton B _
    exact Finset.sum_eq_zero fun i _ => by rw [Subsingleton.elim (b i) 0, TensorProduct.tmul_zero]
  choose y hy using fun i => Extension.Cotangent.mk_surjective (b i)
  obtain ⟨G, hG, hdeg, hGm⟩ := lifts_and_degree_eq_and_monic (f := algebraMap P.Ring B) (p := g)
    ((mem_lifts _).2 (Polynomial.map_surjective _ P.algebraMap_surjective g)) h.1
  have h1 : (Extension.Cotangent.mk (P := extension P h)
      (∑ i : Fin g.natDegree, ⟨toExtension P h (C (y i : P.Ring) * X ^ (i : ℕ)), mem_ker_term P h i (y i)⟩)) = 0 := by
    rw [← hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.liftBaseChange_tmul, h.basis_apply, ← hy i, image_tmul P h i (y i) (mem_ker_term P h i (y i))]
  rw [Extension.Cotangent.mk_eq_zero_iff] at h1
  have h2 : (∑ i : Fin g.natDegree, C (y i : P.Ring) * X ^ (i : ℕ) : P.Ring[X]) ∈ (RingHom.ker (evalHom P z)) ^ 2 := by
    rw [AddSubmonoidClass.coe_finsetSum, ← map_sum] at h1
    exact h1
  refine Finset.sum_eq_zero fun j _ => ?_
  have h3 := good_of_firstHomologyCotangent P.ker G hGm _ (ext_ker_le P h G hG) _ (by
    rw [hdeg, degree_eq_natDegree h.1.ne_zero]; exact degree_sum_fin_lt _) h2 (j : ℕ)
  rw [coeff_sum_fin] at h3
  rw [← hy j, (Extension.Cotangent.mk_eq_zero_iff _).2 h3, TensorProduct.tmul_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
