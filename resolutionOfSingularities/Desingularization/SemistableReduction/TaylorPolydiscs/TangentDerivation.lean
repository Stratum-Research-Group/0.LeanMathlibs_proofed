import Desingularization.SemistableReduction.TaylorPolydiscs.TangentFiberInverseSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

lemma isSeparable_adjoin_union_of_isSeparable_adjoin (B : IntermediateField k L) (S : Set L) (g : L)
    (h : IsSeparable (IntermediateField.adjoin B S) g) :
    IsSeparable (IntermediateField.adjoin k ((B : Set L) ∪ S)) g := by
  rw [← IntermediateField.restrictScalars_adjoin]
  exact h

theorem algHom_eq_of_isSeparable {R S : Type*} [CommRing R] [Algebra k R] [Nontrivial R] [CommRing S]
    [Nontrivial S] (π : R →+* S) (hu : ∀ r, π r ≠ 0 → IsUnit r) (T : Set L)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g) (α β : L →ₐ[k] R)
    (hπ : ∀ x, π (α x) = π (β x)) (hT : ∀ x ∈ T, α x = β x) : α = β := by
  let E : L →ₗ[k] R := α.toLinearMap - β.toLinearMap
  have hEa : ∀ x, E x = α x - β x := fun x => rfl
  have hE : ∀ x y, E (x * y) = α x * E y + E x * β y := by
    intro x y
    rw [hEa, hEa, hEa, map_mul, map_mul]
    ring
  have h0 := Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps.twistedDerivation_eq_zero_of_mem_adjoin α β E hE (Subtype.val : T → L)
    (fun i => by rw [hEa, hT i.1 i.2, sub_self])
  rw [Subtype.range_coe] at h0
  ext x
  have := Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs.twistedDerivation_eq_zero_of_isSeparable _ hsep π (π.comp α.toRingHom) α β (fun _ => rfl)
    (fun x => (hπ x).symm) hu E hE h0 x
  rwa [hEa, sub_eq_zero] at this

theorem derivation_eq_zero_of_isSeparable {P : Type*} [Field P] [Algebra k P] (T : Set L)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g) (η : L →ₐ[k] P)
    (E : L →ₗ[k] P) (hE : ∀ x y, E (x * y) = η x * E y + E x * η y) (hT : ∀ x ∈ T, E x = 0)
    (x : L) : E x = 0 := by
  have h0 := Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps.twistedDerivation_eq_zero_of_mem_adjoin η η E hE (Subtype.val : T → L)
    (fun i => hT i.1 i.2)
  rw [Subtype.range_coe] at h0
  exact Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs.twistedDerivation_eq_zero_of_isSeparable _ hsep (RingHom.id P) η.toRingHom η η (fun _ => rfl)
    (fun _ => rfl) (fun r hr => IsUnit.mk0 r hr) E hE h0 x

end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {P : Type u} [NormedField P]
  [Algebra k P] {σ : Type} [Fintype σ]

noncomputable def tangentDerivation (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) : L →ₗ[k] P where
  toFun h := ∑ m, c m * coeff (Finsupp.single m 1) (Φ h)
  map_add' x y := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply, LinearMap.map_smul_of_tower, mul_smul_comm,
      Finset.smul_sum]

lemma tangentDerivation_apply (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) (h : L) :
    tangentDerivation Φ c h = ∑ m, c m * coeff (Finsupp.single m 1) (Φ h) := rfl

lemma tangentDerivation_mul (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (hc : ∀ h, constantCoeff (Φ h) = η h) (c : σ → P) (x y : L) :
    tangentDerivation Φ c (x * y) = η x * tangentDerivation Φ c y + tangentDerivation Φ c x * η y := by
  simp only [tangentDerivation_apply, map_mul, coeff_single_one_mul, hc, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring

lemma tangentDerivation_eq_zero_of_eq_C (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) {h : L} {a : P}
    (hh : Φ h = C a) : tangentDerivation Φ c h = 0 := by
  classical
  rw [tangentDerivation_apply, hh]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), mul_zero]

theorem eq_zero_of_tangentDerivation_eq_zero (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (hc : ∀ h, constantCoeff (Φ h) = η h) (T : Set L)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g) [DecidableEq σ]
    (hgen : ∀ m, ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      ∀ m', ∑ s, a s * coeff (Finsupp.single m' 1) (Φ (h s)) = if m' = m then 1 else 0)
    (c : σ → P) (hT : ∀ x ∈ T, tangentDerivation Φ c x = 0) : c = 0 := by
  funext m
  obtain ⟨r, h, a, hh⟩ := hgen m
  have hz : ∀ x, tangentDerivation Φ c x = 0 :=
    derivation_eq_zero_of_isSeparable T hsep η (tangentDerivation Φ c) (tangentDerivation_mul Φ η hc c) hT
  have e : ∑ s, a s * tangentDerivation Φ c (h s) = c m := by
    simp only [tangentDerivation_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have key : ∀ m', ∑ s, a s * (c m' * coeff (Finsupp.single m' 1) (Φ (h s))) =
        c m' * (if m' = m then 1 else 0) := fun m' => by
      rw [← hh m', Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← e]
  simp [hz]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers
