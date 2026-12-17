import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

lemma isSeparable_restrict (B : IntermediateField k L) (S : Set L) (g : L)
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
  have h0 := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration.adjoin_twist α β E hE (Subtype.val : T → L)
    (fun i => by rw [hEa, hT i.1 i.2, sub_self])
  rw [Subtype.range_coe] at h0
  ext x
  have := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs.twist_zero _ hsep π (π.comp α.toRingHom) α β (fun _ => rfl)
    (fun x => (hπ x).symm) hu E hE h0 x
  rwa [hEa, sub_eq_zero] at this

theorem derivation_eq_zero {P : Type*} [Field P] [Algebra k P] (T : Set L)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g) (η : L →ₐ[k] P)
    (E : L →ₗ[k] P) (hE : ∀ x y, E (x * y) = η x * E y + E x * η y) (hT : ∀ x ∈ T, E x = 0)
    (x : L) : E x = 0 := by
  have h0 := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration.adjoin_twist η η E hE (Subtype.val : T → L)
    (fun i => hT i.1 i.2)
  rw [Subtype.range_coe] at h0
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs.twist_zero _ hsep (RingHom.id P) η.toRingHom η η (fun _ => rfl)
    (fun _ => rfl) (fun r hr => IsUnit.mk0 r hr) E hE h0 x

end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {P : Type u} [NormedField P]
  [Algebra k P] {σ : Type} [Fintype σ]

noncomputable def linearPart (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) : L →ₗ[k] P where
  toFun h := ∑ m, c m * coeff (Finsupp.single m 1) (Φ h)
  map_add' x y := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply, LinearMap.map_smul_of_tower, mul_smul_comm,
      Finset.smul_sum]

lemma linearDerivation_apply (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) (h : L) :
    linearPart Φ c h = ∑ m, c m * coeff (Finsupp.single m 1) (Φ h) := rfl

lemma linearDerivation_mul (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (hc : ∀ h, constantCoeff (Φ h) = η h) (c : σ → P) (x y : L) :
    linearPart Φ c (x * y) = η x * linearPart Φ c y + linearPart Φ c x * η y := by
  simp only [linearDerivation_apply, map_mul, coeff_single_mul, hc, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring

lemma linearDerivation_C (Φ : L →ₐ[k] MvPowerSeries σ P) (c : σ → P) {h : L} {a : P}
    (hh : Φ h = C a) : linearPart Φ c h = 0 := by
  classical
  rw [linearDerivation_apply, hh]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), mul_zero]

theorem vector_eq_zero_of_span_eq_top (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (hc : ∀ h, constantCoeff (Φ h) = η h) (T : Set L)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g) [DecidableEq σ]
    (hgen : ∀ m, ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      ∀ m', ∑ s, a s * coeff (Finsupp.single m' 1) (Φ (h s)) = if m' = m then 1 else 0)
    (c : σ → P) (hT : ∀ x ∈ T, linearPart Φ c x = 0) : c = 0 := by
  funext m
  obtain ⟨r, h, a, hh⟩ := hgen m
  have hz : ∀ x, linearPart Φ c x = 0 :=
    derivation_eq_zero T hsep η (linearPart Φ c) (linearDerivation_mul Φ η hc c) hT
  have e : ∑ s, a s * linearPart Φ c (h s) = c m := by
    simp only [linearDerivation_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m', ∑ s, a s * (c m' * coeff (Finsupp.single m' 1) (Φ (h s))) =
        c m' * (if m' = m then 1 else 0) := fun m' => by
      rw [← hh m', Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← e]
  simp [hz]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange
