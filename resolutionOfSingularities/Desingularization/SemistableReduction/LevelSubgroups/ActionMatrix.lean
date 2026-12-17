import Desingularization.SemistableReduction.LevelSubgroups.FiniteIsometrySubgroup
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

section
variable {κ : Type u} [Field κ] {M : ℕ} {I : Ideal (MvPolynomial (Fin M) κ)}
  {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (hR : TriangularSubstActsOnEchelonBasis.{u}) (F : WeightEchelonBasis I Cb) (hIC : ∀ G ∈ I, G ∈ Cb)

def dualFunctionals : Fin F.m → (Fin M →₀ ℕ) →₀ κ := Classical.choose (hR κ M I Cb F hIC)

theorem dualFunctionals_spec : ∀ (R : Type u) [CommRing R] (φ₁ φ₂ : κ →+* R) (g : Matrix (Fin M) (Fin M) R), IsLowerTriangular g →
    (∀ G ∈ I, linearSubst g (map φ₂ G) ∈ I.map (map φ₁)) →
    (∀ i, linearSubst g (map φ₂ (F.y i)) ∈ Submodule.span R (map φ₁ '' (Cb : Set (MvPolynomial (Fin M) κ)))) →
    let Θ : Matrix (Fin F.m) (Fin F.m) R :=
      Matrix.of fun i i' => coeffPairing φ₁ (dualFunctionals hR F hIC i') (linearSubst g (map φ₂ (F.y i)))
    IsLowerTriangular Θ ∧ (∀ i, Θ i i = ∏ a, g a a ^ F.α i a) ∧
    (∀ i, linearSubst g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈ I.map (map φ₁)) ∧
    ∀ Q ∈ Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.spanMap φ₂ F.boundedRelations, linearSubst Θ Q ∈ Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.spanMap φ₁ F.boundedRelations :=
  Classical.choose_spec (hR κ M I Cb F hIC)

def actionMatrix (g : Matrix (Fin M) (Fin M) κ) : Matrix (Fin F.m) (Fin F.m) κ :=
  Matrix.of fun i i' => coeffPairing (RingHom.id κ) (dualFunctionals hR F hIC i') (linearSubst g (F.y i))

def IsTriangularPreserving (g : Matrix (Fin M) (Fin M) κ) : Prop :=
  IsLowerTriangular g ∧ (∀ G ∈ I, linearSubst g G ∈ I) ∧ ∀ G ∈ Cb, linearSubst g G ∈ Cb

lemma map_ringHom_id : (map (RingHom.id κ) : MvPolynomial (Fin M) κ →+* _) = RingHom.id _ :=
  RingHom.ext MvPolynomial.map_id

lemma actionMatrix_spec {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) :
    IsLowerTriangular (actionMatrix hR F hIC g) ∧ (∀ i, actionMatrix hR F hIC g i i = ∏ a, g a a ^ F.α i a) ∧
    (∀ i, linearSubst g (F.y i) - ∑ i', C (actionMatrix hR F hIC g i i') * F.y i' ∈ I) ∧
    ∀ Q ∈ Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.spanMap (RingHom.id κ) F.boundedRelations, linearSubst (actionMatrix hR F hIC g) Q ∈ Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.spanMap (RingHom.id κ) F.boundedRelations := by
  have h := dualFunctionals_spec hR F hIC κ (RingHom.id κ) (RingHom.id κ) g hg.1
    (by intro G hG; rw [map_ringHom_id, Ideal.map_id, RingHom.id_apply]; exact hg.2.1 G hG)
    (by
      intro i
      rw [map_ringHom_id, RingHom.id_apply]
      exact Submodule.subset_span ⟨linearSubst g (F.y i), hg.2.2 _ (F.mem i), rfl⟩)
  dsimp only at h
  simp only [map_ringHom_id, Ideal.map_id, RingHom.id_apply] at h
  exact h

lemma actionMatrix_eq_of_linearSubst_basis {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) (c : Matrix (Fin F.m) (Fin F.m) κ)
    (hc : ∀ i, linearSubst g (F.y i) - ∑ i', C (c i i') * F.y i' ∈ I) : actionMatrix hR F hIC g = c := by
  refine Matrix.ext fun i i' => ?_
  have h1 := (actionMatrix_spec hR F hIC hg).2.2.1 i
  have h2 : ∑ i', C (c i i' - actionMatrix hR F hIC g i i') * F.y i' ∈ I := by
    have e : ∑ i', C (c i i' - actionMatrix hR F hIC g i i') * F.y i' =
        (linearSubst g (F.y i) - ∑ i', C (actionMatrix hR F hIC g i i') * F.y i') - (linearSubst g (F.y i) - ∑ i', C (c i i') * F.y i') := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]; exact I.sub_mem h1 (hc i)
  have := congrFun (eq_zero_of_sum_C_mul_basis_mem F _ h2) i'
  exact (sub_eq_zero.1 this).symm

lemma isTriangularPreserving_mul {g g' : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (hg' : IsTriangularPreserving (I := I) (Cb := Cb) g') : IsTriangularPreserving (I := I) (Cb := Cb) (g * g') := by
  refine ⟨fun a b h => lowerTriangular_mul_apply_eq_zero_of_lt _ _ hg.1 hg'.1 a b h, fun G hG => ?_, fun G hG => ?_⟩
  · rw [← linearSubst_linearSubst]; exact hg'.2.1 _ (hg.2.1 G hG)
  · rw [← linearSubst_linearSubst]; exact hg'.2.2 _ (hg.2.2 G hG)

lemma actionMatrix_mul {g g' : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (hg' : IsTriangularPreserving (I := I) (Cb := Cb) g') : actionMatrix hR F hIC (g * g') = actionMatrix hR F hIC g * actionMatrix hR F hIC g' := by
  apply actionMatrix_eq_of_linearSubst_basis hR F hIC (isTriangularPreserving_mul hg hg')
  intro i
  have h1 := (actionMatrix_spec hR F hIC hg).2.2.1 i
  have h2 := (actionMatrix_spec hR F hIC hg').2.2.1
  rw [← linearSubst_linearSubst]
  have e : linearSubst g' (linearSubst g (F.y i)) - ∑ i'', C ((actionMatrix hR F hIC g * actionMatrix hR F hIC g') i i'') * F.y i'' =
      linearSubst g' (linearSubst g (F.y i) - ∑ i', C (actionMatrix hR F hIC g i i') * F.y i') +
        ∑ i', C (actionMatrix hR F hIC g i i') * (linearSubst g' (F.y i') - ∑ i'', C (actionMatrix hR F hIC g' i' i'') * F.y i'') := by
    simp only [map_sub, map_sum, map_mul, linearSubst_C, Matrix.mul_apply, map_sum, Finset.sum_mul, mul_sub,
      Finset.mul_sum, Finset.sum_sub_distrib]
    have key : ∑ x, ∑ i₁, C (actionMatrix hR F hIC g i i₁) * C (actionMatrix hR F hIC g' i₁ x) * F.y x =
        ∑ x, ∑ i₁, C (actionMatrix hR F hIC g i x) * (C (actionMatrix hR F hIC g' x i₁) * F.y i₁) := by
      rw [Finset.sum_comm]; simp only [mul_assoc]
    rw [key]; ring
  rw [e]
  exact I.add_mem (hg'.2.1 _ h1) (I.sum_mem fun i' _ => I.mul_mem_left _ (h2 i'))

lemma actionMatrix_eq_one_iff {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) :
    actionMatrix hR F hIC g = 1 ↔ ∀ i, linearSubst g (F.y i) - F.y i ∈ I := by
  constructor
  · intro h i
    have := (actionMatrix_spec hR F hIC hg).2.2.1 i
    rw [h] at this
    simpa [Matrix.one_apply] using this
  · intro h
    apply actionMatrix_eq_of_linearSubst_basis hR F hIC hg
    intro i
    simpa [Matrix.one_apply] using h i

lemma linearSubst_sub_mem_of_forall_basis {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (h : ∀ i, linearSubst g (F.y i) - F.y i ∈ I) : ∀ G ∈ Cb, linearSubst g G - G ∈ I := by
  intro G hG
  obtain ⟨Q, hQ⟩ := F.gen G hG
  have hq : ∀ x : Fin F.m → MvPolynomial (Fin M) κ,
      Ideal.Quotient.mk I (aeval x Q) = aeval (fun i => Ideal.Quotient.mk I (x i)) Q := by
    intro x
    rw [← Ideal.Quotient.mkₐ_eq_mk κ, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hsub : linearSubst g (aeval F.y Q) = aeval (fun i => linearSubst g (F.y i)) Q := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have key : linearSubst g (aeval F.y Q) - aeval F.y Q ∈ I := by
    rw [← Ideal.Quotient.eq, hsub, hq, hq]
    rw [show (fun i => Ideal.Quotient.mk I (linearSubst g (F.y i))) = (fun i => Ideal.Quotient.mk I (F.y i)) from
      funext fun i => Ideal.Quotient.eq.2 (h i)]
  have e : linearSubst g G - G = (linearSubst g (G - aeval F.y Q) - (G - aeval F.y Q)) +
      (linearSubst g (aeval F.y Q) - aeval F.y Q) := by rw [map_sub]; ring
  rw [e]
  exact I.add_mem (I.sub_mem (hg.2.1 _ hQ) hQ) key

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
