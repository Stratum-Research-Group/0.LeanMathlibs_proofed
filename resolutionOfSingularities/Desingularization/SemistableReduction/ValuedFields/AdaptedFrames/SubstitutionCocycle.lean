import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ConjugateAutomorphism
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {κ : Type u} [Field κ] {M : ℕ} {I : Ideal (MvPolynomial (Fin M) κ)}
  {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (hR : CoordinateRepresentation.{u}) (F : CoordinateFrame I Cb) (hIC : ∀ G ∈ I, G ∈ Cb)

def linearSection : Fin F.m → (Fin M →₀ ℕ) →₀ κ := Classical.choose (hR κ M I Cb F hIC)

theorem chosenField_spec : ∀ (R : Type u) [CommRing R] (φ₁ φ₂ : κ →+* R) (g : Matrix (Fin M) (Fin M) R), IsTriangular g →
    (∀ G ∈ I, substitution g (map φ₂ G) ∈ I.map (map φ₁)) →
    (∀ i, substitution g (map φ₂ (F.y i)) ∈ Submodule.span R (map φ₁ '' (Cb : Set (MvPolynomial (Fin M) κ)))) →
    let Θ : Matrix (Fin F.m) (Fin F.m) R :=
      Matrix.of fun i i' => pairing φ₁ (linearSection hR F hIC i') (substitution g (map φ₂ (F.y i)))
    IsTriangular Θ ∧ (∀ i, Θ i i = ∏ a, g a a ^ F.α i a) ∧
    (∀ i, substitution g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈ I.map (map φ₁)) ∧
    ∀ Q ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.extension φ₂ F.ideal, substitution Θ Q ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.extension φ₁ F.ideal :=
  Classical.choose_spec (hR κ M I Cb F hIC)

def substitutionHom (g : Matrix (Fin M) (Fin M) κ) : Matrix (Fin F.m) (Fin F.m) κ :=
  Matrix.of fun i i' => pairing (RingHom.id κ) (linearSection hR F hIC i') (substitution g (F.y i))

def IsAdmissibleSeries (g : Matrix (Fin M) (Fin M) κ) : Prop :=
  IsTriangular g ∧ (∀ G ∈ I, substitution g G ∈ I) ∧ ∀ G ∈ Cb, substitution g G ∈ Cb

lemma map_id_eq : (map (RingHom.id κ) : MvPolynomial (Fin M) κ →+* _) = RingHom.id _ :=
  RingHom.ext MvPolynomial.map_id

lemma cocycle_spec {g : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g) :
    IsTriangular (substitutionHom hR F hIC g) ∧ (∀ i, substitutionHom hR F hIC g i i = ∏ a, g a a ^ F.α i a) ∧
    (∀ i, substitution g (F.y i) - ∑ i', C (substitutionHom hR F hIC g i i') * F.y i' ∈ I) ∧
    ∀ Q ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.extension (RingHom.id κ) F.ideal, substitution (substitutionHom hR F hIC g) Q ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.extension (RingHom.id κ) F.ideal := by
  have h := chosenField_spec hR F hIC κ (RingHom.id κ) (RingHom.id κ) g hg.1
    (by intro G hG; rw [map_id_eq, Ideal.map_id, RingHom.id_apply]; exact hg.2.1 G hG)
    (by
      intro i
      rw [map_id_eq, RingHom.id_apply]
      exact Submodule.subset_span ⟨substitution g (F.y i), hg.2.2 _ (F.mem i), rfl⟩)
  dsimp only at h
  simp only [map_id_eq, Ideal.map_id, RingHom.id_apply] at h
  exact h

lemma cocycle_unique {g : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g) (c : Matrix (Fin F.m) (Fin F.m) κ)
    (hc : ∀ i, substitution g (F.y i) - ∑ i', C (c i i') * F.y i' ∈ I) : substitutionHom hR F hIC g = c := by
  refine Matrix.ext fun i i' => ?_
  have h1 := (cocycle_spec hR F hIC hg).2.2.1 i
  have h2 : ∑ i', C (c i i' - substitutionHom hR F hIC g i i') * F.y i' ∈ I := by
    have e : ∑ i', C (c i i' - substitutionHom hR F hIC g i i') * F.y i' =
        (substitution g (F.y i) - ∑ i', C (substitutionHom hR F hIC g i i') * F.y i') - (substitution g (F.y i) - ∑ i', C (c i i') * F.y i') := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]; exact I.sub_mem h1 (hc i)
  have := congrFun (linearApproximation_unique F _ h2) i'
  exact (sub_eq_zero.1 this).symm

lemma isGood_mul {g g' : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g)
    (hg' : IsAdmissibleSeries (I := I) (Cb := Cb) g') : IsAdmissibleSeries (I := I) (Cb := Cb) (g * g') := by
  refine ⟨fun a b h => upperTriangular_mul_apply _ _ hg.1 hg'.1 a b h, fun G hG => ?_, fun G hG => ?_⟩
  · rw [← substitution_comp]; exact hg'.2.1 _ (hg.2.1 G hG)
  · rw [← substitution_comp]; exact hg'.2.2 _ (hg.2.2 G hG)

lemma cocycle_mul {g g' : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g)
    (hg' : IsAdmissibleSeries (I := I) (Cb := Cb) g') : substitutionHom hR F hIC (g * g') = substitutionHom hR F hIC g * substitutionHom hR F hIC g' := by
  apply cocycle_unique hR F hIC (isGood_mul hg hg')
  intro i
  have h1 := (cocycle_spec hR F hIC hg).2.2.1 i
  have h2 := (cocycle_spec hR F hIC hg').2.2.1
  rw [← substitution_comp]
  have e : substitution g' (substitution g (F.y i)) - ∑ i'', C ((substitutionHom hR F hIC g * substitutionHom hR F hIC g') i i'') * F.y i'' =
      substitution g' (substitution g (F.y i) - ∑ i', C (substitutionHom hR F hIC g i i') * F.y i') +
        ∑ i', C (substitutionHom hR F hIC g i i') * (substitution g' (F.y i') - ∑ i'', C (substitutionHom hR F hIC g' i' i'') * F.y i'') := by
    simp only [map_sub, map_sum, map_mul, substitution_C, Matrix.mul_apply, map_sum, Finset.sum_mul, mul_sub,
      Finset.mul_sum, Finset.sum_sub_distrib]
    have key : ∑ x, ∑ i₁, C (substitutionHom hR F hIC g i i₁) * C (substitutionHom hR F hIC g' i₁ x) * F.y x =
        ∑ x, ∑ i₁, C (substitutionHom hR F hIC g i x) * (C (substitutionHom hR F hIC g' x i₁) * F.y i₁) := by
      rw [Finset.sum_comm]; simp only [mul_assoc]
    rw [key]; ring
  rw [e]
  exact I.add_mem (hg'.2.1 _ h1) (I.sum_mem fun i' _ => I.mul_mem_left _ (h2 i'))

lemma cocycle_eq_one_iff {g : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g) :
    substitutionHom hR F hIC g = 1 ↔ ∀ i, substitution g (F.y i) - F.y i ∈ I := by
  constructor
  · intro h i
    have := (cocycle_spec hR F hIC hg).2.2.1 i
    rw [h] at this
    simpa [Matrix.one_apply] using this
  · intro h
    apply cocycle_unique hR F hIC hg
    intro i
    simpa [Matrix.one_apply] using h i

lemma fixes_closure {g : Matrix (Fin M) (Fin M) κ} (hg : IsAdmissibleSeries (I := I) (Cb := Cb) g)
    (h : ∀ i, substitution g (F.y i) - F.y i ∈ I) : ∀ G ∈ Cb, substitution g G - G ∈ I := by
  intro G hG
  obtain ⟨Q, hQ⟩ := F.gen G hG
  have hq : ∀ x : Fin F.m → MvPolynomial (Fin M) κ,
      Ideal.Quotient.mk I (aeval x Q) = aeval (fun i => Ideal.Quotient.mk I (x i)) Q := by
    intro x
    rw [← Ideal.Quotient.mkₐ_eq_mk κ, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hsub : substitution g (aeval F.y Q) = aeval (fun i => substitution g (F.y i)) Q := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have key : substitution g (aeval F.y Q) - aeval F.y Q ∈ I := by
    rw [← Ideal.Quotient.eq, hsub, hq, hq]
    rw [show (fun i => Ideal.Quotient.mk I (substitution g (F.y i))) = (fun i => Ideal.Quotient.mk I (F.y i)) from
      funext fun i => Ideal.Quotient.eq.2 (h i)]
  have e : substitution g G - G = (substitution g (G - aeval F.y Q) - (G - aeval F.y Q)) +
      (substitution g (aeval F.y Q) - aeval F.y Q) := by rw [map_sub]; ring
  rw [e]
  exact I.add_mem (I.sub_mem (hg.2.1 _ hQ) hQ) key

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
