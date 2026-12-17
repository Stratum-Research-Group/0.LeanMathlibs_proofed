import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.DilatationConditions
import Desingularization.FunctorialResolution.DilatationSmoothness.Dilatations
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open Desingularization.FunctorialResolution.DilatationSmoothness

lemma smooth_dilatation_of_eq' {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {T T' : A}
    {W W' : Ideal A} (n : ℕ) (hT : T = T') (hW : W = W') (h : Algebra.Smooth R (_root_.Desingularization.FunctorialResolution.FormalTubes.dilatation T W n)) :
    Algebra.Smooth R (_root_.Desingularization.FunctorialResolution.FormalTubes.dilatation T' W' n) := by
  subst hT
  subst hW
  exact h

theorem smooth_dilatation_of_etale_map (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (t : R) (n r s : ℕ)
    (x : Fin r → A) (ht : t ∈ nonZeroDivisors R)
    (he : letI := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin r) R) A) :
    Algebra.Smooth R (_root_.Desingularization.FunctorialResolution.FormalTubes.dilatation (algebraMap R A t)
      (Ideal.span (x '' {i : Fin r | i.val < s}) ⊔ Ideal.span {algebraMap R A t ^ n}) n) := by
  classical
  let ι := {i : Fin r // ¬ i.val < s}
  let κ := {i : Fin r // i.val < s}
  let e : ι ⊕ κ ≃ Fin r := (Equiv.sumComm ι κ).trans (Equiv.sumCompl fun i : Fin r => i.val < s)
  let P := MvPolynomial (ι ⊕ κ) R
  let Q := MvPolynomial (Fin r) R
  letI algQA : Algebra Q A := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
  letI algPQ : Algebra P Q := (MvPolynomial.rename (R := R) e).toRingHom.toAlgebra
  letI algPA : Algebra P A := (MvPolynomial.aeval (R := R) (x ∘ e)).toRingHom.toAlgebra
  haveI towPQA : IsScalarTower P Q A := IsScalarTower.of_algebraMap_eq fun p => by
    change MvPolynomial.aeval (x ∘ e) p = MvPolynomial.aeval x (MvPolynomial.rename e p)
    rw [MvPolynomial.aeval_rename]
  have towRPA : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap R A c = MvPolynomial.aeval (x ∘ e) (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C]
  haveI etQA : Algebra.Etale Q A := he
  haveI etPQ : Algebra.Etale P Q := by
    let ρ : P ≃ₐ[P] Q := { MvPolynomial.renameEquiv R e with commutes' := fun _ => rfl }
    exact Algebra.Etale.of_equiv ρ
  have etPA : Algebra.Etale P A := Algebra.Etale.comp P Q A
  have key := @Desingularization.FunctorialResolution.DilatationSmoothness.dilatation_smooth_of_etale
    R _ t n ι κ _ _ ht A _ algPA _ towRPA etPA
  have hCt : algebraMap P A (MvPolynomial.C t) = algebraMap R A t := by
    change MvPolynomial.aeval (x ∘ e) (MvPolynomial.C t) = _
    rw [MvPolynomial.aeval_C]
  have hX : ∀ k : κ, algebraMap P A (MvPolynomial.X (Sum.inr k)) = x k.1 := fun k => by
    change MvPolynomial.aeval (x ∘ e) (MvPolynomial.X (Sum.inr k)) = _
    rw [MvPolynomial.aeval_X]
    rfl
  refine smooth_dilatation_of_eq' (T := algebraMap P A (MvPolynomial.C t))
    (W := Ideal.map (algebraMap P A)
      (Desingularization.FunctorialResolution.DilatationSmoothness.modelIdeal R t n ι κ)) n hCt ?_ key
  unfold Desingularization.FunctorialResolution.DilatationSmoothness.modelIdeal
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, map_pow]
  congr 2
  · ext y
    simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k.1, k.2, (hX k).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, hX ⟨i, hi⟩⟩
  · rw [hCt]

end Desingularization.FunctorialResolution.FormalTubes
