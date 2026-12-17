import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.WeightInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u w

namespace TorsorGrading

open MvPolynomial DirectSum

section
variable {ι : Type} [DecidableEq ι] [AddCommGroup ι] {S : Type u} [CommRing S] (𝒜 : ι → AddSubgroup S) [GradedRing 𝒜]
  {σ : Type}

noncomputable def coeffwiseGradedProj (i : ι) (Q : MvPolynomial σ S) : MvPolynomial σ S :=
  (AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (GradedRing.proj 𝒜 i) (map_zero _) (AddMonoidAlgebra.coeff Q)) :
    MvPolynomial σ S)

theorem coeff_coeffwiseGradedProj (i : ι) (Q : MvPolynomial σ S) (d : σ →₀ ℕ) :
    (coeffwiseGradedProj 𝒜 i Q).coeff d = GradedRing.proj 𝒜 i (Q.coeff d) := by
  simp only [coeffwiseGradedProj, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]

theorem hasCoeffsOfWeight_coeffwiseGradedProj (i : ι) (Q : MvPolynomial σ S) : HasCoeffsOfWeight 𝒜 i (coeffwiseGradedProj 𝒜 i Q) := fun d => by
  rw [coeff_coeffwiseGradedProj, GradedRing.proj_apply]; exact SetLike.coe_mem _

theorem coeffwiseGradedProj_add (i : ι) (P Q : MvPolynomial σ S) : coeffwiseGradedProj 𝒜 i (P + Q) = coeffwiseGradedProj 𝒜 i P + coeffwiseGradedProj 𝒜 i Q := by
  ext d; simp only [coeff_coeffwiseGradedProj, MvPolynomial.coeff_add_apply, map_add]

theorem coeffwiseGradedProj_eq_self {i : ι} {Q : MvPolynomial σ S} (hQ : HasCoeffsOfWeight 𝒜 i Q) : coeffwiseGradedProj 𝒜 i Q = Q := by
  ext d; rw [coeff_coeffwiseGradedProj, GradedRing.proj_apply, decompose_of_mem_same _ (hQ d)]

theorem coeffwiseGradedProj_mul_left (i : ι) {A : MvPolynomial σ S} (hA : HasCoeffsOfWeight 𝒜 0 A) (Q : MvPolynomial σ S) :
    coeffwiseGradedProj 𝒜 i (A * Q) = A * coeffwiseGradedProj 𝒜 i Q := by
  classical
  ext d
  rw [coeff_coeffwiseGradedProj, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [GradedRing.proj_apply, coe_decompose_mul_of_left_mem_zero 𝒜 (hA _), coeff_coeffwiseGradedProj, GradedRing.proj_apply]

variable {S₁ : Type u} [CommRing S₁] (𝒜₁ : ι → AddSubgroup S₁) [GradedRing 𝒜₁]

theorem gradedProj_map (f : S →+* S₁) (hf : ∀ i s, s ∈ 𝒜 i → f s ∈ 𝒜₁ i) (i : ι) (s : S) :
    GradedRing.proj 𝒜₁ i (f s) = f (GradedRing.proj 𝒜 i s) := by
  induction s using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m =>
    rw [GradedRing.proj_apply, GradedRing.proj_apply]
    by_cases hj : ‹ι› = i
    · subst hj
      rw [decompose_of_mem_same _ (hf _ _ m.2), decompose_of_mem_same _ m.2]
    · rw [decompose_of_mem_ne _ (hf _ _ m.2) hj, decompose_of_mem_ne _ m.2 hj, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem gradedProj_eval₂Hom (f : S →+* S₁) (hf : ∀ i s, s ∈ 𝒜 i → f s ∈ 𝒜₁ i) (bv : σ → S₁) (hb : ∀ b, bv b ∈ 𝒜₁ 0)
    (i : ι) (y : MvPolynomial σ S) :
    GradedRing.proj 𝒜₁ i (eval₂Hom f bv y) = eval₂Hom f bv (coeffwiseGradedProj 𝒜 i y) := by
  classical
  induction y using MvPolynomial.induction_on' with
  | monomial d c =>
    have hm : coeffwiseGradedProj 𝒜 i (monomial d c) = monomial d (GradedRing.proj 𝒜 i c) := by
      ext d'; rw [coeff_coeffwiseGradedProj, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    have hB : (d.prod fun j k => bv j ^ k) ∈ 𝒜₁ 0 := by
      rw [Finsupp.prod]
      simpa using SetLike.prod_pow_mem_graded (A := 𝒜₁) (F := d.support) (g := bv) (i := fun _ => (0 : ι))
        (fun j => d j) (fun j _ => hb j)
    rw [hm, coe_eval₂Hom, eval₂_monomial, eval₂_monomial, GradedRing.proj_apply,
      coe_decompose_mul_of_right_mem_zero 𝒜₁ hB, ← GradedRing.proj_apply, gradedProj_map 𝒜 𝒜₁ f hf]
  | add a b ha hb => rw [map_add, map_add, ha, hb, coeffwiseGradedProj_add, map_add]

end

section
variable {ι : Type} [DecidableEq ι] [AddCommGroup ι] {S : Type u} [CommRing S] (𝒜 : ι → AddSubgroup S) [GradedRing 𝒜]
  {σ : Type} (I : Ideal S)

def quotientGrading (i : ι) : AddSubgroup (S ⧸ I) := (𝒜 i).map (Ideal.Quotient.mk I).toAddMonoidHom

theorem mul_mem_grade_add : ∀ (w₁ w₂ : ι) (x y : S), x ∈ 𝒜 w₁ → y ∈ 𝒜 w₂ → x * y ∈ 𝒜 (w₁ + w₂) :=
  fun _ _ _ _ hx hy => SetLike.GradedMul.mul_mem hx hy

end

end TorsorGrading

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
