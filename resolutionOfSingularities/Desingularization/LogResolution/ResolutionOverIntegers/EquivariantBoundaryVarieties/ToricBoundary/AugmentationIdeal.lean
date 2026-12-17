import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))

noncomputable def augmentation (hQ : IsSharp Q) : AddMonoidAlgebra k Q →ₐ[k] k := by
  classical
  exact AddMonoidAlgebra.lift k k Q
    { toFun := fun q => if (Multiplicative.toAdd q : Q) = 0 then 1 else 0
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul]
        by_cases ha : (Multiplicative.toAdd a : Q) = 0
        · by_cases hb : (Multiplicative.toAdd b : Q) = 0 <;> simp [ha, hb]
        · have hab : Multiplicative.toAdd a + Multiplicative.toAdd b ≠ (0 : Q) := by
            intro h
            apply ha
            have h' : ((Multiplicative.toAdd b : Q) : Fin r → ℤ) = -((Multiplicative.toAdd a : Q) : Fin r → ℤ) := by
              have := congrArg Subtype.val h
              simp only [AddSubmonoid.coe_add, ZeroMemClass.coe_zero] at this
              exact eq_neg_of_add_eq_zero_right this
            exact Subtype.ext (hQ _ (Multiplicative.toAdd a).2 (h' ▸ (Multiplicative.toAdd b).2))
          simp [ha, hab] }

theorem augmentation_single (hQ : IsSharp Q) (q : Q) (a : k) :
    augmentation k Q hQ (AddMonoidAlgebra.single q a) = if q = 0 then a else 0 := by
  classical
  simp only [augmentation, AddMonoidAlgebra.lift_single]
  split_ifs with h <;> simp [h]

variable (c d : ℕ)

noncomputable def augmentationPoly (hQ : IsSharp Q) : ToricPolynomialRing k Q (c + d) →+* MvPolynomial (Fin d) k :=
  eval₂Hom ((C : k →+* MvPolynomial (Fin d) k).comp (augmentation k Q hQ).toRingHom)
    (Fin.addCases (fun _ => 0) (fun j => X j))

noncomputable def extraVarsInclusion : MvPolynomial (Fin d) k →+* ToricPolynomialRing k Q (c + d) :=
  eval₂Hom ((C : AddMonoidAlgebra k Q →+* ToricPolynomialRing k Q (c + d)).comp (algebraMap k (AddMonoidAlgebra k Q)))
    (fun j => X (Fin.natAdd c j))

noncomputable def monomialCoordIdeal : Ideal (ToricPolynomialRing k Q (c + d)) :=
  Ideal.span ({x | ∃ q : Q, (q : Fin r → ℤ) ≠ 0 ∧ x = toricMonomial k Q (c + d) q} ∪
    Set.range fun i : Fin c => (X (Fin.castAdd d i) : ToricPolynomialRing k Q (c + d)))

theorem sub_extraVarsInclusion_augmentationPoly_mem (hQ : IsSharp Q) (f : ToricPolynomialRing k Q (c + d)) :
    f - extraVarsInclusion k Q c d (augmentationPoly k Q c d hQ f) ∈ monomialCoordIdeal k Q c d := by
  have key : (Ideal.Quotient.mk (monomialCoordIdeal k Q c d)).comp ((extraVarsInclusion k Q c d).comp (augmentationPoly k Q c d hQ)) =
      Ideal.Quotient.mk (monomialCoordIdeal k Q c d) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have : ((Ideal.Quotient.mk (monomialCoordIdeal k Q c d)).comp ((extraVarsInclusion k Q c d).comp (augmentationPoly k Q c d hQ))).comp C =
          (Ideal.Quotient.mk (monomialCoordIdeal k Q c d)).comp C := by
        apply AddMonoidAlgebra.ringHom_ext
        · intro b
          simp [augmentationPoly, extraVarsInclusion, augmentation_single]
        · intro q
          by_cases hq : q = 0
          · subst hq; simp [augmentationPoly, extraVarsInclusion, augmentation_single, ← AddMonoidAlgebra.one_def]
          · simp only [RingHom.coe_comp, Function.comp_apply, augmentationPoly, extraVarsInclusion, eval₂Hom_C, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, augmentation_single, if_neg hq, map_zero]
            symm
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Submodule.subset_span (Or.inl ⟨q, fun h => hq (Subtype.ext h), rfl⟩)
      exact RingHom.congr_fun this a
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [RingHom.coe_comp, Function.comp_apply, augmentationPoly, eval₂Hom_X', Fin.addCases_left, map_zero]
        symm
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
      · simp [augmentationPoly, extraVarsInclusion]
  have := RingHom.congr_fun key f
  simp only [RingHom.coe_comp, Function.comp_apply] at this
  exact Ideal.Quotient.eq.1 this.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
