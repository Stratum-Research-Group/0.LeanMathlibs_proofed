import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.Defs
open scoped NNReal
open MvPolynomial
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

theorem algebraicIndependent_add_const {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] {t : ι → A}
    (ht : AlgebraicIndependent k t) (c : ι → k) :
    AlgebraicIndependent k (fun i => t i + algebraMap k A (c i)) := by
  rw [algebraicIndependent_iff_injective_aeval] at ht ⊢
  have hcomp : (aeval (fun i => t i + algebraMap k A (c i)) : MvPolynomial ι k →ₐ[k] A) =
      (aeval t).comp (aeval fun i => X i + C (c i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hinj : Function.Injective
      (aeval (fun i => X i + C (c i)) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k) := by
    have hinv : ((aeval fun i => X i - C (c i)) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k).comp
        (aeval fun i => X i + C (c i)) = AlgHom.id k _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    have hleft : ∀ P : MvPolynomial ι k,
        (aeval fun i => X i - C (c i) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k)
          ((aeval fun i => X i + C (c i) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k) P) = P :=
      fun P => AlgHom.congr_fun hinv P
    intro P Q h
    rw [← hleft P, ← hleft Q, h]
  rw [hcomp]
  exact ht.comp hinj

theorem independent_of_choice : ConstantIndependentOfTau.{u} := by
  intro k _ Ω _ _ w K C ht
  have key := algebraicIndependent_add_const ht
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
  convert key using 1
  funext i
  rcases i with i | i | i
  · simp [tauConstant, LocalUniformization.MonomialChart.parameter]
  · simp [tauConstant, LocalUniformization.MonomialChart.parameter, add_comm]
  · simp [tauConstant, LocalUniformization.MonomialChart.parameter]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
