import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.ChartAlgebra
open Algebra
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

attribute [local instance] chartAlgebra

theorem nu_mem (C : MonomialChart w K) (i : C.Index) : C.valuation i ∈ C.R := by
  rcases i with i | i
  · exact (C.x_mem i).1
  · exact one_mem _

theorem prod_X_mem (C : MonomialChart w K) (s : Finset (Fin C.r)) : ∏ i ∈ s, C.x i ∈ C.R :=
  prod_mem fun i _ => (C.x_mem i).1

theorem derivation_eq_zero_on_constants {M : Type*} [AddCommGroup M] [Module (valuationRing k w) M] [Module (restrict w K).integer M]
    [IsScalarTower (valuationRing k w) (restrict w K).integer M] (hD : ValuationCharts.IsDualBasis k Ω w) (hS : LocalUniformization.StandardForm k Ω w) {C C' : MonomialChart w K}
    (hle : IsLogEtale C C') (DV : Derivation (valuationRing k w) (restrict w K).integer M)
    (ht : ∀ i (f : (restrict w K).integer), ((f : K) : Ω) = C.parameter i → DV f = 0) {J : Ω} (hJ : C.IsLogJacobian C' J)
    (f : (restrict w K).integer) (hf : ((f : K) : Ω) ∈ C'.R) :
    ∃ c : (restrict w K).integer, w ((c : K) : Ω) = w (∏ i, C.x i) * w J * w (algebraMap k Ω C'.π) ∧ c • DV f = 0 := by
  classical
  obtain ⟨e, d', hd', rfl⟩ := (isLogJacobian_iff C C' J).1 hJ
  letI : Module C'.R M := Module.compHom M (psi C').toRingHom
  haveI : IsScalarTower (valuationRing k w) C'.R M := ⟨fun a g m => by
    change psi C' (a • g) • m = a • (psi C' g • m)
    rw [map_smul, smul_assoc]⟩
  let D' : Derivation (valuationRing k w) C'.R M := Derivation.mk' (DV.toLinearMap.comp (psi C').toLinearMap) (fun a b => by
    change DV (psi C' (a * b)) = psi C' a • DV (psi C' b) + psi C' b • DV (psi C' a)
    rw [map_mul, DV.leibniz])
  obtain ⟨θ, P, h1, h2, h3, h4⟩ := isStandardSemistableRing_chart hS C'
  have hprod : coordinateZero C' * ∏ i, coordinate C' i = algebraMap (valuationRing k w) C'.R ⟨C'.π, C'.pi_lt.le⟩ := by
    apply Subtype.ext
    have hp : ((∏ i, coordinate C' i : C'.R) : Ω) = ∏ i, C'.x i := map_prod C'.R.val _ _
    change C'.x0 * ((∏ i, coordinate C' i : C'.R) : Ω) = algebraMap k Ω C'.π
    rw [hp, C'.prod_eq]
  have hδ : ∀ i j, delta hD C' hd' i (Sum.elim (coordinate C') (chartUnit C') j) =
      if i = j then Sum.elim (coordinate C') (fun _ => 1) j else 0 := by
    intro i j
    apply Subtype.ext
    rw [coe_delta, hd' i j _ (coe_t_chart C' j)]
    split_ifs
    · exact (coe_nu_chart C' j).symm
    · rfl
  have hδ0 : ∀ i, delta hD C' hd' i (coordinateZero C') = Sum.elim (fun _ => -coordinateZero C') (fun _ => 0) i := by
    intro i
    apply Subtype.ext
    rw [coe_delta, ((hD K C').2 d' hd').2.1 i _ rfl]
    rcases i with i | i <;> rfl
  have hMaxContactCover := firstCotangentHomology_subsingleton_chart (coordinateZero C') (coordinate C') (chartUnit C') (⟨C'.π, C'.pi_lt.le⟩ : valuationRing k w) hprod
    (delta hD C' hd') hδ hδ0 D' θ P h1 h2 h3 h4
  let tt : C'.Index → C'.R := fun l => ⟨C.parameter (e.symm l), hle.1 (C.t_mem _)⟩
  let νν : C'.Index → C'.R := fun l => ⟨C.valuation (e.symm l), hle.1 (nu_mem C _)⟩
  let A : Matrix C'.Index C'.Index C'.R := fun l j => ⟨jacobianMatrix C C' d' (e.symm l) j, jacobianMatrix_mem hD hle hd' _ _⟩
  let PP : C'.R := ⟨∏ i, C.x i, hle.1 (prod_X_mem C _)⟩
  have hA : ∀ l j, delta hD C' hd' j (tt l) = νν l * A l j := by
    intro l j
    apply Subtype.ext
    change d' j (parameterInField C (e.symm l)) = C.valuation (e.symm l) * jacobianMatrix C C' d' (e.symm l) j
    rw [jacobianMatrix, Matrix.of_apply, mul_div_assoc', mul_div_cancel_left₀ _ (order_ne_zero C _)]
  have hP' : ∀ i : C.Index, (⟨C.valuation i, hle.1 (nu_mem C i)⟩ : C'.R) ∣ PP := by
    rintro (a | q)
    · exact ⟨⟨∏ i ∈ Finset.univ.erase a, C.x i, hle.1 (prod_X_mem C _)⟩,
        Subtype.ext (Finset.mul_prod_erase Finset.univ C.x (Finset.mem_univ a)).symm⟩
    · exact one_dvd _
  have ht' : ∀ l, D' (tt l) = 0 := fun l => ht (e.symm l) _ rfl
  have hk := derivation_eq_zero D' (delta hD C' hd') _ _ hMaxContactCover tt νν A hA ht' PP (fun l => hP' _) ⟨_, hf⟩
  refine ⟨psi C' (PP * A.det * algebraMap (valuationRing k w) C'.R ⟨C'.π, C'.pi_lt.le⟩), ?_, hk⟩
  rw [coe_psi]
  have hdet : ((A.det : C'.R) : Ω) = ((jacobianMatrix C C' d').submatrix e.symm (Equiv.refl _)).det := by
    have := RingHom.map_det (C'.R.val : C'.R →+* Ω) A
    exact this
  change w ((∏ i, C.x i) * ((A.det : C'.R) : Ω) * algebraMap k Ω C'.π) = _
  rw [map_mul, map_mul, hdet, valuation_det_sub w _ e.symm (Equiv.refl _) e]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
