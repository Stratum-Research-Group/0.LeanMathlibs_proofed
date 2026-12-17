import Foliation.Curves.LocalToGlobal.HenselisationInStrictHenselisation
import Foliation.Curves.LocalToGlobal.ParametersAlgebraicallyIndependent

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

theorem mvPolynomial_isIntegrallyClosed (A : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) A) := by
  intro n
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    haveI := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem ev_div (hS : S.IsStandard) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) (h0 : S.residueEval b ≠ 0) :
    S.residueEval (a / b) = S.residueEval a / S.residueEval b := by
  rw [div_eq_mul_inv, hS.residueEval_mul _ ha _ (inv_mem_Osh_of_ev_ne_zero hS hb h0), residueEval_inv_of_mem_strictHenselization hS hb h0, div_eq_mul_inv]

theorem valuationRing_liftedValuationRing (hS : S.IsStandard) : ValuationRing (liftedValuationRing hS) := by
  rw [ValuationRing.iff_dvd_total]
  have key : ∀ a b : liftedValuationRing hS, ‖S.residueEval b‖ ≤ ‖S.residueEval a‖ → a ∣ b := by
    intro a b hab
    by_cases ha0 : S.residueEval a = 0
    · rw [ha0, norm_zero] at hab
      have hb0 : S.residueEval b = 0 := norm_le_zero_iff.1 hab
      have : (b : E) = 0 := by
        by_contra hne; exact ev_ne_zero_of_mem_liftFieldAlgClosure hS b.2.1 hne hb0
      refine ⟨0, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero, mul_zero]; exact this
    · have ha' : (a : E) ≠ 0 := by intro e; rw [e, ev_map_zero hS] at ha0; exact ha0 rfl
      have hc : (b : E) / a ∈ S.valuationRingLift := by
        refine ⟨(FTaField hS).div_mem b.2.1 a.2.1, ?_, ?_⟩
        · rw [ev_div hS b.2.1.1 a.2.1.1 ha0]; exact (algClosureInCompletion S.residueField).div_mem b.2.2.1 a.2.2.1
        · rw [ev_div hS b.2.1.1 a.2.1.1 ha0, norm_div]
          exact div_le_one_of_le₀ hab (norm_nonneg _)
      refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul]
      show (b : E) = a * (b / a)
      rw [mul_div_cancel₀ _ ha']
  exact ⟨fun a b => (le_total ‖S.residueEval b‖ ‖S.residueEval a‖).imp (key a b) (key b a)⟩

theorem liftField_le_FTaField (hS : S.IsStandard) : S.liftField ≤ FTaField hS := fun x hx =>
  ⟨liftField_subset_Osh hS hx, isAlgebraic_algebraMap (⟨x, hx⟩ : S.liftField)⟩

theorem algebraicIndependent_n_FTaField (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) : AlgebraicIndependent (FTaField hS) S.regularParams := by
  letI : Algebra S.liftField (FTaField hS) := (IntermediateField.inclusion (liftField_le_FTaField hS)).toRingHom.toAlgebra
  haveI : IsScalarTower S.liftField (FTaField hS) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic S.liftField (FTaField hS) := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic S.liftField (x : E) := x.2.2
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom S.liftField (FTaField hS) E)
      (algebraMap (FTaField hS) E).injective).1 hx
  exact (algebraicIndependent_n_liftField hS hReg).extendScalars (FTaField hS)

theorem algebraicIndependent_algebraMap_mul {F A : Type*} [Field F] [CommRing A] [Algebra F A] {ι : Type*} {x : ι → A}
    (hx : AlgebraicIndependent F x) (c : ι → F) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent F (fun i => algebraMap F A (c i) * x i) := by
  let φ : MvPolynomial ι F →ₐ[F] MvPolynomial ι F := MvPolynomial.aeval fun i => MvPolynomial.C (c i) * MvPolynomial.X i
  let φ' : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
    MvPolynomial.aeval fun i => MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i
  have hφφ' : φ'.comp φ = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [φ, φ', AlgHom.comp_apply, MvPolynomial.aeval_X, _root_.map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, AlgHom.id_apply, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ (hc i),
      MvPolynomial.C_1, one_mul]
  have hinj : Function.Injective φ := fun p q h => by
    have := congrArg φ' h
    simpa [← AlgHom.comp_apply, hφφ'] using this
  have he : MvPolynomial.aeval (fun i => algebraMap F A (c i) * x i) = (MvPolynomial.aeval x).comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ, MvPolynomial.aeval_X]
  show Function.Injective (MvPolynomial.aeval (fun i => algebraMap F A (c i) * x i))
  rw [he, AlgHom.coe_comp]
  have hx' : Function.Injective (MvPolynomial.aeval x : MvPolynomial ι F →ₐ[F] A) := hx
  exact hx'.comp hinj

theorem algebraicIndependent_omega_FTaField (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : AlgebraicIndependent (FTaField hS) (S.scaledParam M) := by
  have hX : ∀ i, S.liftedMonomial (M i) ∈ FTaField hS := fun i => (StrictHenselianSetting.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow hS (hM i)).1
  let c : Fin S.dim → FTaField hS := fun i => (⟨S.liftedMonomial (M i), hX i⟩ : FTaField hS)⁻¹
  have hc : ∀ i, c i ≠ 0 := fun i => inv_ne_zero (fun h => (StrictHenselianSetting.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow hS (hM i)).2.2.1 (congrArg Subtype.val h))
  have := algebraicIndependent_algebraMap_mul (algebraicIndependent_n_FTaField hS hReg) c hc
  have e : (fun i => algebraMap (FTaField hS) E (c i) * S.regularParams i) = S.scaledParam M := by
    funext i
    simp only [c, scaledParam, div_eq_mul_inv, mul_comm (S.regularParams i)]
    rfl
  rwa [e] at this

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
