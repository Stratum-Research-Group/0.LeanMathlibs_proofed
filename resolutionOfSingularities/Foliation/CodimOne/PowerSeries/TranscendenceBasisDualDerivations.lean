import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.CodimOne.PowerSeries.FracDerivationLogFrame
import Foliation.CodimOne.PowerSeries.CoeffLogFrameDualBasis

universe u v w

open MvPolynomial

namespace Foliation.CodimOne.PowerSeries

section Exist

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]

noncomputable def transportDerivation {L : Type*} [Field L] [Algebra k L] (F : IntermediateField k K) (e : L ≃ₐ[k] F)
    (d0 : Derivation k L L) : Derivation k F K :=
  Derivation.mk' ((IsScalarTower.toAlgHom k F K).toLinearMap ∘ₗ e.toLinearMap ∘ₗ d0.toLinearMap ∘ₗ
      e.symm.toLinearMap) fun x y => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe,
      AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      AlgEquiv.apply_symm_apply, Algebra.smul_def]

theorem transportDerivation_apply {L : Type*} [Field L] [Algebra k L] (F : IntermediateField k K) (e : L ≃ₐ[k] F)
    (d0 : Derivation k L L) (x : F) : transportDerivation F e d0 x = algebraMap F K (e (d0 (e.symm x))) := rfl

theorem exists_derivation_extend_of_isAlgebraic [CharZero k] (F : IntermediateField k K) [Algebra.IsAlgebraic F K]
    (d : Derivation k F K) : ∃ D : Derivation k K K, ∀ x : F, D (algebraMap F K x) = d x := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let L : Ω[K⁄k] →ₗ[K] K := (LinearMap.liftBaseChange K d.liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F K).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D k K), fun x => ?_⟩
  change L (KaehlerDifferential.D k K (algebraMap F K x)) = d x
  simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]

theorem exists_dual_derivation_of_transcendenceBasis [CharZero k] {τ : Type w} (t : τ → K) (ht : IsTranscendenceBasis k t) (s : τ) :
    ∃ D : Derivation k K K, D (t s) = 1 ∧ ∀ r, r ≠ s → D (t r) = 0 := by
  classical
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range t)) K := ht.isAlgebraic_field
  let e := ht.1.aevalEquivField
  let d0 : Derivation k (FractionRing (MvPolynomial τ k)) (FractionRing (MvPolynomial τ k)) :=
    fractionRingDerivation (MvPolynomial.mkDerivation k (Pi.single s (1 : MvPolynomial τ k)))
  obtain ⟨D, hD⟩ := exists_derivation_extend_of_isAlgebraic _ (transportDerivation _ e d0)
  suffices H : ∀ r, D (t r) = if r = s then 1 else 0 from
    ⟨D, by rw [H, if_pos rfl], fun r hr => by rw [H, if_neg hr]⟩
  intro r
  have htr : t r ∈ IntermediateField.adjoin k (Set.range t) := IntermediateField.subset_adjoin k _ ⟨r, rfl⟩
  have h1 := hD ⟨t r, htr⟩
  change D (t r) = _ at h1
  rw [h1, transportDerivation_apply]
  have h2 : e.symm ⟨t r, htr⟩ = algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)) (X r) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  rw [h2]
  simp only [d0, fractionRingDerivation_algebraMap, MvPolynomial.mkDerivation_X, Pi.single_apply]
  split_ifs <;> simp

end Exist

section Frame

variable {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K] [Algebra k K] {τ : Type w}

theorem coeffFrame_lie_eq_zero (cf : TranscendenceFrame k K τ) (s r : τ) : ⁅cf.dualDerivation s, cf.dualDerivation r⁆ = 0 := by
  classical
  refine derivation_eq_zero_of_map_transcendenceBasis cf _ fun q => ?_
  rw [Derivation.commutator_apply, coeffFrame_dual, coeffFrame_dual]
  split_ifs <;> simp

theorem eq_sum_smul_coeffFrame [Fintype τ] (cf : TranscendenceFrame k K τ) (E : Derivation k K K) :
    E = ∑ s, E (cf.transcendenceBasis s) • cf.dualDerivation s := by
  classical
  refine sub_eq_zero.mp (derivation_eq_zero_of_map_transcendenceBasis cf _ fun r => ?_)
  rw [Derivation.sub_apply, derivation_sum_apply]
  simp only [Derivation.smul_apply, coeffFrame_dual, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

end Frame

theorem transcendenceBasisDualDerivations : TranscendenceBasisDualDerivations.{u, v, w} := by
  intro k _ _ K _ _ τ _
  refine ⟨fun t ht => ?_, fun cf => ⟨coeffFrame_lie_eq_zero cf, eq_sum_smul_coeffFrame cf⟩⟩
  choose D hD using exists_dual_derivation_of_transcendenceBasis t ht
  exact ⟨⟨t, D, ht, fun s => (hD s).1, fun s r h => (hD s).2 r (Ne.symm h)⟩, rfl⟩

end Foliation.CodimOne.PowerSeries
