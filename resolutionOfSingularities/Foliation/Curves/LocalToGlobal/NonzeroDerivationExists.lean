import Foliation.Curves.LocalToGlobal.StrictHenselDerivationFacts
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.LocalToGlobal

open IntermediateField.algebraAdjoinAdjoin

section PolyDer

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F]
  {ι : Type*} {t : ι → F} (hind : AlgebraicIndependent k t)

noncomputable def partialDerivAdjoin (i : ι) : Derivation k (Algebra.adjoin k (Set.range t)) F :=
  Derivation.mk'
    { toFun := fun a => MvPolynomial.aeval t (MvPolynomial.pderiv i (hind.repr a))
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, MvPolynomial.pderiv_mul, map_add,
        hind.aeval_repr, Subalgebra.smul_def, smul_eq_mul]
      ring)

theorem repr_generator_eq_X (j : ι) (h : t j ∈ Algebra.adjoin k (Set.range t)) :
    hind.repr ⟨t j, h⟩ = MvPolynomial.X j := by
  show hind.aevalEquiv.symm _ = _
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (by simp)

theorem partialDerivAdjoin_apply_self (i : ι) (h : t i ∈ Algebra.adjoin k (Set.range t)) :
    partialDerivAdjoin hind i ⟨t i, h⟩ = 1 := by
  classical
  show MvPolynomial.aeval t (MvPolynomial.pderiv i (hind.repr ⟨t i, h⟩)) = _
  rw [repr_generator_eq_X, MvPolynomial.pderiv_X]
  simp

end PolyDer

theorem exists_derivation_extend_of_formallyEtale {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] [AddCommGroup M] [Module T M] [Module S M]
    [Module R M] [IsScalarTower S T M] [IsScalarTower R T M] [IsScalarTower R S M]
    [Algebra.FormallyEtale S T] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  let L₀ : KaehlerDifferential R S →ₗ[S] M := D.liftKaehlerDifferential
  let L₁ : TensorProduct S T (KaehlerDifferential R S) →ₗ[T] M := L₀.liftBaseChange T
  let L₂ : KaehlerDifferential R T →ₗ[T] M := L₁ ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
  refine ⟨L₂.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  simp [L₂, L₁, L₀, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem existsNonzeroDerivation : ExistsNonzeroDerivation.{u} := by
  intro k F _ _ _ _ _ hnalg
  obtain ⟨s, hb⟩ := exists_isTranscendenceBasis k F
  have hne : Nonempty s := hb.nonempty_iff_transcendental.2
    (Algebra.transcendental_iff_not_isAlgebraic.2 hnalg)
  obtain ⟨i⟩ := hne
  set t : s → F := (↑)
  have hind : AlgebraicIndependent k t := hb.1

  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range t))
      (IntermediateField.adjoin k (Set.range t)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  obtain ⟨D1, hD1⟩ := exists_derivation_extend_of_formallyEtale (R := k) (S := Algebra.adjoin k (Set.range t))
    (T := IntermediateField.adjoin k (Set.range t)) (M := F) (partialDerivAdjoin hind i)

  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range t)) F := hb.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin k (Set.range t)) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨D2, hD2⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := IntermediateField.adjoin k (Set.range t))
    (F' := F) (M := F) D1
  refine ⟨D2, fun h0 => ?_⟩
  have hmem : t i ∈ Algebra.adjoin k (Set.range t) := Algebra.subset_adjoin ⟨i, rfl⟩
  have e1 := hD1 ⟨t i, hmem⟩
  rw [partialDerivAdjoin_apply_self] at e1
  have e2 := congrArg (fun D : Derivation k _ F => D (algebraMap (Algebra.adjoin k (Set.range t))
    (IntermediateField.adjoin k (Set.range t)) ⟨t i, hmem⟩)) hD2
  simp only [Derivation.compAlgebraMap_apply] at e2
  rw [e1, h0] at e2
  simp at e2

end Foliation.Curves.LocalToGlobal
