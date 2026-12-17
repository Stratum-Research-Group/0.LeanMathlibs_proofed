import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinVars
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open scoped TensorProduct
universe u

theorem etale_mvPolynomial_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (h : φ.Etale) (σ : Type) :
    (MvPolynomial.map (σ := σ) φ).Etale := by
  letI : Algebra R S := φ.toAlgebra
  have h1 : (algebraMap (MvPolynomial σ R) (MvPolynomial σ R ⊗[R] S)).Etale :=
    RingHom.Etale.isStableUnderBaseChange.tensorProduct (MvPolynomial σ R) h
  let e : MvPolynomial σ R ⊗[R] S ≃+* MvPolynomial σ S :=
    (Algebra.TensorProduct.comm R (MvPolynomial σ R) S).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv R S).toRingEquiv
  have h2 : MvPolynomial.map φ = e.toRingHom.comp (algebraMap (MvPolynomial σ R) (MvPolynomial σ R ⊗[R] S)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [e, Algebra.TensorProduct.algebraMap_apply]
      rfl
    · intro b
      simp [e, Algebra.TensorProduct.algebraMap_apply]
  rw [h2]; exact RingHom.Etale.respectsIso.1 _ e h1

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem monoidTermAlgebra_appendVarUnits_eq_adjoinVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : Set (k × (Fin r → ℤ))) (h1 : ((1 : k), (0 : Fin r → ℤ)) ∈ Q) (y : Fin c → K) (W : Fin d → K) :
    monoidTermAlgebra (vk := vk) (appendVarUnits i e v hv0) (prodNonnegExponents m Q) (i ∘ y) (i ∘ W) = adjoinVars i (monoidTermAlgebra (vk := vk) e Q y W) v := by
  have hmem : ∀ z ∈ monoidTermAlgebra (vk := vk) e Q y W, i z ∈ adjoinVars i (monoidTermAlgebra (vk := vk) e Q y W) v :=
    fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
  have hvm : ∀ b, v b ∈ adjoinVars i (monoidTermAlgebra (vk := vk) e Q y W) v := fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((⟨q, hq, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, monomialTerm_appendVarUnits]
      refine Subalgebra.mul_mem _ (hmem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hq.1, rfl⟩))))
        (Subalgebra.prod_mem _ fun b _ => ?_)
      rw [← Int.toNat_of_nonneg (hq.2 b), zpow_natCast]
      exact Subalgebra.pow_mem _ (hvm b) _
    · exact hmem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact hmem _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · have hle : (monoidTermAlgebra (vk := vk) e Q y W).map (i.restrictScalars vk.integer) ≤ monoidTermAlgebra (vk := vk) (appendVarUnits i e v hv0) (prodNonnegExponents m Q) (i ∘ y) (i ∘ W) := by
        rw [monoidTermAlgebra, AlgHom.map_adjoin]
        apply Algebra.adjoin_le
        rintro _ ⟨w, hw, rfl⟩
        rcases hw with ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨(a.1, inlExponents r m a.2), ⟨by simpa using ha, fun b => by simp⟩, ?_⟩))
          rw [monomialTerm_appendVarUnits]; simp
        · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
        · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
      exact hle hx
    · classical
      refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨((1 : k), inrExponents r m (Pi.single b 1)),
        ⟨by simp only [inrExponents_castAdd]; exact h1, fun c => ?_⟩, ?_⟩))
      · simp only [inrExponents_natAdd, Pi.single_apply]; split_ifs <;> simp
      · rw [monomialTerm_appendVarUnits]
        have h0 : (fun j => inrExponents r m (Pi.single b 1) (Fin.castAdd m j)) = 0 := by funext j; simp
        simp only [h0, monomialTerm_eq, laurentMonomial_zero, map_one, one_mul]
        rw [Finset.prod_eq_single b]
        · simp
        · intro c _ hc; simp [Pi.single_apply, hc]
        · simp

theorem isEtaleInclusion_adjoinVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    {P A1 : Subalgebra vk.integer K} (hPA : P ≤ A1) (hEt : IsEtaleInclusion P A1 hPA) :
    ∃ h : adjoinVars i P v ≤ adjoinVars i A1 v, IsEtaleInclusion (adjoinVars i P v) (adjoinVars i A1 v) h := by
  have h : adjoinVars i P v ≤ adjoinVars i A1 v :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (fun x hx => Subalgebra.map_mono hPA hx))
  refine ⟨h, ?_⟩
  show RingHom.Etale (Subalgebra.inclusion h).toRingHom
  have hmap := etale_mvPolynomial_map (Subalgebra.inclusion hPA).toRingHom hEt (Fin m)
  have hcomp : (evalVars i A1 v).comp (MvPolynomial.map (Subalgebra.inclusion hPA).toRingHom) = evalVars i P v := by
    apply MvPolynomial.ringHom_ext
    · intro s; simp
    · intro b; simp
  have key : (Subalgebra.inclusion h).toRingHom = ((evalVarsEquiv i A1 v hv).toRingHom.comp
      (MvPolynomial.map (Subalgebra.inclusion hPA).toRingHom)).comp (evalVarsEquiv i P v hv).symm.toRingHom := by
    apply RingHom.ext; intro x
    apply Subtype.ext
    have hx : x = evalVarsEquiv i P v hv ((evalVarsEquiv i P v hv).symm x) := ((evalVarsEquiv i P v hv).apply_symm_apply x).symm
    set p := (evalVarsEquiv i P v hv).symm x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [evalVarsEquiv_apply, ← RingHom.comp_apply, hcomp]
    conv_lhs => rw [hx]
    rfl
  rw [key]
  exact RingHom.Etale.respectsIso.2 _ _ (RingHom.Etale.respectsIso.1 _ _ hmap)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
