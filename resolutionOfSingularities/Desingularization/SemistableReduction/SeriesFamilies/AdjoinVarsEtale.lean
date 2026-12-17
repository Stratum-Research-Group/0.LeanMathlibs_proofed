import Desingularization.SemistableReduction.SeriesFamilies.AdjoinVarsPolynomial
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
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
  have h2 : MvPolynomial.map φ =
      e.toRingHom.comp (algebraMap (MvPolynomial σ R) (MvPolynomial σ R ⊗[R] S)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [e, Algebra.TensorProduct.algebraMap_apply]
      rfl
    · intro b
      simp [e, Algebra.TensorProduct.algebraMap_apply]
  rw [h2]
  exact RingHom.Etale.respectsIso.1 _ e h1

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem monomialSubalgebra_extendUnitsByVars_eq_adjoinVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) {r c d : ℕ}
    (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    monomialSubalgebra (k := k) (extendUnitsByVars i e v hv0) (prodNatSubmonoid m Q) (i ∘ y) (i ∘ W) = adjoinVars i (monomialSubalgebra (k := k) e Q y W) v := by
  have hmem : ∀ z ∈ monomialSubalgebra (k := k) e Q y W, i z ∈ adjoinVars i (monomialSubalgebra (k := k) e Q y W) v :=
    fun z hz => Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
  have hvm : ∀ b, v b ∈ adjoinVars i (monomialSubalgebra (k := k) e Q y W) v :=
    fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((⟨q, hq, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, laurentMonomial_extendUnitsByVars]
      refine Subalgebra.mul_mem _ (hmem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hq.1, rfl⟩))))
        (Subalgebra.prod_mem _ fun b _ => ?_)
      rw [← Int.toNat_of_nonneg (hq.2 b), zpow_natCast]
      exact Subalgebra.pow_mem _ (hvm b) _
    · exact hmem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact hmem _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · have hle : (monomialSubalgebra (k := k) e Q y W).map i ≤
          monomialSubalgebra (k := k) (extendUnitsByVars i e v hv0) (prodNatSubmonoid m Q) (i ∘ y) (i ∘ W) := by
        rw [monomialSubalgebra, AlgHom.map_adjoin]
        apply Algebra.adjoin_le
        rintro _ ⟨w, hw, rfl⟩
        rcases hw with ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · refine Algebra.subset_adjoin
            (Or.inl (Or.inl ⟨embedLeft r m a, ⟨by simpa using ha, fun b => by simp⟩, ?_⟩))
          rw [laurentMonomial_extendUnitsByVars]; simp
        · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
        · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
      exact hle hx
    · classical
      refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨embedRight r m (Pi.single b 1),
        ⟨by simp only [embedRight_castAdd]; exact Q.zero_mem, fun c => ?_⟩, ?_⟩))
      · simp only [embedRight_natAdd, Pi.single_apply]; split_ifs <;> simp
      · rw [laurentMonomial_extendUnitsByVars]
        have h0 : (fun j => embedRight r m (Pi.single b 1) (Fin.castAdd m j)) = 0 := by
          funext j; simp
        rw [h0, laurentMonomial_zero, map_one, one_mul, Finset.prod_eq_single b]
        · simp
        · intro c _ hc; simp [Pi.single_apply, hc]
        · simp

theorem exists_isEtaleInclusion_adjoinVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    {P A1 : Subalgebra k K} (hPA : P ≤ A1) (hEt : IsEtaleInclusion P A1 hPA) :
    ∃ h : adjoinVars i P v ≤ adjoinVars i A1 v, IsEtaleInclusion (adjoinVars i P v) (adjoinVars i A1 v) h := by
  have h : adjoinVars i P v ≤ adjoinVars i A1 v :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (fun x hx => Subalgebra.map_mono hPA hx))
  refine ⟨h, ?_⟩
  show RingHom.Etale (Subalgebra.inclusion h).toRingHom
  have hmap := etale_mvPolynomial_map (Subalgebra.inclusion hPA).toRingHom hEt (Fin m)
  have hcomp : (evalVars i A1 v).comp (MvPolynomial.map (Subalgebra.inclusion hPA).toRingHom) =
      evalVars i P v := by
    apply MvPolynomial.ringHom_ext
    · intro s; simp
    · intro b; simp
  have key : (Subalgebra.inclusion h).toRingHom = ((mvPolynomialEquivAdjoinVars i A1 v hv).toRingHom.comp
      (MvPolynomial.map (Subalgebra.inclusion hPA).toRingHom)).comp
        (mvPolynomialEquivAdjoinVars i P v hv).symm.toRingHom := by
    apply RingHom.ext; intro x
    apply Subtype.ext
    have hx : x = mvPolynomialEquivAdjoinVars i P v hv ((mvPolynomialEquivAdjoinVars i P v hv).symm x) :=
      ((mvPolynomialEquivAdjoinVars i P v hv).apply_symm_apply x).symm
    set p := (mvPolynomialEquivAdjoinVars i P v hv).symm x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [coe_mvPolynomialEquivAdjoinVars_apply, ← RingHom.comp_apply, hcomp]
    conv_lhs => rw [hx]
    rfl
  rw [key]
  exact RingHom.Etale.respectsIso.2 _ _ (RingHom.Etale.respectsIso.1 _ _ hmap)
end
end Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
