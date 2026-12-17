import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} (τ : Fin n → K)

noncomputable def polynomialTaylor : MvPolynomial (Fin n) k →ₐ[k] MvPowerSeries (Fin n) K :=
  MvPolynomial.aeval fun i => MvPowerSeries.C (τ i) + MvPowerSeries.X i

lemma constantCoeff_polynomialTaylor (P : MvPolynomial (Fin n) k) :
    MvPowerSeries.constantCoeff (polynomialTaylor τ P) = MvPolynomial.aeval (R := k) τ P := by
  have : (MvPowerSeries.constantCoeff (σ := Fin n) (R := K)).comp (polynomialTaylor τ).toRingHom =
      (MvPolynomial.aeval (R := k) τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [polynomialTaylor, MvPowerSeries.algebraMap_apply]
    · intro i; simp [polynomialTaylor]
  exact RingHom.congr_fun this P

lemma isUnit_polynomialTaylor (hτ : AlgebraicIndependent k τ) (P : nonZeroDivisors (MvPolynomial (Fin n) k)) :
    IsUnit (polynomialTaylor τ (P : MvPolynomial (Fin n) k)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_polynomialTaylor, isUnit_iff_ne_zero]
  intro h
  have hinj := algebraicIndependent_iff_injective_aeval.1 hτ
  have : (P : MvPolynomial (Fin n) k) = 0 := hinj (by rw [h, map_zero])
  exact nonZeroDivisors.coe_ne_zero P this

noncomputable def taylorAlgHom (hτ : AlgebraicIndependent k τ) :
    adjoin k (Set.range τ) →ₐ[k] MvPowerSeries (Fin n) K :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin n) k))
    (S := FractionRing (MvPolynomial (Fin n) k)) (isUnit_polynomialTaylor τ hτ)).comp
    hτ.aevalEquivField.symm.toAlgHom

lemma taylorAlgHom_gen_eq_C_add_X (hτ : AlgebraicIndependent k τ) (i : Fin n) :
    taylorAlgHom τ hτ ⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = MvPowerSeries.C (τ i) + MvPowerSeries.X i := by
  have h : hτ.aevalEquivField (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
      (MvPolynomial.X i)) =
      ⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ := by
    apply Subtype.ext
    rw [hτ.aevalEquivField_algebraMap_apply_coe]; simp
  simp only [taylorAlgHom, AlgHom.comp_apply]
  rw [← h]
  erw [AlgEquiv.symm_apply_apply]
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  simp [polynomialTaylor]

lemma taylorAlgHom_sub_C_mem_span_X (hτ : AlgebraicIndependent k τ) (x : adjoin k (Set.range τ)) :
    taylorAlgHom τ hτ x - MvPowerSeries.C (x : K) ∈
      (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries (Fin n) K)) := by
  set I : Ideal (MvPowerSeries (Fin n) K) := Ideal.span (Set.range MvPowerSeries.X)
  let φ₁ := (Ideal.Quotient.mkₐ k I).comp (taylorAlgHom τ hτ)
  let φ₂ := (Ideal.Quotient.mkₐ k I).comp
    ((IsScalarTower.toAlgHom k K (MvPowerSeries (Fin n) K)).comp (adjoin k (Set.range τ)).val)
  have h : φ₁ = φ₂ := by
    apply adjoin_algHom_ext
    rintro _ ⟨i, rfl⟩
    simp only [φ₁, φ₂, AlgHom.comp_apply, taylorAlgHom_gen_eq_C_add_X, Ideal.Quotient.mkₐ_eq_mk, map_add]
    have hX : Ideal.Quotient.mk I (MvPowerSeries.X i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    rw [hX, add_zero]
    simp [MvPowerSeries.algebraMap_apply]
  have := congrArg (fun φ => φ x) h
  simp only [φ₁, φ₂, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  rw [← Ideal.Quotient.eq]
  convert this using 2
  simp [MvPowerSeries.algebraMap_apply]

lemma constantCoeff_eq_zero_of_mem_span_X {x : MvPowerSeries (Fin n) K}
    (hx : x ∈ (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries (Fin n) K))) :
    MvPowerSeries.constantCoeff x = 0 := by
  have : (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries (Fin n) K)) ≤
      RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := K)) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp
  exact this hx

def TaylorPowerSeries (n : ℕ) (K : Type u) [Field K] : Type u := MvPowerSeries (Fin n) K

noncomputable instance instCommRingTaylorPowerSeries (n : ℕ) (K : Type u) [Field K] : CommRing (TaylorPowerSeries n K) :=
  inferInstanceAs (CommRing (MvPowerSeries (Fin n) K))

theorem exists_taylor_algHom (hτ : AlgebraicIndependent k τ)
    (hsep : ∀ g : K, IsSeparable (adjoin k (Set.range τ)) g) :
    ∃ T : K →ₐ[k] MvPowerSeries (Fin n) K,
      (∀ g, MvPowerSeries.constantCoeff (T g) = g) ∧
      (∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) := by
  classical
  set F := adjoin k (Set.range τ)
  let I : Ideal (TaylorPowerSeries n K) := Ideal.span (Set.range (fun i => (MvPowerSeries.X i : TaylorPowerSeries n K)))
  have hAC : IsAdicComplete I (TaylorPowerSeries n K) :=
    (inferInstance : IsAdicComplete (Ideal.span (Set.range MvPowerSeries.X) :
      Ideal (MvPowerSeries (Fin n) K)) (MvPowerSeries (Fin n) K))
  let alg : Algebra F (TaylorPowerSeries n K) := (show F →+* TaylorPowerSeries n K from (taylorAlgHom τ hτ).toRingHom).toAlgebra
  have : Algebra.IsSeparable F K := ⟨hsep⟩
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let f : K →ₐ[F] TaylorPowerSeries n K ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp (show K →+* TaylorPowerSeries n K from MvPowerSeries.C)
      commutes' := fun x => by
        change Ideal.Quotient.mk I (MvPowerSeries.C ((x : K))) =
          Ideal.Quotient.mk I (show TaylorPowerSeries n K from taylorAlgHom τ hτ x)
        apply Ideal.Quotient.eq.mpr
        have := taylorAlgHom_sub_C_mem_span_X τ hτ x
        rw [← neg_mem_iff, neg_sub] at this
        exact this }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := I) f
  have hgF : ∀ x : F, g (x : K) = taylorAlgHom τ hτ x := fun x => g.commutes x
  let T : K →ₐ[k] MvPowerSeries (Fin n) K :=
    { toRingHom := (g.toRingHom : K →+* MvPowerSeries (Fin n) K)
      commutes' := fun c => by
        show g (algebraMap k K c) = _
        have : algebraMap k K c = ((algebraMap k F c : F) : K) := rfl
        rw [this, hgF, AlgHom.commutes] }
  refine ⟨T, fun x => ?_, fun i => ?_⟩
  · have h1 := congrArg (fun φ => φ x) hg
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
    have h2 : g x - (show TaylorPowerSeries n K from MvPowerSeries.C x) ∈ I := Ideal.Quotient.eq.mp h1
    have h3 := constantCoeff_eq_zero_of_mem_span_X (x := (show MvPowerSeries (Fin n) K from
      g x - (show TaylorPowerSeries n K from MvPowerSeries.C x))) h2
    change MvPowerSeries.constantCoeff ((show MvPowerSeries (Fin n) K from g x) - MvPowerSeries.C x) = 0
      at h3
    simp only [map_sub, MvPowerSeries.constantCoeff_C] at h3
    exact sub_eq_zero.mp h3
  · show g ((⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : F) : K) = _
    rw [hgF, taylorAlgHom_gen_eq_C_add_X]

end Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis
