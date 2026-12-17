import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
open IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} (τ : Fin n → K)

noncomputable def polynomialInT : MvPolynomial (Fin n) k →ₐ[k] MvPowerSeries (Fin n) K :=
  MvPolynomial.aeval fun i => MvPowerSeries.C (τ i) + MvPowerSeries.X i

lemma constantCoeff_polynomial (P : MvPolynomial (Fin n) k) :
    MvPowerSeries.constantCoeff (polynomialInT τ P) = MvPolynomial.aeval (R := k) τ P := by
  have : (MvPowerSeries.constantCoeff (σ := Fin n) (R := K)).comp (polynomialInT τ).toRingHom =
      (MvPolynomial.aeval (R := k) τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [polynomialInT, MvPowerSeries.algebraMap_apply]
    · intro i; simp [polynomialInT]
  exact RingHom.congr_fun this P

lemma isUnit_polynomial (hτ : AlgebraicIndependent k τ) (P : nonZeroDivisors (MvPolynomial (Fin n) k)) :
    IsUnit (polynomialInT τ (P : MvPolynomial (Fin n) k)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_polynomial, isUnit_iff_ne_zero]
  intro h
  have hinj := algebraicIndependent_iff_injective_aeval.1 hτ
  have : (P : MvPolynomial (Fin n) k) = 0 := hinj (by rw [h, map_zero])
  exact nonZeroDivisors.coe_ne_zero P this

noncomputable def RationalFunctionField (hτ : AlgebraicIndependent k τ) :
    adjoin k (Set.range τ) →ₐ[k] MvPowerSeries (Fin n) K :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin n) k))
    (S := FractionRing (MvPolynomial (Fin n) k)) (isUnit_polynomial τ hτ)).comp
    hτ.aevalEquivField.symm.toAlgHom

lemma taylorCoeff_substitution (hτ : AlgebraicIndependent k τ) (i : Fin n) :
    RationalFunctionField τ hτ ⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = MvPowerSeries.C (τ i) + MvPowerSeries.X i := by
  have h : hτ.aevalEquivField (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
      (MvPolynomial.X i)) =
      ⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ := by
    apply Subtype.ext
    rw [hτ.aevalEquivField_algebraMap_apply_coe]; simp
  simp only [RationalFunctionField, AlgHom.comp_apply]
  rw [← h]
  erw [AlgEquiv.symm_apply_apply]
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  simp [polynomialInT]

lemma taylorCoeff_eq_sum (hτ : AlgebraicIndependent k τ) (x : adjoin k (Set.range τ)) :
    RationalFunctionField τ hτ x - MvPowerSeries.C (x : K) ∈
      (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries (Fin n) K)) := by
  set I : Ideal (MvPowerSeries (Fin n) K) := Ideal.span (Set.range MvPowerSeries.X)
  let φ₁ := (Ideal.Quotient.mkₐ k I).comp (RationalFunctionField τ hτ)
  let φ₂ := (Ideal.Quotient.mkₐ k I).comp
    ((IsScalarTower.toAlgHom k K (MvPowerSeries (Fin n) K)).comp (adjoin k (Set.range τ)).val)
  have h : φ₁ = φ₂ := by
    apply adjoin_algHom_ext
    rintro _ ⟨i, rfl⟩
    simp only [φ₁, φ₂, AlgHom.comp_apply, taylorCoeff_substitution, Ideal.Quotient.mkₐ_eq_mk, map_add]
    have hX : Ideal.Quotient.mk I (MvPowerSeries.X i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    rw [hX, add_zero]
    simp [MvPowerSeries.algebraMap_apply]
  have := congrArg (fun φ => φ x) h
  simp only [φ₁, φ₂, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  rw [← Ideal.Quotient.eq]
  convert this using 2
  simp [MvPowerSeries.algebraMap_apply]

lemma eq_const_of_mem {x : MvPowerSeries (Fin n) K}
    (hx : x ∈ (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries (Fin n) K))) :
    MvPowerSeries.constantCoeff x = 0 := by
  have : (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries (Fin n) K)) ≤
      RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := K)) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp
  exact this hx

def PowerSeriesRing (n : ℕ) (K : Type u) [Field K] : Type u := MvPowerSeries (Fin n) K

noncomputable instance instCommRingPowerSeriesRing (n : ℕ) (K : Type u) [Field K] : CommRing (PowerSeriesRing n K) :=
  inferInstanceAs (CommRing (MvPowerSeries (Fin n) K))

theorem exists_variable (hτ : AlgebraicIndependent k τ)
    (hsep : ∀ g : K, IsSeparable (adjoin k (Set.range τ)) g) :
    ∃ T : K →ₐ[k] MvPowerSeries (Fin n) K,
      (∀ g, MvPowerSeries.constantCoeff (T g) = g) ∧
      (∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) := by
  classical
  set F := adjoin k (Set.range τ)
  let I : Ideal (PowerSeriesRing n K) := Ideal.span (Set.range (fun i => (MvPowerSeries.X i : PowerSeriesRing n K)))
  have hAC : IsAdicComplete I (PowerSeriesRing n K) :=
    (inferInstance : IsAdicComplete (Ideal.span (Set.range MvPowerSeries.X) :
      Ideal (MvPowerSeries (Fin n) K)) (MvPowerSeries (Fin n) K))
  let alg : Algebra F (PowerSeriesRing n K) := (show F →+* PowerSeriesRing n K from (RationalFunctionField τ hτ).toRingHom).toAlgebra
  have : Algebra.IsSeparable F K := ⟨hsep⟩
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let f : K →ₐ[F] PowerSeriesRing n K ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp (show K →+* PowerSeriesRing n K from MvPowerSeries.C)
      commutes' := fun x => by
        change Ideal.Quotient.mk I (MvPowerSeries.C ((x : K))) =
          Ideal.Quotient.mk I (show PowerSeriesRing n K from RationalFunctionField τ hτ x)
        apply Ideal.Quotient.eq.mpr
        have := taylorCoeff_eq_sum τ hτ x
        rw [← neg_mem_iff, neg_sub] at this
        exact this }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := I) f
  have hgF : ∀ x : F, g (x : K) = RationalFunctionField τ hτ x := fun x => g.commutes x
  let T : K →ₐ[k] MvPowerSeries (Fin n) K :=
    { toRingHom := (g.toRingHom : K →+* MvPowerSeries (Fin n) K)
      commutes' := fun c => by
        show g (algebraMap k K c) = _
        have : algebraMap k K c = ((algebraMap k F c : F) : K) := rfl
        rw [this, hgF, AlgHom.commutes] }
  refine ⟨T, fun x => ?_, fun i => ?_⟩
  · have h1 := congrArg (fun φ => φ x) hg
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
    have h2 : g x - (show PowerSeriesRing n K from MvPowerSeries.C x) ∈ I := Ideal.Quotient.eq.mp h1
    have h3 := eq_const_of_mem (x := (show MvPowerSeries (Fin n) K from
      g x - (show PowerSeriesRing n K from MvPowerSeries.C x))) h2
    change MvPowerSeries.constantCoeff ((show MvPowerSeries (Fin n) K from g x) - MvPowerSeries.C x) = 0
      at h3
    simp only [map_sub, MvPowerSeries.constantCoeff_C] at h3
    exact sub_eq_zero.mp h3
  · show g ((⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : F) : K) = _
    rw [hgF, taylorCoeff_substitution]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds
