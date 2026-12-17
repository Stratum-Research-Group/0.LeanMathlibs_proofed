import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.ProductIsVariety
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

noncomputable def polynomialEquiv (i : K →ₐ[k] L) (R : Subalgebra k K) {v : L} (hv : Transcendental i.fieldRange v) :
    Polynomial R ≃+* adjoinElement i R v :=
  (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingEquiv.trans
    (Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.mvPolynomialEquivAdjoinVars i R (fun _ : Fin 1 => v) (algebraicIndependent_unique_type_iff.2 hv))

theorem polynomialEquiv_C (i : K →ₐ[k] L) (R : Subalgebra k K) {v : L} (hv : Transcendental i.fieldRange v) (a : R) :
    ((polynomialEquiv i R hv (Polynomial.C a) : adjoinElement i R v) : L) = i a := by
  rw [polynomialEquiv]
  simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
  have hC : (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm (Polynomial.C a) = MvPolynomial.C a :=
    (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.commutes a
  rw [hC, Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.coe_mvPolynomialEquivAdjoinVars_apply]
  simp [Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.evalVars]

theorem isUnitIn_map_iff_of_over (i : K →ₐ[k] L) {R' : Subalgebra k L} {R : Subalgebra k K} (ho : LiesOver i R' R) {a : K}
    (ha : a ∈ R) : _root_.Desingularization.LogRegularModels.IsUnitIn R' (i a) ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  constructor
  · intro h
    by_contra hn
    have hmem : i a ∈ _root_.Desingularization.LogRegularModels.nonUnits (R.map i) :=
      ⟨Subalgebra.mem_map.2 ⟨a, ha, rfl⟩, fun hu => hn ((isUnitIn_map_iff i).1 hu)⟩
    exact (ho.2 hmem).2 h
  · intro h
    have hu := (isUnitIn_map_iff i).2 h
    exact ⟨ho.1 hu.1, hu.2.1, ho.1 hu.2.2⟩

private lemma isUnit_subtype_iff_isUnitIn {R : Subalgebra k K} {a : K} (ha : a ∈ R) :
    IsUnit (⟨a, ha⟩ : R) ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hua : ((u : R) : K) = a := by rw [hu]
    rw [hua] at h1
    have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨ha, ha0, ?_⟩
    have : a⁻¹ = ((u⁻¹ : Rˣ) : R) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ ha0, mul_comm, h1]
    rw [this]; exact Subtype.prop _
  · rintro ⟨-, ha0, hinv⟩
    exact ⟨⟨⟨a, ha⟩, ⟨a⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0), Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩

theorem isRegularLocalRing_of_over (i : K →ₐ[k] L) {R : Subalgebra k K} [IsRegularLocalRing R] {v : L}
    (hv : Transcendental i.fieldRange v) {R' : Subalgebra k L} (h : R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i R v)) (ho : LiesOver i R' R) :
    IsRegularLocalRing R' := by
  set A := adjoinElement i R v with hA
  have hle : A ≤ R' := by
    obtain ⟨p, -, rfl⟩ := h
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra A R' := (Subalgebra.inclusion hle).toAlgebra
  obtain ⟨p, hp, hpu, -, hloc⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isLocalizationAtPrime_of_mem_spec hle h
  let e : Polynomial R ≃+* A := polynomialEquiv i R hv
  let q : Ideal (Polynomial R) := p.comap (e : Polynomial R →+* A)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : Ideal.comap Polynomial.C q = IsLocalRing.maximalIdeal R := by
    ext ⟨a, ha⟩
    rw [Ideal.mem_comap, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_subtype_iff_isUnitIn ha, ← isUnitIn_map_iff_of_over i ho ha]
    rw [hpu]
    have : ((e (Polynomial.C ⟨a, ha⟩) : A) : L) = i a := polynomialEquiv_C i R hv ⟨a, ha⟩
    simp only [RingHom.coe_coe]
    rw [this]
  have := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal R q hq
  have hmap : Submonoid.map (e : Polynomial R →+* A) q.primeCompl = p.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      refine ⟨e.symm x, ?_, ?_⟩
      · show (e : Polynomial R →+* A) (e.symm x) ∉ p
        simpa only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, Ideal.mem_primeCompl_iff] using hx
      · exact e.apply_symm_apply x
  let f : Localization.AtPrime q ≃+* R' :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime q) R' e hmap
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q) f

theorem regular_product (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hR : IsRegularSpace Y) : IsRegularSpace (productWithProjectiveLine F.embedding F.gradingElement Y) := by
  intro R' hR'
  obtain ⟨R, hRY, hspec, ho⟩ := hR'
  have := hR R hRY
  rcases hspec with hs | hs
  · rw [← adjoinElement_eq_adjoin] at hs
    exact isRegularLocalRing_of_over F.embedding F.transcendental hs ho
  · rw [← adjoinElement_eq_adjoin] at hs
    exact isRegularLocalRing_of_over F.embedding (transcendental_inv F) hs ho

end
end Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
