import Desingularization.SemistableReduction.ImmediateRadicialExtensions.StrictDenominatorSubalgebra
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K) (ρ : ℝ≥0)

include hc in
theorem essFiniteType_strictDenominatorSubalgebra (hFG : A.FG) : Algebra.EssFiniteType k (strictDenominatorSubalgebra (v := v) θ A ρ) := by
  have hle : A ≤ strictDenominatorSubalgebra (v := v) θ A ρ := fun a ha => mem_strictDenominatorSubalgebra_of_mem ha
  letI : Algebra A (strictDenominatorSubalgebra (v := v) θ A ρ) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower k A (strictDenominatorSubalgebra (v := v) θ A ρ) :=
    IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext rfl)
  let U : Submonoid A :=
    { carrier := {h | ConstantCoeffStrictlyDominates v ρ (θ (h : K))}
      mul_mem' := fun {a b} ha hb => by
        show ConstantCoeffStrictlyDominates v ρ (θ ((a : K) * b))
        rw [map_mul]
        exact constantCoeffStrictlyDominates_mul ha hb
      one_mem' := by
        show ConstantCoeffStrictlyDominates v ρ (θ ((1 : A) : K))
        rw [OneMemClass.coe_one, map_one]
        exact constantCoeffStrictlyDominates_one ρ }
  haveI : IsLocalization U (strictDenominatorSubalgebra (v := v) θ A ρ) := by
    refine (isLocalization_iff_isLocalizationMap _ _).2
      ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · refine isUnit_iff_exists_inv.2 ⟨⟨((y : A) : K)⁻¹, inv_mem_strictDenominatorSubalgebra (y : A).2 y.2⟩, ?_⟩
      apply Subtype.ext
      show ((y : A) : K) * ((y : A) : K)⁻¹ = 1
      exact mul_inv_cancel₀ (ne_zero_of_constantCoeffStrictlyDominates hc y.2)
    · obtain ⟨a, ha, h, hh, hs, hz⟩ := z.2
      refine ⟨(⟨a, ha⟩, ⟨⟨h, hh⟩, hs⟩), Subtype.ext ?_⟩
      show (z : K) * h = a
      rw [hz, div_mul_cancel₀ _ (ne_zero_of_constantCoeffStrictlyDominates hc hs)]
    · refine ⟨1, ?_⟩
      have h' : ((x : A) : K) = ((y : A) : K) :=
        congrArg (fun z : strictDenominatorSubalgebra (v := v) θ A ρ => (z : K)) h
      have hxy : x = y := Subtype.ext h'
      rw [hxy]
  haveI : Algebra.EssFiniteType A (strictDenominatorSubalgebra (v := v) θ A ρ) :=
    Algebra.EssFiniteType.of_isLocalization (S := strictDenominatorSubalgebra (v := v) θ A ρ) U
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hFG
  exact Algebra.EssFiniteType.comp k A (strictDenominatorSubalgebra (v := v) θ A ρ)

theorem exists_eq_div_strictDenominatorSubalgebra (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) :
    ∀ g : K, ∃ a ∈ strictDenominatorSubalgebra (v := v) θ A ρ, ∃ h ∈ strictDenominatorSubalgebra (v := v) θ A ρ, g = a / h := by
  intro g
  obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
  exact ⟨a, mem_strictDenominatorSubalgebra_of_mem ha, h, mem_strictDenominatorSubalgebra_of_mem hh, rfl⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem taylorPartialDeriv_one (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) : taylorPartialDeriv T j 1 = 0 := by
  have h := taylorPartialDeriv_mul hTc j 1 1
  simp only [mul_one, one_mul] at h
  have h2 : taylorPartialDeriv T j 1 + taylorPartialDeriv T j 1 = taylorPartialDeriv T j 1 + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h2

theorem taylorPartialDeriv_algebraMap (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (c : k) :
    taylorPartialDeriv T j (algebraMap k K c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, taylorPartialDeriv_one hTc, smul_zero]

theorem taylorPartialDeriv_inv (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) {h : K} (hh : h ≠ 0) :
    taylorPartialDeriv T j h⁻¹ = -(h⁻¹ * h⁻¹ * taylorPartialDeriv T j h) := by
  have h1 := taylorPartialDeriv_mul hTc j h h⁻¹
  rw [mul_inv_cancel₀ hh, taylorPartialDeriv_one hTc] at h1
  have h2 : h * taylorPartialDeriv T j h⁻¹ = -(taylorPartialDeriv T j h * h⁻¹) := by
    rw [eq_neg_iff_add_eq_zero]
    exact h1.symm
  calc taylorPartialDeriv T j h⁻¹ = h⁻¹ * (h * taylorPartialDeriv T j h⁻¹) := by field_simp
    _ = -(h⁻¹ * h⁻¹ * taylorPartialDeriv T j h) := by rw [h2]; ring

theorem taylorPartialDeriv_mem_strictDenominatorSubalgebra (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (A : Subalgebra k K) (ρ : ℝ≥0)
    (G : Finset K) (hG : Algebra.adjoin k (G : Set K) = A)
    (hgen : ∀ s ∈ G, ∀ j, taylorPartialDeriv T j s ∈ strictDenominatorSubalgebra (v := v) θ A ρ) :
    ∀ g ∈ strictDenominatorSubalgebra (v := v) θ A ρ, ∀ j, taylorPartialDeriv T j g ∈ strictDenominatorSubalgebra (v := v) θ A ρ := by
  have hA : ∀ a ∈ A, ∀ j, taylorPartialDeriv T j a ∈ strictDenominatorSubalgebra (v := v) θ A ρ := by
    intro a ha j
    rw [← hG] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx j
    | algebraMap c => rw [taylorPartialDeriv_algebraMap hTc]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y hx' hy' hx hy =>
      rw [taylorPartialDeriv_mul hTc]
      rw [hG] at hx' hy'
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (mem_strictDenominatorSubalgebra_of_mem hx') hy)
        (Subalgebra.mul_mem _ hx (mem_strictDenominatorSubalgebra_of_mem hy'))
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩ j
  have hh0 := ne_zero_of_constantCoeffStrictlyDominates hc hs
  rw [div_eq_mul_inv, taylorPartialDeriv_mul hTc, taylorPartialDeriv_inv hTc j hh0]
  have hi := inv_mem_strictDenominatorSubalgebra (v := v) (θ := θ) hh hs
  exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (mem_strictDenominatorSubalgebra_of_mem ha)
    (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hi hi) (hA h hh j))))
    (Subalgebra.mul_mem _ (hA a ha j) hi)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
