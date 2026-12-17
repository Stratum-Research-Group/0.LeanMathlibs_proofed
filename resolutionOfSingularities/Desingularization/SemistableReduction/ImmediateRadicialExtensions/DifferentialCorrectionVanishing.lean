import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DifferentialCorrection
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K} {τ : Fin n → K}

theorem isLocalization_nonZeroDivisors_of_forall_eq_div (B : Subalgebra k K) (hfrac : ∀ g : K, ∃ a ∈ B, ∃ h ∈ B, g = a / h) :
    IsLocalization (nonZeroDivisors B) K := by
  refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · have hy : (y : B) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    have : ((y : B) : K) ≠ 0 := fun h0 => hy (Subtype.ext h0)
    exact isUnit_iff_ne_zero.2 this
  · obtain ⟨a, ha, h, hh, rfl⟩ := hfrac z
    by_cases h0 : h = 0
    · refine ⟨(0, 1), ?_⟩; simp [h0]
    · have hne : (⟨h, hh⟩ : B) ∈ nonZeroDivisors B :=
        mem_nonZeroDivisors_of_ne_zero (fun h1 => h0 (congrArg Subtype.val h1))
      refine ⟨(⟨a, ha⟩, ⟨⟨h, hh⟩, hne⟩), ?_⟩
      show a / h * h = a
      rw [div_mul_cancel₀ _ h0]
  · refine ⟨1, ?_⟩
    have : x = y := Subtype.ext h
    rw [this]

theorem exists_smul_differentialCorrection_eq_zero (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (B : Subalgebra k K) (hfrac : ∀ g : K, ∃ a ∈ B, ∃ h ∈ B, g = a / h)
    (hτB : ∀ j, τ j ∈ B) (x : B) (hx : ∀ j, taylorPartialDeriv T j x ∈ B) :
    ∃ m : B, m ≠ 0 ∧ m • differentialCorrection (T := T) B hτB x hx = 0 := by
  haveI := isLocalization_nonZeroDivisors_of_forall_eq_div B hfrac
  haveI := KaehlerDifferential.isLocalizedModule_map k B K (nonZeroDivisors B)
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors B)
    (f := KaehlerDifferential.map k k B K) (x₁ := differentialCorrection (T := T) B hτB x hx) (x₂ := 0)
    (by rw [map_differentialCorrection_field_eq_zero hTc hτ hsep, map_zero])
  refine ⟨c, nonZeroDivisors.coe_ne_zero c, ?_⟩
  rw [smul_zero] at hc
  exact hc

theorem differentialCorrection_inclusion_eq_zero_of_smul (B C : Subalgebra k K) (hBC : B ≤ C) (hτB : ∀ j, τ j ∈ B) (x : B)
    (hx : ∀ j, taylorPartialDeriv T j x ∈ B) (m : B) (hm : m • differentialCorrection (T := T) B hτB x hx = 0)
    (hmC : ((m : K))⁻¹ ∈ C) (hm0 : (m : K) ≠ 0) :
    differentialCorrection (T := T) C (fun j => hBC (hτB j)) (Subalgebra.inclusion hBC x) (fun j => hBC (hx j)) = 0 := by
  letI : Algebra B C := (Subalgebra.inclusion hBC).toAlgebra
  haveI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 := congrArg (KaehlerDifferential.map k k B C) hm
  rw [LinearMap.map_smul, map_zero, map_differentialCorrection_of_le] at h1
  have hu : IsUnit (Subalgebra.inclusion hBC m) :=
    isUnit_iff_exists_inv.2 ⟨⟨(m : K)⁻¹, hmC⟩, Subtype.ext (mul_inv_cancel₀ hm0)⟩
  rw [← algebraMap_smul C m] at h1
  exact (hu.smul_eq_zero).1 h1

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K} {τ : Fin n → K}

theorem differentialCorrection_eq_zero_of_generators (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (C : Subalgebra k K)
    (hτC : ∀ j, τ j ∈ C) (hdC : ∀ c ∈ C, ∀ j, taylorPartialDeriv T j c ∈ C) (A : Subalgebra k K) (hAC : A ≤ C)
    (G : Finset K) (hG : Algebra.adjoin k (G : Set K) = A)
    (hquot : ∀ c ∈ C, ∃ a ∈ A, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ C ∧ c = a * h⁻¹)
    (hgen : ∀ s (hs : s ∈ G), differentialCorrection (T := T) C hτC ⟨s, hAC (hG ▸ Algebra.subset_adjoin hs)⟩
      (fun j => hdC s (hAC (hG ▸ Algebra.subset_adjoin hs)) j) = 0)
    (x : C) : differentialCorrection (T := T) C hτC x (fun j => hdC x x.2 j) = 0 := by
  let dC : Fin n → C → C := fun j c => ⟨taylorPartialDeriv T j c, hdC c c.2 j⟩
  let L : C →ₗ[k] Ω[C⁄k] :=
    { toFun := fun c => KaehlerDifferential.D k C c -
        ∑ j, dC j c • KaehlerDifferential.D k C ⟨τ j, hτC j⟩
      map_add' := fun a b => by
        have : ∀ j, dC j (a + b) = dC j a + dC j b := fun j => Subtype.ext (by simp [dC])
        simp only [map_add, this, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c a => by
        have : ∀ j, dC j (c • a) = c • dC j a := fun j => Subtype.ext (by simp [dC])
        simp only [Derivation.map_smul, this, RingHom.id_apply, smul_sub, Finset.smul_sum,
          smul_assoc] }
  have hL : ∀ c, L c = differentialCorrection (T := T) C hτC c (fun j => hdC c c.2 j) := fun c => rfl
  let δ : Derivation k C Ω[C⁄k] := Derivation.mk' L (fun a b => by
    have : ∀ j, dC j (a * b) = a * dC j b + b * dC j a := fun j => Subtype.ext (by
      show taylorPartialDeriv T j ((a : K) * b) = (a : K) * taylorPartialDeriv T j b + (b : K) * taylorPartialDeriv T j a
      rw [taylorPartialDeriv_mul hTc]; ring)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, this, add_smul,
      Finset.sum_add_distrib, smul_sub, Finset.smul_sum, mul_smul]
    abel)
  have hδ : ∀ c, δ c = differentialCorrection (T := T) C hτC c (fun j => hdC c c.2 j) := fun c => rfl
  have hA : ∀ a (ha : a ∈ A), δ ⟨a, hAC ha⟩ = 0 := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin k (G : Set K) := hG ▸ ha
    induction ha' using Algebra.adjoin_induction with
    | mem s hs => rw [hδ]; exact hgen s hs
    | algebraMap c =>
      have : (⟨algebraMap k K c, hAC (hG ▸ Subalgebra.algebraMap_mem _ c)⟩ : C) = algebraMap k C c :=
        rfl
      rw [this, δ.map_algebraMap]
    | add x y hx' hy' hx hy =>
      have : (⟨x + y, hAC (hG ▸ Subalgebra.add_mem _ hx' hy')⟩ : C) =
          ⟨x, hAC (hG ▸ hx')⟩ + ⟨y, hAC (hG ▸ hy')⟩ := rfl
      rw [this, map_add, hx (hG ▸ hx'), hy (hG ▸ hy'), add_zero]
    | mul x y hx' hy' hx hy =>
      have : (⟨x * y, hAC (hG ▸ Subalgebra.mul_mem _ hx' hy')⟩ : C) =
          ⟨x, hAC (hG ▸ hx')⟩ * ⟨y, hAC (hG ▸ hy')⟩ := rfl
      rw [this, Derivation.leibniz, hx (hG ▸ hx'), hy (hG ▸ hy'), smul_zero, smul_zero, add_zero]
  obtain ⟨a, ha, h, hh, h0, hhi, hx⟩ := hquot x x.2
  have hxa : (⟨a, hAC ha⟩ : C) = x * ⟨h, hAC hh⟩ :=
    Subtype.ext (by show a = (x : K) * h; rw [hx, mul_assoc, inv_mul_cancel₀ h0, mul_one])
  have e := hA a ha
  rw [hxa, Derivation.leibniz, hA h hh, smul_zero, zero_add] at e
  have hu : IsUnit (⟨h, hAC hh⟩ : C) :=
    isUnit_iff_exists_inv.2 ⟨⟨h⁻¹, hhi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  rw [← hδ]
  exact hu.smul_eq_zero.1 e

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
