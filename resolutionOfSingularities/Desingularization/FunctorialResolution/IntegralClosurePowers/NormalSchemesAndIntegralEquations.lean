import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralOverIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem isIntegral_of_monic_equation {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) (m : ℕ)
    (b : ℕ → R) (h : x ^ m + ∑ i ∈ Finset.range m, algebraMap R S (b (m - i)) * x ^ i = 0) :
    IsIntegral R x := by
  refine ⟨X ^ m + ∑ i ∈ Finset.range m, C (b (m - i)) * X ^ i, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun i hi =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
        (by first | exact WithBot.coe_lt_coe.2 (Finset.mem_range.mp hi) | exact Nat.cast_lt.2 (Finset.mem_range.mp hi) | simpa using Finset.mem_range.mp hi)
  · simpa [Polynomial.eval₂_finsetSum] using h

theorem pow_dvd_of_integral_equation_of_locally_normal {C : Type u} [CommRing C]
    (hloc : ∀ (m : Ideal C) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m))
    (α : C) (hα : α ∈ nonZeroDivisors C) (c : C) (n m : ℕ) (b : ℕ → C)
    (h : c ^ m + ∑ i ∈ Finset.range m, b (m - i) * α ^ (n * (m - i)) * c ^ i = 0) :
    ∃ y, α ^ n * y = c := by
  classical
  have ha : α ^ n ∈ nonZeroDivisors C := pow_mem hα n
  let J : Ideal C :=
    { carrier := {t | ∃ z, α ^ n * z = t * c}
      add_mem' := by
        rintro s t ⟨z, hz⟩ ⟨w, hw⟩
        exact ⟨z + w, by rw [mul_add, hz, hw, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r t ⟨z, hz⟩
        exact ⟨r * z, by rw [smul_eq_mul, mul_left_comm, hz, mul_assoc]⟩ }
  have key : ∀ M : Ideal C, M.IsMaximal → ∃ t ∈ J, t ∉ M := by
    intro M hM
    obtain ⟨hdom, hic⟩ := hloc M
    let L := Localization.AtPrime M
    let K := FractionRing L
    let φ : C →+* K := (algebraMap L K).comp (algebraMap C L)
    have hinj : Function.Injective (algebraMap L K) := IsFractionRing.injective L K
    have haL : algebraMap C L (α ^ n) ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl L (α ^ n)).mp h0
      have ht0 : (t : C) = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff ha).mp ht
      exact t.2 (ht0 ▸ M.zero_mem)
    obtain ⟨A, hAdef⟩ : ∃ A : K, A = φ α ^ n := ⟨_, rfl⟩
    have hA : A ≠ 0 := by
      intro h0
      apply haL
      apply hinj
      rw [map_zero, ← h0, hAdef, map_pow, map_pow]
      rfl
    obtain ⟨x, hx⟩ : ∃ x : K, x = φ c / A := ⟨_, rfl⟩
    have hAx : A * x = φ c := by rw [hx, mul_div_cancel₀ _ hA]
    have hφ := congrArg φ h
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at hφ
    have hxint : IsIntegral L x := by
      apply isIntegral_of_monic_equation x m (fun j => algebraMap C L (b j))
      apply mul_left_cancel₀ (pow_ne_zero m hA)
      rw [mul_zero, ← hφ, mul_add, Finset.mul_sum, ← mul_pow, hAx]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := (Finset.mem_range.mp hi).le
      have e1 : A ^ m = A ^ (m - i) * A ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      have e2 : φ α ^ (n * (m - i)) = A ^ (m - i) := by rw [pow_mul, hAdef]
      rw [e1, e2, ← hAx]
      show A ^ (m - i) * A ^ i * (φ (b (m - i)) * x ^ i) = φ (b (m - i)) * A ^ (m - i) * (A * x) ^ i
      ring
    obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := L) (K := K)).mp hxint
    have hcz : algebraMap C L c = algebraMap C L (α ^ n) * z := by
      apply hinj
      rw [map_mul, hz]
      show φ c = _
      rw [← hAx, hAdef, map_pow, map_pow]
      rfl
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl z
    have hcs : algebraMap C L (c * s) = algebraMap C L (α ^ n * y) := by
      rw [map_mul, hcz, mul_assoc, IsLocalization.mk'_spec, map_mul]
    obtain ⟨t, ht⟩ := IsLocalization.exists_of_eq (M := M.primeCompl) hcs
    refine ⟨t * s, ⟨t * y, ?_⟩, M.primeCompl.mul_mem t.2 s.2⟩
    linear_combination -ht
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨t, htJ, htM⟩ := key M hM
    exact htM (hJM htJ)
  have h1 : (1 : C) ∈ J := hJ ▸ Submodule.mem_top
  obtain ⟨z, hz⟩ := h1
  exact ⟨z, by rw [hz, one_mul]⟩

theorem isNormal_localization_maximal_sections {X : Scheme.{u}} (hX : Desingularization.FunctorialResolution.Ingredients.IsNormalScheme X) {V : X.Opens} (hV : IsAffineOpen V) :
    ∀ (m : Ideal Γ(X, V)) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m) := by
  intro m hm
  let y : PrimeSpectrum Γ(X, V) := ⟨m, hm.isPrime⟩
  have hy : hV.fromSpec y ∈ V := by
    have h1 : hV.fromSpec y ∈ Set.range hV.fromSpec := ⟨y, rfl⟩
    rwa [hV.range_fromSpec] at h1
  letI : Algebra Γ(X, V) (X.presheaf.stalk (hV.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hV.fromSpec y, hy⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec y)) m :=
    hV.isLocalization_stalk' y hy
  obtain ⟨hd, hi⟩ := hX (hV.fromSpec y)
  let e : Localization.AtPrime m ≃+* X.presheaf.stalk (hV.fromSpec y) :=
    (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) _).toRingEquiv
  exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm⟩

theorem isReduced_of_isNormalScheme {X : Scheme.{u}} (hX : Desingularization.FunctorialResolution.Ingredients.IsNormalScheme X) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    haveI := (hX x).1
    infer_instance
  exact isReduced_of_isReduced_stalk X

end Desingularization.FunctorialResolution.IntegralClosurePowers
