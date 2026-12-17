import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
open AlgebraicGeometry CategoryTheory Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegral_of_equation {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) (m : ℕ)
    (b : ℕ → R) (h : x ^ m + ∑ i ∈ Finset.range m, algebraMap R S (b (m - i)) * x ^ i = 0) :
    IsIntegral R x := by
  refine ⟨X ^ m + ∑ i ∈ Finset.range m, C (b (m - i)) * X ^ i, ?_, ?_⟩
  · apply monic_X_pow_add
    rw [← Fin.sum_univ_eq_sum_range (fun i => C (b (m - i)) * (X : R[X]) ^ i)]
    exact degree_sum_fin_lt (fun i : Fin m => b (m - i))
  · simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.dvd_of_integral_equation_of_normal {C : Type u} [CommRing C]
    (hloc : ∀ (m : Ideal C) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m))
    (α : C) (hα : α ∈ nonZeroDivisors C) (c : C) (n m : ℕ) (b : ℕ → C)
    (h : c ^ m + ∑ i ∈ Finset.range m, b (m - i) * α ^ (n * (m - i)) * c ^ i = 0) :
    ∃ y, α ^ n * y = c := by
  by_contra hne
  set Q : Ideal C := (Ideal.span {α ^ n}).colon ({c} : Set C) with hQ
  have hQtop : Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : C) ∈ Q := htop ▸ Submodule.mem_top
    rw [hQ, Submodule.mem_colon_singleton, smul_eq_mul, one_mul, Ideal.mem_span_singleton'] at h1
    obtain ⟨y, hy⟩ := h1
    exact hne ⟨y, by rw [mul_comm]; exact hy⟩
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQtop
  obtain ⟨hdom, hic⟩ := hloc M
  set L := Localization.AtPrime M
  set F := FractionRing L
  have hαL : algebraMap C L α ∈ nonZeroDivisors L :=
    IsLocalization.map_nonZeroDivisors_le M.primeCompl L ⟨α, hα, rfl⟩
  have hαn : algebraMap C L (α ^ n) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (nonZeroDivisors.ne_zero hαL)
  have hαF : algebraMap L F (algebraMap C L (α ^ n)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective L F)).mpr hαn
  set x : F := algebraMap L F (algebraMap C L c) / algebraMap L F (algebraMap C L (α ^ n)) with hx
  have hxe : x * algebraMap L F (algebraMap C L (α ^ n)) = algebraMap L F (algebraMap C L c) := by
    rw [hx]; exact div_mul_cancel₀ _ hαF
  have hint : IsIntegral L x := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegral_of_equation x m (fun i => algebraMap C L (b i)) ?_
    have key := congrArg (fun t => algebraMap L F (algebraMap C L t)) h
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at key
    set A := algebraMap L F (algebraMap C L α) with hA
    have hA0 : A ^ n ≠ 0 := by
      have := hαF; rw [map_pow, map_pow] at this; exact this
    have hc : algebraMap L F (algebraMap C L c) = x * A ^ n := by
      rw [← hxe, map_pow, map_pow]
    rw [hc] at key
    have e : ∀ i ∈ Finset.range m, algebraMap L F (algebraMap C L (b (m - i))) *
        A ^ (n * (m - i)) * (x * A ^ n) ^ i =
        (algebraMap L F (algebraMap C L (b (m - i))) * x ^ i) * (A ^ n) ^ m := by
      intro i hi
      have hi' : i ≤ m := (Finset.mem_range.mp hi).le
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have : n * m = n * (m - i) + n * i := by rw [← mul_add, Nat.sub_add_cancel hi']
      rw [this, pow_add]; ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, mul_pow, ← add_mul] at key
    have := (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ hA0)
    simpa [IsScalarTower.algebraMap_apply C L F] using this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hzL : z * algebraMap C L (α ^ n) = algebraMap C L c := by
    apply IsFractionRing.injective L F
    rw [map_mul, hz, hxe]
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M.primeCompl z
  have h2 : algebraMap C L (r * α ^ n) = algebraMap C L (s * c) := by
    rw [map_mul, map_mul, ← hrs, ← hzL]; ring
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists M.primeCompl L).mp h2
  have hmem : (t : C) * s ∈ Q := by
    rw [hQ, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton']
    exact ⟨t * r, by linear_combination ht⟩
  have hnot : (t : C) * s ∉ M := M.primeCompl.mul_mem t.2 s.2
  exact hnot (hQM hmem)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegrallyClosed_localization_sections_of_isNormalScheme {X : Scheme.{u}} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) {V : X.Opens} (hV : IsAffineOpen V) :
    ∀ (m : Ideal Γ(X, V)) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m) := by
  intro m hm
  let y : PrimeSpectrum Γ(X, V) := ⟨m, hm.isPrime⟩
  have hy : hV.fromSpec y ∈ V := by
    rw [← SetLike.mem_coe, ← hV.range_fromSpec]; exact ⟨y, rfl⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hV.fromSpec y, hy⟩
  have hloc : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  let e : Localization.AtPrime m ≃+* X.presheaf.stalk (hV.fromSpec y) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime m) _).toRingEquiv
  obtain ⟨h1, h2⟩ := hX (hV.fromSpec y)
  exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme {X : Scheme.{u}} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (hX x).1; infer_instance
  exact isReduced_of_isReduced_stalk X

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
