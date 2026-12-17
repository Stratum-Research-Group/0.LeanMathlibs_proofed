import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictedRows
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem span_pow_succ_le_span {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) (n : ℕ) :
    ((Submodule.span R I) ^ (n + 1) : Submodule R K) ≤ Submodule.span R I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.mul_le]
    intro s hs t ht
    have hsR : s ∈ R := spanIn_subset_of_subset hI hs
    exact mul_mem_spanIn hsR ht

theorem mem_radicalIn_of_mem_integralClosureIdeal {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) {f : K} (hf : f ∈ R) (h : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) :
    f ∈ radicalIn R I := by
  obtain ⟨n, c, hn, hc, he⟩ := h
  refine ⟨hf, n, ?_⟩
  have : f ^ n = - ∑ i ∈ Finset.range n, c (n - i) * f ^ i := by
    rw [eq_neg_iff_add_eq_zero]; exact he
  rw [this]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : n - i = (n - i - 1) + 1 := by have := Finset.mem_range.mp hi; omega
  have hci : c (n - i) ∈ spanIn R I := by
    have := hc (n - i)
    rw [show (Submodule.span R I) ^ (n - i) = (Submodule.span R I) ^ ((n - i - 1) + 1) by
      rw [← hi']] at this
    exact span_pow_succ_le_span hI _ this
  rw [mul_comm]
  exact mul_mem_spanIn (R.pow_mem hf _) hci

theorem preserves_of_forall_eq {σ : Type} {τ τ' : K → MvPowerSeries σ K} (h : ∀ f, τ f = τ' f) {S : Set K}
    (hk : Preserves τ' S) :
    Preserves τ S := fun f hf => by rw [h]; exact hk f hf

def logCoordOfRadEq {R : Subalgebra k K} {S S' : Set K} (C' : LogCoordinates R S) (h : radicalIn R S = radicalIn R S') : LogCoordinates R S' where
  r := C'.r
  c := C'.c
  d := C'.d
  e := C'.e
  Q := C'.Q
  y := C'.y
  W := C'.W
  fg := C'.fg
  sat := C'.sat
  gen := C'.gen
  maxl := C'.maxl
  res := C'.res
  dim := C'.dim
  bdry := by obtain ⟨a₀, h1, h2, h3⟩ := C'.bdry; exact ⟨a₀, h1, h2, h ▸ h3⟩

theorem baseUnits_mem_monomials (hRegularParameterProperties : RegularParameterProperties k) {R : Subalgebra k K} {π : IdealSheaf k K} (C' : LogCoordinates R (π R)) (hE : IsEssentiallyFiniteType R)
    (hS : IsSimpleNormalCrossings C')
    (hπR : π R ⊆ R) (j : Fin C'.r) : (C'.e j : K) ∈ monomials π R := by
  classical
  obtain ⟨hmem, -, -, -, hrad⟩ := hRegularParameterProperties.mem C' hE hS
  refine ⟨(hmem j).1, (C'.e j).ne_zero, ?_⟩
  have h1 : π R ⊆ radicalIn R {∏ i, (C'.e i : K)} := by rw [← hrad]; exact subset_radicalIn hπR
  refine h1.trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact radicalIn_singleton_mul_subset (R.prod_mem fun i _ => (hmem i).1)
end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem not_isUnitIn_of_not_isUnitIn_monomial (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hCB : TransverseCutProperties k)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (π₀ φ : IdealSheaf k K) (hπ : IsCoherentIdeal X π₀) (hφ : IsCoherentIdeal X φ)
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) {r c : ℕ}
    (hcut : ∀ R ∈ X, R ≤ ξ → (1 : K) ∈ φ R → IsCutOutByBoundary π₀ ξ R r c)
    {R : Subalgebra k K} (hRX : R ∈ X) {g e : K} (hg : g ∈ φ R) (he : e ∈ monomials π₀ R) :
    IsUnitIn ξ e → ∀ ξ' ∈ spec R, ξ' ≤ ξ → ¬ IsUnitIn ξ' e → ¬ IsUnitIn ξ' g := by
  intro heu ξ' hξ' hle hne hgu
  have h' := (hVar.gen hX hRX).mp hξ'
  have hφ1 : (1 : K) ∈ φ ξ' := by
    rw [hIdealSheafProperties.gen hX hφ hRX h'.1 h'.2]
    exact one_mem_spanIn_of_isUnitIn (mem_spanIn_of_mem ξ' hg) hgu
  have hC := hCB π₀ ξ ξ' ρ r c (isEssentiallyFiniteType_of_mem hVar hX h'.1) ((hVar.gen hX h'.1).mpr ⟨hξ, hle⟩) hρ
    (hcut ξ' h'.1 hle hφ1)
  have hπ₁ : π₀ ξ' ⊆ radicalIn ξ' {e} := by
    rw [hIdealSheafProperties.gen hX hπ hRX h'.1 h'.2]
    exact spanIn_subset_radicalIn ((he.2.2).trans (radicalIn_mono_subalgebra h'.2 _))
  have hm1 : e ∈ monomials π₀ ξ' := ⟨h'.2 he.1, he.2.1, hπ₁⟩
  have hm2 : (1 : K) ∈ monomials π₀ ξ' :=
    ⟨ξ'.one_mem, one_ne_zero, by rw [radicalIn_singleton_one]; exact fun x hx => (hπ₁ hx).1⟩
  have := hC.2.2.2.2.1 _ hm1 _ hm2 (by rw [div_one]; exact heu)
  rw [div_one] at this
  exact hne this
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
