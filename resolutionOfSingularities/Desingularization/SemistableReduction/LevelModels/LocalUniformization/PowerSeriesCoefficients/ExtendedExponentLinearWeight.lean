import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TranscendenceDegreeOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem algebraicIndependent_of_fin_cast {r c d r' c' d' : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (W : Fin d → K')
    (e' : Fin r' → K'ˣ) (y' : Fin c' → K') (W' : Fin d' → K') (hr : r' = r) (hc : c' = c) (hd : d' = d)
    (he : ∀ a, e' a = e (Fin.cast hr a)) (hy : ∀ a, y' a = y (Fin.cast hc a)) (hW : ∀ a, W' a = W (Fin.cast hd a))
    (h : AlgebraicIndependent k (Sum.elim (fun j => (e' j : K')) (Sum.elim y' W'))) :
    AlgebraicIndependent k (Sum.elim (fun j => (e j : K')) (Sum.elim y W)) := by
  subst hr hc hd
  have h1 : e' = e := funext fun a => by rw [he]; rfl
  have h2 : y' = y := funext fun a => by rw [hy]; rfl
  have h3 : W' = W := funext fun a => by rw [hW]; rfl
  subst h1 h2 h3
  exact h

variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra vk.integer K'} (hb : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk)
  (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsWeightInvariant i μ E)
  {R' : Subalgebra vk.integer K'} (hR : R' ∈ spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ IsUnitIn R' (a : K')) (hE : GlobalPrincipalization.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)))

include hb hG htop hR hp hpU hE hg in
theorem radical_map_eq_radical_monomialTerm (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hey : ∀ j, IsWeightHomogeneous i μ (C.e j : K')) {a₀ : k × (Fin C.r → ℤ)} (ha₀ : a₀ ∈ C.monoid)
    (ha₀0 : a₀.1 ≠ 0)
    (hrad : radical (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)) = radical (localizationAtLargestHomogeneousIdeal ht hinv p) {monomialTerm C.e a₀}) :
    radical R' {i g} = radical R' {monomialTerm C.e a₀} := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  have hgRs : i g ∈ localizationAtLargestHomogeneousIdeal ht hinv p := le_localizationAt E _ hg
  have hmRs := (monomialTerm_mem_and_mem_nonunitsIn_iff ht hinv hp hE hg C hTermMemMonomialsAndNonUnitIff ha₀ ha₀0).1
  have hmh := isWeightHomogeneous_monomialTerm ht hinv C hey a₀
  have hgh : IsWeightHomogeneous i μ (i g) := ⟨0, hasWeight_zero_apply i g⟩
  apply Set.Subset.antisymm
  · have h1 : i g ∈ radical (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)) :=
      ⟨hgRs, 1, by rw [pow_one]; exact subset_span _ _ (subset_span _ _ rfl)⟩
    rw [hrad] at h1
    obtain ⟨-, N, hN⟩ := h1
    have := mem_span_of_isWeightHomogeneous hb ht hinv hR hp hpU htop hG (S := {monomialTerm C.e a₀})
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hmh)
      (by obtain ⟨l, hl⟩ := hgh; exact ⟨N * l, hasWeight_pow i hμ hl N⟩) hN
    exact radical_singleton_subset_of_pow_mem_span R' N this
  · have h1 : monomialTerm C.e a₀ ∈ radical (localizationAtLargestHomogeneousIdeal ht hinv p) {monomialTerm C.e a₀} :=
      ⟨hmRs, 1, by rw [pow_one]; exact subset_span _ _ rfl⟩
    rw [← hrad] at h1
    obtain ⟨-, N, hN⟩ := h1
    have hN' : monomialTerm C.e a₀ ^ N ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAtLargestHomogeneousIdeal ht hinv p) {i g} :=
      span_subset_span_of_subset_span (fun x hx => hx) hN
    have := mem_span_of_isWeightHomogeneous hb ht hinv hR hp hpU htop hG (S := {i g})
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hgh)
      (by obtain ⟨l, hl⟩ := hmh; exact ⟨N * l, hasWeight_pow i hμ hl N⟩) hN'
    exact radical_singleton_subset_of_pow_mem_span R' N this

include hb hG htop hR hp hpU hE hg in
theorem exists_mem_extendedExponentMonoid_linearWeight_eq_one (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hμE : μ ∈ E) (hgμ : i g ∈ radical E {μ}) {lam : ℤ}
    (hL : ∀ a w, IsUnitIn R' a → HasWeight i μ w a → ∃ n : ℤ, w = n * lam) {we : Fin C.r → ℤ}
    (hwe : ∀ j, HasWeight i μ (we j) (C.e j : K')) (wy : Fin C.c → ℤ) :
    ∃ m₁ : k × ExponentLattice C.r C.c, m₁ ∈ extendedExponentMonoid C.monoid C.c ∧ m₁.2.2.1 = 0 ∧ linearWeight we wy lam m₁.2 = 1 := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  have hμRs : μ ∈ localizationAtLargestHomogeneousIdeal ht hinv p := le_localizationAt E _ hμE
  have hMono : μ ∈ monomials (principalIdeal (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p) := by
    refine ⟨hμRs, hμ, ?_⟩
    intro f hf
    obtain ⟨r, hr, rfl⟩ := (mem_span_singleton_iff _ _ _).1 hf
    obtain ⟨-, n, hn⟩ := hgμ
    obtain ⟨s, hs, hsμ⟩ := (mem_span_singleton_iff _ _ _).1 hn
    refine ⟨(localizationAtLargestHomogeneousIdeal ht hinv p).mul_mem hr (le_localizationAt E _ hg), n, (mem_span_singleton_iff _ _ _).2
      ⟨r ^ n * s, (localizationAtLargestHomogeneousIdeal ht hinv p).mul_mem ((localizationAtLargestHomogeneousIdeal ht hinv p).pow_mem hr n) (le_localizationAt E _ hs), ?_⟩⟩
    rw [mul_pow, hsμ]; ring
  obtain ⟨a, haQ, ha0, hU⟩ := hMonomialEqUnitMulTerm K' (principalIdeal (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p) (isPoint_localizationAtLargestHomogeneousIdeal ht hinv hp hE) C μ hMono
  have hwm : HasWeight i μ (∑ j, a.2 j * we j) (monomialTerm C.e a) := by
    have h1 : HasWeight i μ (∑ j, a.2 j * we j) (LogCharts.laurentMonomial C.e a.2) := by
      rw [laurentMonomial_eq_prod_zpow]; exact hasWeight_prod i hμ _ _ _ fun j _ => hasWeight_zpow i hμ (hwe j) (a.2 j)
    have h2 := hasWeight_mul i hμ (hasWeight_zero_algebraMap (i := i) (μ := μ) a.1) h1
    rwa [zero_add] at h2
  have hw : HasWeight i μ (1 + -(∑ j, a.2 j * we j)) (μ / monomialTerm C.e a) := by
    rw [div_eq_mul_inv]; exact hasWeight_mul i hμ ⟨1, by simp⟩ (hasWeight_inv i hwm)
  have hU' := isUnitIn_of_isWeightHomogeneous hb ht hinv hR hp hpU htop hG ⟨_, hw⟩ hU
  obtain ⟨n, hn⟩ := hL _ _ hU' hw
  refine ⟨(a.1, (a.2, 0, n)), ⟨ha0, haQ, fun _ => le_refl _⟩, rfl, ?_⟩
  simp only [linearWeight_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  linarith

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
