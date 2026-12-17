import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DecreasingBasis
open IntermediateField Polynomial
open scoped NNReal algebraAdjoinAdjoin

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem separable_of_span {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra.EssFiniteType k K] (n : ℕ)
    (τ : Fin n → K) (hn : (n : Cardinal.{u}) ≤ Algebra.trdeg k K)
    (hspan : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial τ I * a I ^ p) : IsSeparatingBasis k τ := by
  set F := adjoin k (Set.range τ)
  have hF : ∀ x ∈ F, KaehlerDifferential.D F K x = 0 := by
    intro x hx
    have : x = algebraMap F K ⟨x, hx⟩ := rfl
    rw [this, Derivation.map_algebraMap]
  have hmon : ∀ I : Fin n → Fin p, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial τ I ∈ F := fun I =>
    prod_mem fun i _ => pow_mem (subset_adjoin k (Set.range τ) (Set.mem_range_self i)) _
  have hpow : ∀ a : K, KaehlerDifferential.D F K (a ^ p) = 0 := by
    intro a
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  have hD : ∀ x : K, KaehlerDifferential.D F K x = 0 := by
    intro x
    obtain ⟨a, rfl⟩ := hspan x
    rw [map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [Derivation.leibniz, hF _ (hmon I), hpow, smul_zero, smul_zero, add_zero]
  have htop : (⊤ : Submodule K (Ω[K⁄F])) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simp [hD x]
  have hsub : Subsingleton (Ω[K⁄F]) := ⟨fun a b => by
    have ha : a ∈ (⊥ : Submodule K (Ω[K⁄F])) := htop Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule K (Ω[K⁄F])) := htop Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]⟩
  have : Algebra.FormallyUnramified F K := ⟨hsub⟩
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  have : Algebra.IsSeparable F K := Algebra.FormallyUnramified.isSeparable F K
  refine ⟨?_, fun g => Algebra.IsSeparable.isSeparable F g⟩
  have : Algebra.IsAlgebraic F K := inferInstance
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range τ)) K :=
    (isAlgebraic_adjoin_iff_top).1 this
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k τ
    (by simpa using hn)).1

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds
