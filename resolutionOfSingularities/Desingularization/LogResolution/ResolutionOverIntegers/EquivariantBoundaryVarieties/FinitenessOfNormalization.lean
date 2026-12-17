import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MaximalIdealPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace NormalizationFinite
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem exists_finset_span_integralClosure [IsDomain k] [IsDiscreteValuationRing k] [CharZero k] {A : Subalgebra k K}
    (hA : A.FG) (hF : IsFractionField A) :
    ∃ Y : Finset K, (∀ y ∈ Y, IsIntegral A y) ∧
      ∀ x : K, IsIntegral A x → x ∈ Submodule.span A (Y : Set K) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible k
  let N : Set K := {x | IsIntegral A x}
  let S : Set A := {s | ∃ T : Finset K, (T : Set K) ⊆ N ∧
    ∀ x ∈ N, ∃ m : ℕ, (s : K) ^ m * x ∈ Submodule.span A (T : Set K)}
  have hS : Ideal.span S = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hSm⟩ := Ideal.exists_le_maximal _ h
    by_cases hp : algebraMap k A ϖ ∈ m
    · obtain ⟨r, hrm, T, hT, hT'⟩ := exists_not_mem_maximal_pow_mul_mem_span hA hF hϖ m hp
      exact hrm (hSm (Ideal.subset_span ⟨T, hT, hT'⟩))
    · obtain ⟨T, hT, hT'⟩ := exists_finset_uniformizer_pow_mul_mem_span hA hF hϖ
      exact hp (hSm (Ideal.subset_span ⟨T, hT, hT'⟩))
  obtain ⟨T, hT, hT'⟩ := exists_finset_span_of_span_eq_top A N S hS (fun s hs => hs)
  exact ⟨T, hT, hT'⟩

end NormalizationFinite

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite in
theorem normalizationFinite_of_isDiscreteValuationRing (k : Type u) [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k] : NormalizationFinite k := by
  classical
  intro K _ _ _ A hA hF
  obtain ⟨Y, hYi, hY⟩ := exists_finset_span_integralClosure hA hF
  have hAN : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun a ha => mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have hset : (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A : Set K) = spanIn A (Y : Set K) := by
    ext x
    show x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ x ∈ Submodule.span A (Y : Set K)
    rw [mem_normalization_iff]
    refine ⟨hY x, fun hx => ?_⟩
    have hle : Submodule.span A (Y : Set K) ≤ (integralClosure A K).toSubmodule :=
      Submodule.span_le.2 (fun y hy => hYi y hy)
    exact hle hx
  obtain ⟨T, hT⟩ := hA
  refine ⟨⟨⟨T ∪ Y, ?_⟩, ?_, ?_⟩, Y, Y.finite_toSet, hset⟩
  · apply le_antisymm
    · rw [Finset.coe_union, Algebra.adjoin_le_iff]
      rintro z (hz | hz)
      · exact hAN (hT ▸ Algebra.subset_adjoin hz)
      · exact mem_normalization_iff.2 (hYi z hz)
    · intro x hx
      have hx' : x ∈ Submodule.span A (Y : Set K) := (show x ∈ spanIn A (Y : Set K) from hset ▸ hx)
      clear hx
      induction hx' using Submodule.span_induction with
      | mem z hz => exact Algebra.subset_adjoin (by simp [hz])
      | zero => exact Subalgebra.zero_mem _
      | add z z' _ _ h h' => exact Subalgebra.add_mem _ h h'
      | smul a z _ h =>
        have ha : (a : K) ∈ Algebra.adjoin k ((T ∪ Y : Finset K) : Set K) := by
          have : (a : K) ∈ Algebra.adjoin k (T : Set K) := hT.symm ▸ a.2
          exact Algebra.adjoin_mono (by simp) this
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ ha h
  · intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    exact ⟨a, hAN ha, b, hAN hb, hb0, rfl⟩
  · intro x hx
    let _ : Algebra A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := (Subalgebra.inclusion hAN).toAlgebra
    have : IsScalarTower A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K := IsScalarTower.of_algebraMap_eq fun a => rfl
    have : Algebra.IsIntegral A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := ⟨fun y => by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K) Subtype.val_injective]
      exact mem_normalization_iff.1 y.2⟩
    exact mem_normalization_iff.2 (isIntegral_trans x hx)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
