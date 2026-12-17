import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralOverEtaleInclusion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartNearGoodPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
universe u

namespace HomogeneousComponents
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

theorem monomialTerm_uniformizer_pow_mul (e : Fin r → Kˣ) (q : k × (Fin r → ℤ)) (n : ℕ) :
    monomialTerm e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * q.1, q.2) = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * monomialTerm e q := by
  show algebraMap k K (_ * q.1) * _ = _ * (algebraMap k K q.1 * _)
  rw [map_mul, map_pow, mul_assoc]

theorem exists_finset_monomialTerm_generating (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (e : Fin r → Kˣ) {Q' : Set (k × (Fin r → ℤ))} (hQ' : IsPolytopeMonoid vk Q') :
    ∃ G : Finset K, (∀ g ∈ G, ∃ q ∈ Q', g = monomialTerm e q) ∧
      ∀ B : Subalgebra vk.integer K, (G : Set K) ⊆ B → ∀ q ∈ Q', monomialTerm e q ∈ B := by
  classical
  obtain ⟨m, t, hm0, rfl⟩ := hQ'
  by_cases hm : m = 0
  · have hr := hm0 hm
    have hE : IsEmpty (Fin r) := by rw [hr]; infer_instance
    have hE' : IsEmpty (Fin m) := by rw [hm]; infer_instance
    have ht : ∀ q : k × (Fin r → ℤ), monomialTerm e q = algebraMap k K q.1 := fun q => by
      simp [monomialTerm, Finset.univ_eq_empty]
    refine ⟨{algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹}, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_singleton] at hg
      exact ⟨((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, 0), fun s => hE'.elim s, by rw [hg, ht]⟩
    · intro B hB q _
      have hpi : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ∈ B := hB (by simp)
      obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_uniformizer_pow_mul_mem_polytopeMonoid (vk := vk) (fun (_ : Fin 1) (_ : Fin r) => (1 : kˣ)) q
      have hc : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * q.1) ≤ 1 := by simpa using hn 0
      have he : algebraMap k K q.1 = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * q.1) *
          algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ n := by
        rw [← map_pow, ← map_mul, mul_right_comm, ← mul_pow,
          mul_inv_cancel₀ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)), one_pow, one_mul]
      rw [ht, he]
      exact B.mul_mem (B.algebraMap_mem (⟨_, hc⟩ : vk.integer)) (pow_mem hpi n)
  · obtain ⟨S, hS, hgen⟩ := hM1 k vk r m t (Nat.pos_of_ne_zero hm)
    refine ⟨S.image (monomialTerm e), ?_, ?_⟩
    · intro g hg
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨s, (hS s hs).1, rfl⟩
    · intro B hB q hq
      obtain ⟨n, c', hc, h1, h2⟩ := hgen q hq
      have hq' : q = (c' * ∏ s ∈ S, s.1 ^ n s, ∑ s ∈ S, n s • s.2) := Prod.ext h1 h2
      rw [hq', LogChartsNearGoodPoints.monomialTerm_mul_prod_pow]
      exact B.mul_mem (B.algebraMap_mem (⟨c', hc⟩ : vk.integer))
        (Subalgebra.prod_mem _ fun s hs =>
          pow_mem (hB (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))) _)

theorem adjoinTerms_fg (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (A : Subalgebra vk.integer K) (e : Fin r → Kˣ) {Q' : Set (k × (Fin r → ℤ))} (hA : A.FG)
    (hQ' : IsPolytopeMonoid vk Q') : (adjoinTerms A e Q').FG := by
  classical
  obtain ⟨TA, hTA⟩ := hA
  obtain ⟨G, hG1, hG2⟩ := exists_finset_monomialTerm_generating hM1 e hQ'
  refine ⟨TA ∪ G, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_adjoinTerms A e Q' (hTA ▸ Algebra.subset_adjoin h)
    · obtain ⟨q, hq, rfl⟩ := hG1 x h
      exact monomialTerm_mem_adjoinTerms A e hq
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨q, hq, rfl⟩)
    · have : A ≤ Algebra.adjoin vk.integer (↑(TA ∪ G) : Set K) := by
        rw [← hTA]; exact Algebra.adjoin_mono (by intro z hz; simp [hz])
      exact this hx
    · exact hG2 _ (fun g hg => Algebra.subset_adjoin
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hg)))) q hq

theorem adjoinTerms_le_away (A : Subalgebra vk.integer K) (e : Fin r → Kˣ) {Q : Set (k × (Fin r → ℤ))} (Q' : Set (k × (Fin r → ℤ)))
    (hQ : IsPolytopeMonoid vk Q) (hmA : ∀ b ∈ Q, monomialTerm e b ∈ A) :
    adjoinTerms A e Q' ≤ away A (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) := by
  refine Algebra.adjoin_le ?_
  have hinv : (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk))⁻¹ ∈ away A (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) :=
    Algebra.subset_adjoin (Or.inr rfl)
  have hne : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))
  rintro x (hx | ⟨q, -, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · obtain ⟨m, t, -, rfl⟩ := hQ
    obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_uniformizer_pow_mul_mem_polytopeMonoid (vk := vk) t q
    have h1 : monomialTerm e q = monomialTerm e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * q.1, q.2) *
        (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk))⁻¹ ^ n := by
      rw [monomialTerm_uniformizer_pow_mul, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul]
    rw [h1]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hmA _ hn))) (pow_mem hinv n)

end HomogeneousComponents
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
