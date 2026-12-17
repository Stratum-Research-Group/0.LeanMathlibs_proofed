import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization
open AlgebraicGeometry CategoryTheory IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LocalUniformization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem mem_henselization_of_mem (F : IntermediateField k Ω) {a : Ω} (ha : a ∈ F) : a ∈ henselization w F :=
  ⟨isSeparable_algebraMap (⟨a, ha⟩ : F), fun ε hε => ⟨a, ha, by simpa using hε⟩⟩

end

theorem le_one_of_mem_adjoin {k K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) (t : Set K) (ht : ∀ a ∈ t, v a ≤ 1) :
    ∀ f ∈ Algebra.adjoin k t, v f ≤ 1 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact ht x hx
  | algebraMap c => by_cases hc : c = 0 <;> simp [hc, hk]
  | add x y _ _ hx hy => exact v.map_add_le hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

theorem exists_fg_isFractionRing_subalgebra_le_one {k K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
    (hv : IsRankOneFunctionFieldValuation k v) : ∃ A : Subalgebra k K, A.FG ∧ IsFractionRing A K ∧ ∀ f ∈ A, v f ≤ 1 := by
  classical
  have := hv.1
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k K
  let g : K → K := fun a => if v a ≤ 1 then a else a⁻¹
  have hg : ∀ a, v (g a) ≤ 1 := by
    intro a
    by_cases h : v a ≤ 1
    · simp [g, h]
    · simp only [g, h, if_false, map_inv₀]
      exact inv_le_one_of_one_le₀ (not_le.mp h).le
  have htop : IntermediateField.adjoin k ((s.image g : Finset K) : Set K) = ⊤ := by
    rw [eq_top_iff, ← hs, IntermediateField.adjoin_le_iff]
    intro a ha
    have hm : g a ∈ IntermediateField.adjoin k ((s.image g : Finset K) : Set K) :=
      IntermediateField.subset_adjoin _ _ (by simpa using ⟨a, ha, rfl⟩)
    by_cases h : v a ≤ 1
    · simpa [g, h] using hm
    · simpa [g, h] using inv_mem hm
  refine ⟨Algebra.adjoin k ((s.image g : Finset K) : Set K), ⟨_, rfl⟩, ?_,
    le_one_of_mem_adjoin v hv.2.1 _ ?_⟩
  · refine IsFractionRing.of_field _ _ fun z => ?_
    have hz : z ∈ IntermediateField.adjoin k ((s.image g : Finset K) : Set K) := by
      rw [htop]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  · intro a ha
    obtain ⟨b, -, rfl⟩ := by simpa using ha
    exact hg b

theorem exists_multiplicativelyIndependentValues_rationalRank {K : Type u} [Field K] (v : Valuation K ℝ≥0)
    (hb : BddAbove {m | ∃ x : Fin m → K, MultiplicativelyIndependentValues v x}) : ∃ x : Fin (rationalRank v) → K, MultiplicativelyIndependentValues v x :=
  Nat.sSup_mem (s := {m | ∃ x : Fin m → K, MultiplicativelyIndependentValues v x})
    ⟨0, Fin.elim0, fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩ hb

end Desingularization.LocalUniformization
