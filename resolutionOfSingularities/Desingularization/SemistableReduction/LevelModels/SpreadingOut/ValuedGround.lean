import Mathlib
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.StrictSemistability.StrictlySemistableModels
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

structure ValuedGround (kk : Type u) [Field kk] where
  Eb : Type u
  [instField : Field Eb]
  [instAlgebra : Algebra kk Eb]
  vE : Valuation Eb ℝ≥0
  ground : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vE
  triv : ∀ c : kk, c ≠ 0 → vE (algebraMap kk Eb c) = 1
  res : ∀ x : Eb, vE x ≤ 1 → ∃ c : kk, vE (x - algebraMap kk Eb c) < 1
  E₀ : IntermediateField kk Eb
  algc : ∀ x : Eb, IsAlgebraic E₀ x
  π : Eb
  π_mem : π ∈ E₀
  π_ne : π ≠ 0
  π_lt : vE π < 1
  nrm : ((vE π : ℝ≥0) : ℝ) = Real.exp (-1)
  unif : ∀ x ∈ E₀, vE x < 1 → ∃ y ∈ E₀, vE y ≤ 1 ∧ x = π * y
  fg : ∃ s : Finset Eb, E₀ = IntermediateField.adjoin kk (s : Set Eb)
  tr1 : ∀ x ∈ E₀, IsAlgebraic (IntermediateField.adjoin kk {π}) x

attribute [instance] ValuedGround.instField ValuedGround.instAlgebra

theorem ValuedGround.valuation_algebraMap_le_one {kk : Type u} [Field kk] (g : ValuedGround kk) (c : kk) :
    g.vE (algebraMap kk g.Eb c) ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  · exact (g.triv c h).le

def ExistsValuedGroundOfDVR : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O],
    Algebra.EssFiniteType k O →
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField O)) →
    ∃ (g : ValuedGround k) (ι : O →ₐ[k] g.Eb), Function.Injective ι ∧
      (∀ x : g.Eb, x ∈ g.E₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b) ∧
      (∀ a : O, g.vE (ι a) ≤ 1 ∧ (g.vE (ι a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal O)) ∧
      (∀ x ∈ g.E₀, g.vE x ≤ 1 → ∃ a : O, ι a = x) ∧
      ∃ ϖ : O, Irreducible ϖ ∧ ι ϖ = g.π

end Desingularization.SemistableReduction.LevelSubrings
