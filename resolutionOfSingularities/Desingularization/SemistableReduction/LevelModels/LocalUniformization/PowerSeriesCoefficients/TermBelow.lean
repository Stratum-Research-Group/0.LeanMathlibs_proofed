import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CharacterBelow
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinImageAndCharacterTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'}
variable (D : HomogeneousLogCoordinates i μ M g R')

theorem apply_term_characterBelow (x : k × D.wt.ker) : i (term (characterBelow D) x) = term D.χ (x.1, (x.2 : ExponentLattice D.r D.c)) := by
  unfold term
  rw [map_mul, i.commutes, apply_characterBelow]

theorem term_characterBelow_mem_comap (x : k × D.wt.ker) (hx : (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c) :
    term (characterBelow D) x ∈ R'.comap (i.restrictScalars vk.integer) := by
  rw [Subalgebra.mem_comap, AlgHom.coe_restrictScalars', apply_term_characterBelow]
  exact D.mem _ hx

theorem not_isUnitIn_term_characterBelow (x : k × D.wt.ker) (hx : (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c)
    (h0 : (x.1⁻¹, -(x.2 : ExponentLattice D.r D.c)) ∉ extendedExponentMonoid D.vertexMonoid D.c) :
    ¬ IsUnitIn (R'.comap (i.restrictScalars vk.integer)) (term (characterBelow D) x) := by
  intro ⟨h1, h2, h3⟩
  apply D.nonU _ hx x.2.2 h0
  rw [← apply_term_characterBelow]
  refine ⟨h1, (map_ne_zero i).mpr h2, ?_⟩
  rw [← map_inv₀]
  exact h3

def termBelow (s : k × ExponentLattice D.r D.c) : K :=
  if hw : D.wt s.2 = 0 then term (characterBelow D) (s.1, ⟨s.2, hw⟩) else 1

theorem apply_termBelow (s : k × ExponentLattice D.r D.c) (hw : D.wt s.2 = 0) : i (termBelow D s) = term D.χ s := by
  unfold termBelow
  rw [dif_pos hw, apply_term_characterBelow]

theorem termBelow_mem_comap (s : k × ExponentLattice D.r D.c) (hs : s ∈ extendedExponentMonoid D.vertexMonoid D.c) (hw : D.wt s.2 = 0) :
    termBelow D s ∈ R'.comap (i.restrictScalars vk.integer) := by
  unfold termBelow
  rw [dif_pos hw]
  exact term_characterBelow_mem_comap D _ hs

theorem monomialSubalgebra_le (S : Finset (k × ExponentLattice D.r D.c)) (hS0 : ∀ s ∈ S, D.wt s.2 = 0)
    (hS : ∀ x ∈ extendedExponentMonoid D.vertexMonoid D.c, D.wt x.2 = 0 → ∃ (e : k × ExponentLattice D.r D.c → ℕ) (u : k), vk u ≤ 1 ∧
      x.1 = u * ∏ s ∈ S, s.1 ^ e s ∧ x.2 = ∑ s ∈ S, e s • s.2)
    (A : Subalgebra vk.integer K) (hA : ∀ s ∈ S, termBelow D s ∈ A) (hW : ∀ l, D.W l ∈ A) :
    monomialSubalgebra vk (characterBelow D) {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.W ≤ A := by
  refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
  · rintro t ⟨x, hx, rfl⟩
    obtain ⟨e, u, hu, h1, h2⟩ := hS _ hx x.2.2
    have h1' : x.1 = u * ∏ s ∈ S, s.1 ^ e s := h1
    have h2' : (x.2 : ExponentLattice D.r D.c) = ∑ s ∈ S, e s • s.2 := h2
    have key : algebraMap k K x.1 * characterBelow D x.2 = algebraMap k K u * ∏ s ∈ S, termBelow D s ^ e s := by
      apply inj i
      rw [map_mul, map_mul, i.commutes, i.commutes, apply_characterBelow, map_prod, h1', h2',
        GoodOfTorificBlowup.apply_sum_nsmul_eq_prod_pow D.char.1 D.char.2.1, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [map_pow, map_pow, apply_termBelow D s (hS0 s hs), term, mul_pow]
    have hu' : algebraMap k K u ∈ A := A.algebraMap_mem (⟨u, hu⟩ : vk.integer)
    show algebraMap k K x.1 * characterBelow D x.2 ∈ A
    rw [key]
    exact A.mul_mem hu' (A.prod_mem fun s hs => A.pow_mem (hA s hs) _)
  · rintro t ⟨l, rfl⟩
    exact hW l
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart
