import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MixedPowerSum
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
universe u

theorem sum_boxExponents_add_eq_sum_appendExponents {M : Type*} [AddCommMonoid M] {ρ s D : ℕ} (f : (Fin (ρ + s) →₀ ℕ) → M) :
    ∑ ν ∈ boxExponents (ρ + s) D, f ν = ∑ β ∈ boxExponents s D, ∑ α ∈ boxExponents ρ D, f (appendExponents α β) := by
  have hp := Finset.sum_product_right (s := boxExponents ρ D) (t := boxExponents s D) (f := fun p => f (appendExponents p.1 p.2))
  simp only at hp
  rw [← hp]
  refine Finset.sum_nbij' (fun ν => (leftExponents ν, rightExponents ν)) (fun p => appendExponents p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    exact Finset.mem_product.mpr ((mem_boxExponents_add_iff ν).mp hν)
  · intro p hp
    rw [mem_boxExponents_add_iff, leftExponents_appendExponents, rightExponents_appendExponents]
    exact Finset.mem_product.mp hp
  · intro ν _
    exact appendExponents_leftExponents_rightExponents ν
  · intro p _
    rw [leftExponents_appendExponents, rightExponents_appendExponents]
  · intro ν _
    rw [appendExponents_leftExponents_rightExponents]

section
variable {L : Type u} [Field L] {σ β : Type}

theorem sum_inl_injective : Function.Injective (Sum.inl : σ → σ ⊕ β) := Sum.inl_injective

theorem pairMonomial_append_appendExponents {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (α : Fin ρ →₀ ℕ) (γ : Fin 1 →₀ ℕ) :
    pairMonomial D (Fin.append (fun i => rename Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => rename Sum.inl (G i)) (fun _ : Fin 1 => G₀)) (appendExponents α γ) =
      rename Sum.inl (pairMonomial D F G α) * (F₀ ^ γ 0 * G₀ ^ (D - γ 0)) := by
  unfold pairMonomial
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, appendExponents_castAdd, appendExponents_natAdd, Fin.prod_univ_one]
  rw [rename_prod sum_inl_injective]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [rename_mul sum_inl_injective, rename_pow sum_inl_injective, rename_pow sum_inl_injective]

theorem rename_inl_ne_zero {X : MvPowerSeries σ L} (h : X ≠ 0) : rename (Sum.inl : σ → σ ⊕ β) X ≠ 0 := by
  intro h0
  apply h
  ext d
  rw [← coeff_rename_mapDomain sum_inl_injective X d, h0, map_zero, map_zero]

theorem single_mem_boxExponents_one {D j : ℕ} (hj : j ≤ D) : Finsupp.single (0 : Fin 1) j ∈ boxExponents 1 D := by
  rw [mem_boxExponents]
  intro i
  rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]
  exact hj

theorem single_zero_apply_zero_fin_one (γ : Fin 1 →₀ ℕ) : Finsupp.single (0 : Fin 1) (γ 0) = γ := by
  exact Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]

theorem sum_boxExponents_succ_pairMonomial_eq_sum_range {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (g : (Fin (ρ + 1) →₀ ℕ) → L) :
    ∑ ν ∈ boxExponents (ρ + 1) D, C (g ν) * pairMonomial D (Fin.append (fun i => rename Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => rename Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν =
    ∑ j ∈ Finset.range (D + 1), rename Sum.inl (∑ α ∈ boxExponents ρ D, C (g (appendExponents α (Finsupp.single 0 j))) * pairMonomial D F G α)
      * F₀ ^ j * G₀ ^ (D - j) := by
  rw [sum_boxExponents_add_eq_sum_appendExponents]
  simp only [pairMonomial_append_appendExponents]
  refine Finset.sum_nbij' (fun γ => γ 0) (fun j => Finsupp.single 0 j) ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_boxExponents γ).mp hγ 0))
  · intro j hj
    exact single_mem_boxExponents_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · intro γ _
    exact single_zero_apply_zero_fin_one γ
  · intro j _
    exact Finsupp.single_eq_same
  · intro γ _
    rw [single_zero_apply_zero_fin_one, rename_sum sum_inl_injective, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [rename_mul sum_inl_injective, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials.rename_C sum_inl_injective]
    ring
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
