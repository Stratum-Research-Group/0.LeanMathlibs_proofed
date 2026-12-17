import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSumNonvanishing
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
universe u

theorem sum_exponentBox_add_eq_sum_finAppendExponent {M : Type*} [AddCommMonoid M] {ρ s D : ℕ} (f : (Fin (ρ + s) →₀ ℕ) → M) :
    ∑ ν ∈ exponentBox (ρ + s) D, f ν = ∑ β ∈ exponentBox s D, ∑ α ∈ exponentBox ρ D, f (finAppendExponent α β) := by
  have hp := Finset.sum_product_right (s := exponentBox ρ D) (t := exponentBox s D) (f := fun p => f (finAppendExponent p.1 p.2))
  simp only at hp
  rw [← hp]
  refine Finset.sum_nbij' (fun ν => (leftExponent ν, rightExponent ν)) (fun p => finAppendExponent p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    exact Finset.mem_product.mpr ((mem_exponentBox_add_iff ν).mp hν)
  · intro p hp
    rw [mem_exponentBox_add_iff, leftExponent_finAppendExponent, rightExponent_finAppendExponent]
    exact Finset.mem_product.mp hp
  · intro ν _
    exact finAppendExponent_leftExponent_rightExponent ν
  · intro p _
    rw [leftExponent_finAppendExponent, rightExponent_finAppendExponent]
  · intro ν _
    rw [finAppendExponent_leftExponent_rightExponent]

section
variable {L : Type u} [Field L] {σ β : Type}

theorem sum_inl_injective : Function.Injective (Sum.inl : σ → σ ⊕ β) := Sum.inl_injective

theorem monomialProduct_append_finAppendExponent {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (α : Fin ρ →₀ ℕ) (γ : Fin 1 →₀ ℕ) :
    monomialProduct D (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀)) (finAppendExponent α γ) =
      renameVars Sum.inl (monomialProduct D F G α) * (F₀ ^ γ 0 * G₀ ^ (D - γ 0)) := by
  unfold monomialProduct
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, finAppendExponent_castAdd, finAppendExponent_natAdd, Fin.prod_univ_one]
  rw [renameVars_prod sum_inl_injective]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [renameVars_mul sum_inl_injective, renameVars_pow sum_inl_injective, renameVars_pow sum_inl_injective]

theorem renameVars_inl_ne_zero {X : MvPowerSeries σ L} (h : X ≠ 0) : renameVars (Sum.inl : σ → σ ⊕ β) X ≠ 0 := by
  intro h0
  apply h
  ext d
  rw [← coeff_renameVars_mapDomain sum_inl_injective X d, h0, map_zero, map_zero]

theorem single_mem_exponentBox_one {D j : ℕ} (hj : j ≤ D) : Finsupp.single (0 : Fin 1) j ∈ exponentBox 1 D := by
  rw [mem_exponentBox]
  intro i
  rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]
  exact hj

theorem single_zero_apply_zero_fin_one (γ : Fin 1 →₀ ℕ) : Finsupp.single (0 : Fin 1) (γ 0) = γ := by
  exact Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]

theorem sum_exponentBox_succ_monomialProduct_append {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (g : (Fin (ρ + 1) →₀ ℕ) → L) :
    ∑ ν ∈ exponentBox (ρ + 1) D, C (g ν) * monomialProduct D (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν =
    ∑ j ∈ Finset.range (D + 1), renameVars Sum.inl (∑ α ∈ exponentBox ρ D, C (g (finAppendExponent α (Finsupp.single 0 j))) * monomialProduct D F G α)
      * F₀ ^ j * G₀ ^ (D - j) := by
  rw [sum_exponentBox_add_eq_sum_finAppendExponent]
  simp only [monomialProduct_append_finAppendExponent]
  refine Finset.sum_nbij' (fun γ => γ 0) (fun j => Finsupp.single 0 j) ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_exponentBox γ).mp hγ 0))
  · intro j hj
    exact single_mem_exponentBox_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · intro γ _
    exact single_zero_apply_zero_fin_one γ
  · intro j _
    exact Finsupp.single_eq_same
  · intro γ _
    rw [single_zero_apply_zero_fin_one, renameVars_sum sum_inl_injective, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [renameVars_mul sum_inl_injective, renameVars_C sum_inl_injective]
    ring
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
