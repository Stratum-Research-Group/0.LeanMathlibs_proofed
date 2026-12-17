import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AppendExponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra vk.integer K) {σ σ' : Type}

theorem isUnitIn_one : IsUnitIn z (1 : K) := ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩

theorem hasCoeffsIn_add {τ : Type} {F G : MvPowerSeries τ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F + G) := fun d => by
  rw [map_add]
  exact z.add_mem (hF d) (hG d)

theorem hasCoeffsIn_X {τ : Type} (a : τ) : HasCoeffsIn (z : Set K) (X a : MvPowerSeries τ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact z.one_mem
  · exact z.zero_mem

theorem hasCoeffsIn_rename (e : σ → σ') {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : HasCoeffsIn (z : Set K) (rename e F) := by
  intro d
  rw [coeff_rename]
  split_ifs
  · exact hF _
  · exact z.zero_mem

theorem hasUnitCoeff_rename {e : σ → σ'} (he : Function.Injective e) {F : MvPowerSeries σ K} (hF : HasUnitCoeff z F) :
    HasUnitCoeff z (rename e F) := by
  obtain ⟨d, hd⟩ := hF
  exact ⟨Finsupp.mapDomain e d, by rw [coeff_rename_mapDomain he]; exact hd⟩

theorem hasCoeffsIn_prodOneAddXPow {s : ℕ} (β : Fin s →₀ ℕ) : HasCoeffsIn (z : Set K) (prodOneAddXPow (K := K) β) :=
  hasCoeffsIn_prod z _ _ fun a _ => hasCoeffsIn_pow z (hasCoeffsIn_add z (hasCoeffsIn_one z) (hasCoeffsIn_X z a)) _

end

section
variable {K : Type u} [Field K] {σ σ' : Type}

theorem sum_boxExponents_add {ρ s D : ℕ} (f : (Fin (ρ + s) →₀ ℕ) → K) :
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

theorem pairMonomial_append_appendExponents {e : σ → σ'} (he : Function.Injective e) {s : ℕ} {e' : Fin s → σ'} (he' : Function.Injective e')
    {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) (β : Fin s →₀ ℕ) :
    pairMonomial D (Fin.append (fun i => rename e (F i)) (fun a => 1 + X (e' a)))
      (Fin.append (fun i => rename e (G i)) (fun _ => (1 : MvPowerSeries σ' K))) (appendExponents α β) =
      rename e (pairMonomial D F G α) * rename e' (prodOneAddXPow β) := by
  unfold pairMonomial prodOneAddXPow
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, appendExponents_castAdd, appendExponents_natAdd, one_pow, mul_one]
  rw [rename_prod he, rename_prod he']
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [rename_mul he, rename_pow he, rename_pow he]
  · apply Finset.prod_congr rfl
    intro a _
    rw [rename_pow he', rename_add he', rename_one he', rename_X he']

theorem coeff_homogenization_append {e : σ → σ'} (he : Function.Injective e) {s : ℕ} {e' : Fin s → σ'}
    (he' : Function.Injective e') (hdis : ∀ x a, e x ≠ e' a) {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ K)
    (q : MvPolynomial (Fin (ρ + s)) K) (hq : q.support ⊆ boxExponents (ρ + s) D) (d : σ →₀ ℕ) (γ : Fin s →₀ ℕ) :
    coeff (Finsupp.mapDomain e d + Finsupp.mapDomain e' γ)
      (homogenization q D (Fin.append (fun i => rename e (F i)) (fun a => 1 + X (e' a)))
        (Fin.append (fun i => rename e (G i)) (fun _ => (1 : MvPowerSeries σ' K)))) =
      ∑ β ∈ boxExponents s D, ∑ α ∈ boxExponents ρ D, q.coeff (appendExponents α β) * (coeff d (pairMonomial D F G α) * coeff γ (prodOneAddXPow (K := K) β)) := by
  rw [homogenization_eq_sum_boxExponents hq, map_sum]
  simp only [coeff_C_mul]
  rw [sum_boxExponents_add]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [pairMonomial_append_appendExponents he he', coeff_rename_mul_rename he he' hdis]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
