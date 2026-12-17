import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AppendExponent
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) {σ σ' : Type}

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

theorem hasCoeffsIn_renameVars (e : σ → σ') {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : HasCoeffsIn (z : Set K) (renameVars e F) := by
  intro d
  rw [coeff_renameVars]
  split_ifs
  · exact hF _
  · exact z.zero_mem

theorem hasUnitCoeff_renameVars {e : σ → σ'} (he : Function.Injective e) {F : MvPowerSeries σ K} (hF : HasUnitCoeff z F) :
    HasUnitCoeff z (renameVars e F) := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨Finsupp.mapDomain e d, ?_⟩
  rw [coeff_renameVars_mapDomain he]
  exact hd

theorem hasCoeffsIn_onePlusXPowProd {s : ℕ} (β : Fin s →₀ ℕ) : HasCoeffsIn (z : Set K) (onePlusXPowProd (K := K) β) :=
  hasCoeffsIn_prod z _ _ fun a _ => hasCoeffsIn_pow z (hasCoeffsIn_add z (hasCoeffsIn_one z) (hasCoeffsIn_X z a)) _

end

section
variable {K : Type u} [Field K] {σ σ' : Type}

theorem sum_exponentBox_add_eq_sum_sum {ρ s D : ℕ} (f : (Fin (ρ + s) →₀ ℕ) → K) :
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

theorem monomialProduct_finAppendExponent {e : σ → σ'} (he : Function.Injective e) {s : ℕ} {e' : Fin s → σ'} (he' : Function.Injective e')
    {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) (β : Fin s →₀ ℕ) :
    monomialProduct D (Fin.append (fun i => renameVars e (F i)) (fun a => 1 + X (e' a)))
      (Fin.append (fun i => renameVars e (G i)) (fun _ => (1 : MvPowerSeries σ' K))) (finAppendExponent α β) =
      renameVars e (monomialProduct D F G α) * renameVars e' (onePlusXPowProd β) := by
  unfold monomialProduct onePlusXPowProd
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, finAppendExponent_castAdd, finAppendExponent_natAdd, one_pow, mul_one]
  rw [renameVars_prod he, renameVars_prod he']
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [renameVars_mul he, renameVars_pow he, renameVars_pow he]
  · apply Finset.prod_congr rfl
    intro a _
    rw [renameVars_pow he', renameVars_add he', renameVars_one he', renameVars_X he']

theorem coeff_homogenizedSum_finAppend {e : σ → σ'} (he : Function.Injective e) {s : ℕ} {e' : Fin s → σ'}
    (he' : Function.Injective e') (hdis : ∀ x a, e x ≠ e' a) {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ K)
    (q : MvPolynomial (Fin (ρ + s)) K) (hq : q.support ⊆ exponentBox (ρ + s) D) (d : σ →₀ ℕ) (γ : Fin s →₀ ℕ) :
    coeff (Finsupp.mapDomain e d + Finsupp.mapDomain e' γ)
      (homogenizedSum q D (Fin.append (fun i => renameVars e (F i)) (fun a => 1 + X (e' a)))
        (Fin.append (fun i => renameVars e (G i)) (fun _ => (1 : MvPowerSeries σ' K)))) =
      ∑ β ∈ exponentBox s D, ∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α β) * (coeff d (monomialProduct D F G α) * coeff γ (onePlusXPowProd (K := K) β)) := by
  rw [homogenizedSum_eq_sum_exponentBox hq, map_sum]
  simp only [coeff_C_mul]
  rw [sum_exponentBox_add_eq_sum_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [monomialProduct_finAppendExponent he he', coeff_renameVars_mul_renameVars he he' hdis]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
