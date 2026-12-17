import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AppendExponentCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
universe u

section
variable {R : Type*} [CommRing R] {σ β : Type}

noncomputable def inrDegreeZeroPart (F : MvPowerSeries (σ ⊕ β) R) : MvPowerSeries (σ ⊕ β) R :=
  fun d => by classical exact if ∀ b, d (Sum.inr b) = 0 then coeff d F else 0

open Classical in
theorem coeff_inrDegreeZeroPart (F : MvPowerSeries (σ ⊕ β) R) (d : σ ⊕ β →₀ ℕ) :
    coeff d (inrDegreeZeroPart F) = if ∀ b, d (Sum.inr b) = 0 then coeff d F else 0 := rfl

theorem inrDegreeZeroPart_mul (F G : MvPowerSeries (σ ⊕ β) R) : inrDegreeZeroPart (F * G) = inrDegreeZeroPart F * inrDegreeZeroPart G := by
  classical
  ext d
  rw [coeff_inrDegreeZeroPart, coeff_mul, coeff_mul]
  split_ifs with h
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : ∀ b, p.1 (Sum.inr b) = 0 := fun b => by
      have e := congrArg (fun x => x (Sum.inr b)) hp
      simp only [Finsupp.add_apply] at e
      have := h b; omega
    have h2 : ∀ b, p.2 (Sum.inr b) = 0 := fun b => by
      have e := congrArg (fun x => x (Sum.inr b)) hp
      simp only [Finsupp.add_apply] at e
      have := h b; omega
    rw [coeff_inrDegreeZeroPart, coeff_inrDegreeZeroPart, if_pos h1, if_pos h2]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_inrDegreeZeroPart, coeff_inrDegreeZeroPart]
    by_cases h1 : ∀ b, p.1 (Sum.inr b) = 0
    · by_cases h2 : ∀ b, p.2 (Sum.inr b) = 0
      · exfalso; apply h; intro b; rw [← hp, Finsupp.add_apply, h1, h2]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem inrDegreeZeroPart_add (F G : MvPowerSeries (σ ⊕ β) R) : inrDegreeZeroPart (F + G) = inrDegreeZeroPart F + inrDegreeZeroPart G := by
  classical
  ext d
  rw [map_add, coeff_inrDegreeZeroPart, coeff_inrDegreeZeroPart, coeff_inrDegreeZeroPart, map_add]
  split_ifs <;> simp

theorem inrDegreeZeroPart_one : inrDegreeZeroPart (1 : MvPowerSeries (σ ⊕ β) R) = 1 := by
  classical
  ext d
  rw [coeff_inrDegreeZeroPart, coeff_one]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exfalso; apply h1; intro b; rw [h2]; rfl
  · rfl

theorem inrDegreeZeroPart_zero : inrDegreeZeroPart (0 : MvPowerSeries (σ ⊕ β) R) = 0 := by
  classical
  ext d
  rw [coeff_inrDegreeZeroPart]
  split_ifs <;> simp

noncomputable def inrDegreeZeroPartHom : MvPowerSeries (σ ⊕ β) R →+* MvPowerSeries (σ ⊕ β) R where
  toFun := inrDegreeZeroPart
  map_one' := inrDegreeZeroPart_one
  map_mul' := inrDegreeZeroPart_mul
  map_zero' := inrDegreeZeroPart_zero
  map_add' := inrDegreeZeroPart_add

theorem inrDegreeZeroPartHom_apply (F : MvPowerSeries (σ ⊕ β) R) : inrDegreeZeroPartHom F = inrDegreeZeroPart F := rfl

theorem inrDegreeZeroPart_idem (F : MvPowerSeries (σ ⊕ β) R) : inrDegreeZeroPart (inrDegreeZeroPart F) = inrDegreeZeroPart F := by
  classical
  ext d
  rw [coeff_inrDegreeZeroPart, coeff_inrDegreeZeroPart]
  split_ifs <;> rfl
end

section
variable {K : Type u} [Field K] {σ β : Type}

theorem inrDegreeZeroPart_eq_of_field (F : MvPowerSeries (σ ⊕ β) K) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.inrDegreeZeroPart F = inrDegreeZeroPart F := rfl

theorem inrDegreeZeroPart_renameVars_inl (F : MvPowerSeries σ K) : inrDegreeZeroPart (renameVars (Sum.inl : σ → σ ⊕ β) F) = renameVars Sum.inl F := by
  classical
  ext d
  rw [coeff_inrDegreeZeroPart]
  split_ifs with h
  · rfl
  · symm
    apply coeff_renameVars_eq_zero_of_not_exists
    rintro ⟨d₀, rfl⟩
    apply h
    intro b
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, hx⟩; cases hx)
end

theorem isLocalRing_of_isLocalSubalgebra {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K}
    (hz : IsLocalSubalgebra z) : IsLocalRing z := by
  have : Nontrivial z := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases hz a.1 a.2 with h | h
  · exact Or.inl ((isUnitIn_iff_isUnit z a).mp h)
  · right
    rw [← isUnitIn_iff_isUnit z]
    simpa using h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DegreeZeroParts
