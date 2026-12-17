import Foliation.Curves.GlobalStep.IntegralClosureOfCoordinates
import Foliation.Curves.GlobalStep.LocalAlgebraStatements

namespace Foliation.Curves.GlobalStep
open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace DivisorialValuationCoordinates

variable (D : DivisorialValuationCoordinates k K)

theorem coordinateIntegralClosure_le_O : D.coordinateIntegralClosure ≤ D.valuationSubalgebra := fun x hx => D.val_nonneg_of_mem_coordinateIntegralClosure x hx

def centerIdeal : Ideal D.coordinateIntegralClosure where
  carrier := {a | 0 < D.μ (a : K)}
  add_mem' {a b} ha hb := lt_of_lt_of_le (lt_min ha hb) (D.μ.map_add _ _)
  zero_mem' := by show 0 < D.μ ((0 : D.coordinateIntegralClosure) : K); simp
  smul_mem' c b hb := by
    show 0 < D.μ ((c * b : D.coordinateIntegralClosure) : K)
    rw [MulMemClass.coe_mul, D.μ.map_mul]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left (D.val_nonneg_of_mem_coordinateIntegralClosure _ c.2))

theorem mem_centerIdeal (a : D.coordinateIntegralClosure) : a ∈ D.centerIdeal ↔ 0 < D.μ (a : K) := Iff.rfl

theorem notMem_centerIdeal (a : D.coordinateIntegralClosure) : a ∉ D.centerIdeal ↔ D.μ (a : K) = 0 := by
  rw [mem_centerIdeal, not_lt]
  exact ⟨fun h => le_antisymm h (D.val_nonneg_of_mem_coordinateIntegralClosure _ a.2), fun h => h.le⟩

instance centerIdeal_isPrime : D.centerIdeal.IsPrime where
  ne_top' := by
    intro h
    have : (1 : D.coordinateIntegralClosure) ∈ D.centerIdeal := h ▸ Submodule.mem_top
    rw [mem_centerIdeal] at this; simp at this
  mem_or_mem' {a b} hab := by
    rw [mem_centerIdeal, mem_centerIdeal] at *
    rw [MulMemClass.coe_mul, D.μ.map_mul] at hab
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    have := add_le_add h.1 h.2
    rw [add_zero] at this
    exact absurd hab (not_lt.mpr this)

instance algebraCoordinateIntegralClosureValuationSubalgebra : Algebra D.coordinateIntegralClosure D.valuationSubalgebra := (Subalgebra.inclusion D.coordinateIntegralClosure_le_O).toRingHom.toAlgebra

variable [CharZero k] [FiniteDimensional D.coordinateField K]

instance isLocalizationAtPrime_valuationSubalgebra : IsLocalization.AtPrime D.valuationSubalgebra D.centerIdeal where
  map_units y := (valSubalgebra_isUnit_iff_val_eq_zero D.μ ⊤ D.valuationSubalgebra D.mem_valuationSubalgebra_iff_mem_top _).mpr ((D.notMem_centerIdeal _).mp y.2)
  surj z := by
    obtain ⟨a, b, ha, hb, hb0, hz⟩ := D.exists_div_unitValue_of_val_nonneg z z.2
    exact ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, (D.notMem_centerIdeal _).mpr hb0⟩), Subtype.ext (show (z : K) * b = a by
      rw [hz, div_mul_cancel₀ _ (D.ne_zero_of_val_eq_zero hb0)])⟩
  exists_of_eq {x y} h := ⟨1, by
    have : (x : K) = y := congrArg (fun w : D.valuationSubalgebra => (w : K)) h
    rw [Subtype.ext this]⟩

theorem height_centerIdeal : D.centerIdeal.height = 1 := by
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height D.centerIdeal D.valuationSubalgebra
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h1
  exact_mod_cast h1.symm

theorem isDivisorial (hsurj : ∀ z : ℤ, ∃ f : K, D.μ f = (z : WithTop ℤ)) :
    Statement.ProjectiveCoordinates.IsDivisorial k D.μ := by
  refine ⟨D.val_algebraMap_eq_zero, hsurj, D.coordinateIntegralClosure, D.coordinateIntegralClosure_fg, D.isIntegrallyClosed_coordinateIntegralClosure, D.exists_div_of_mem_coordinateIntegralClosure, D.centerIdeal, inferInstance,
    D.height_centerIdeal, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, b, ha, hb, hb0, rfl⟩ := D.exists_div_unitValue_of_val_nonneg x hx
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, (D.notMem_centerIdeal _).mpr hb0, rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    show 0 ≤ D.μ ((a : K) / b)
    rw [D.μ.map_div, (D.notMem_centerIdeal _).mp hb, sub_zero]
    exact D.val_nonneg_of_mem_coordinateIntegralClosure _ a.2

end DivisorialValuationCoordinates

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep

theorem divisorialOfIntValueGroupResidueTrdeg : DivisorialOfIntValueGroupResidueTrdeg := by
  intro k K _ _ _ _ hfg n b hb μ htriv hsurj y hy
  obtain ⟨s, hs⟩ := hsurj 1
  have hs' : μ s = 1 := by rw [hs]; rfl
  let D : DivisorialValuationCoordinates k K := ⟨n, μ, htriv, s, hs', y, hy⟩
  have : FiniteDimensional D.coordinateField K := D.finiteDimensional_over_coordinateField hfg b hb
  exact D.isDivisorial hsurj

end Foliation.Curves.GlobalStep
