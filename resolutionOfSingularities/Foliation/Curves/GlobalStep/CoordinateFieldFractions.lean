import Foliation.Curves.GlobalStep.ValuationCoordinateSetup

namespace Foliation.Curves.GlobalStep
open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace DivisorialValuationCoordinates

variable (D : DivisorialValuationCoordinates k K)

def toCoordinateField : D.coordinateValuationRing →+* D.coordinateField where
  toFun a := ⟨a, ((D.mem_coordinateValuationRing a).mp a.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance algebraCoordinateValuationRingCoordinateField : Algebra D.coordinateValuationRing D.coordinateField := D.toCoordinateField.toAlgebra

theorem coe_algebraMap_coordinateValuationRing_coordinateField (a : D.coordinateValuationRing) : ((algebraMap D.coordinateValuationRing D.coordinateField a : D.coordinateField) : K) = a := rfl

instance instIsScalarTowerCoordinateValuationRingCoordinateField : IsScalarTower D.coordinateValuationRing D.coordinateField K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance instFaithfulSMulCoordinateValuationRingCoordinateField : FaithfulSMul D.coordinateValuationRing D.coordinateField :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun a b h => Subtype.ext (show (a : K) = b from congrArg (fun w : D.coordinateField => (w : K)) h))

theorem mem_coordinateValuationRing_of_mem (x : K) (hF : x ∈ D.coordinateField) (hμ : 0 ≤ D.μ x) : x ∈ D.coordinateValuationRing := (D.mem_coordinateValuationRing x).mpr ⟨hF, hμ⟩

theorem ne_zero_of_val_eq_zero {x : K} (h : D.μ x = 0) : x ≠ 0 := by
  intro h0; rw [h0, AddValuation.map_zero] at h; exact WithTop.top_ne_zero h

instance isFractionRing_coordinateValuationRing : IsFractionRing D.coordinateValuationRing D.coordinateField := by
  apply IsFractionRing.of_field
  intro x
  by_cases hx : x = 0
  · exact ⟨0, 1, by simp [hx]⟩
  have hx' : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨e, P, T, hP, hT, he⟩ := D.eq_zpow_mul_div_of_mem_coordinateField x x.2 hx'
  have hTK := D.ne_zero_of_val_eq_zero hT
  have hs0 := D.s_ne_zero
  rcases le_or_gt 0 e with h | h
  · lift e to ℕ using h with m
    have h1 : D.s ^ m * aeval D.coordinates P ∈ D.coordinateValuationRing := D.mem_coordinateValuationRing_of_mem _
      (mul_mem (pow_mem D.s_mem_coordinateField m) (D.aeval_mem_coordinateField P))
      (by rw [D.μ.map_mul, hP, add_zero]; exact D.μ.map_pow _ _ ▸ nsmul_nonneg (by rw [D.val_s_eq_one]; norm_num) m)
    have h2 : aeval D.coordinates T ∈ D.coordinateValuationRing := D.mem_coordinateValuationRing_of_mem _ (D.aeval_mem_coordinateField T) (by rw [hT])
    refine ⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div, coe_algebraMap_coordinateValuationRing_coordinateField]
    rw [he, zpow_natCast]; field_simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, e = -(m : ℤ) := ⟨e.natAbs, by omega⟩
    have h1 : aeval D.coordinates P ∈ D.coordinateValuationRing := D.mem_coordinateValuationRing_of_mem _ (D.aeval_mem_coordinateField P) (by rw [hP])
    have h2 : D.s ^ m * aeval D.coordinates T ∈ D.coordinateValuationRing := D.mem_coordinateValuationRing_of_mem _
      (mul_mem (pow_mem D.s_mem_coordinateField m) (D.aeval_mem_coordinateField T))
      (by rw [D.μ.map_mul, hT, add_zero]; exact D.μ.map_pow _ _ ▸ nsmul_nonneg (by rw [D.val_s_eq_one]; norm_num) m)
    refine ⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div, coe_algebraMap_coordinateValuationRing_coordinateField]
    rw [he, hm, zpow_neg, zpow_natCast]; field_simp

theorem finiteDimensional_over_coordinateField (hfg : (⊤ : IntermediateField k K).FG) (b : Fin (D.n + 1) → K)
    (hb : IsTranscendenceBasis k b) : FiniteDimensional D.coordinateField K := by
  have hz : IsTranscendenceBasis k D.coordinates :=
    D.algebraicIndependent_coordinates.isTranscendenceBasis_of_lift_trdeg_le_of_finite hb.lift_cardinalMk_eq_trdeg.symm.le
  have : Algebra.IsAlgebraic D.coordinateField K := hz.isAlgebraic_field
  obtain ⟨S, hS⟩ := hfg
  have htop : IntermediateField.adjoin D.coordinateField (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (S : Set K) := by rw [hS]; trivial
    have hle : IntermediateField.adjoin k (S : Set K) ≤
        (IntermediateField.adjoin D.coordinateField (S : Set K)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (fun y hy => IntermediateField.subset_adjoin D.coordinateField _ hy)
    exact hle hx
  have hfd : FiniteDimensional D.coordinateField (IntermediateField.adjoin D.coordinateField (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  rw [htop] at hfd
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv

end DivisorialValuationCoordinates

end Foliation.Curves.GlobalStep
