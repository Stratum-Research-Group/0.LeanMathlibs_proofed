import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusVarietyWithSameBoundary
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialArithmetic
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DimensionFormula
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DimensionFormulaAtPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularLocalRingOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartRingConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
universe u

namespace GlobalDimensionFormula
open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_regularSystemOfParameters_of_one_mem (π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R] (h1 : (1 : K) ∈ π R)
    (C : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R (π R)) :
    ∃ (m : ℕ) (z : Fin m → R), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧
      ringKrullDim R = m := by
  obtain ⟨r, c, e, Q, y, -, -, gen, mem, yR, maxl, -, dim, -, inj, bdry⟩ := C
  obtain ⟨a₀, ha₀, hord, hrad⟩ := bdry
  have hone : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (π R) :=
    ⟨R.one_mem, 0, by rw [pow_zero]; exact Submodule.subset_span h1⟩
  rw [hrad] at hone
  obtain ⟨-, n0, hn0⟩ := hone
  rw [one_pow] at hn0
  obtain ⟨s, hs, hs1⟩ := (RegularMonomialCoordinates.mem_spanIn_singleton R (RegularMonomialCoordinates.laurentMonomial e a₀) 1).1 hn0
  have hinv0 : (RegularMonomialCoordinates.laurentMonomial e a₀)⁻¹ ∈ R := by
    rw [(eq_inv_of_mul_eq_one_left hs1.symm).symm]; exact hs
  have hne : ∀ a, RegularMonomialCoordinates.laurentMonomial e a ≠ 0 := fun a => Units.ne_zero _
  have hU : ∀ a ∈ Q, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (RegularMonomialCoordinates.laurentMonomial e a) := by
    intro a ha
    obtain ⟨n, hn⟩ := hord a ha
    have key : RegularMonomialCoordinates.laurentMonomial e (n • a₀ - a) * RegularMonomialCoordinates.laurentMonomial e a = RegularMonomialCoordinates.laurentMonomial e a₀ ^ n := by
      rw [← RegularMonomialCoordinates.laurentMonomial_add, sub_add_cancel, RegularMonomialCoordinates.laurentMonomial_nsmul]
    have hi : (RegularMonomialCoordinates.laurentMonomial e a)⁻¹ = RegularMonomialCoordinates.laurentMonomial e (n • a₀ - a) * ((RegularMonomialCoordinates.laurentMonomial e a₀)⁻¹) ^ n := by
      rw [inv_pow, ← key, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hne _), one_mul]
    refine ⟨mem a ha, hne a, ?_⟩
    rw [hi]
    exact R.mul_mem (mem _ hn) (R.pow_mem hinv0 n)
  have hQ : ∀ a ∈ Q, a = 0 := by
    intro a ha
    refine inj a ha 0 Q.zero_mem (RegularMonomialCoordinates.laurentMonomial e a) (hU a ha) ?_
    show RegularMonomialCoordinates.laurentMonomial e a = RegularMonomialCoordinates.laurentMonomial e a * RegularMonomialCoordinates.laurentMonomial e 0
    rw [RegularMonomialCoordinates.laurentMonomial_zero, mul_one]
  have htop : (⊤ : AddSubgroup (Fin r → ℤ)) ≤ ⊥ := by
    rw [← gen]
    exact (AddSubgroup.closure_le _).2 fun a ha => (AddSubgroup.mem_bot).2 (hQ a ha)
  have hr0 : r = 0 := by
    by_contra hr
    have h := (AddSubgroup.mem_bot).1 (htop (AddSubgroup.mem_top (fun _ => (1 : ℤ))))
    have := congrFun h ⟨0, Nat.pos_of_ne_zero hr⟩
    simp at this
  refine ⟨c, fun i => ⟨y i, yR i⟩, ?_, by rw [dim, hr0, zero_add]⟩
  have hE : {f : K | ∃ a ∈ Q, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, ha, ha0, -⟩
    exact ha0 (hQ a ha)
  rw [hE, Set.empty_union] at maxl
  have hy : Set.range y = ((↑) : R → K) '' Set.range (fun i => (⟨y i, yR i⟩ : R)) := by
    rw [← Set.range_comp]; rfl
  have himg : ((↑) : R → K) '' (Ideal.span (Set.range fun i => (⟨y i, yR i⟩ : R)) : Set R) =
      ((↑) : R → K) '' (IsLocalRing.maximalIdeal R : Set R) := by
    rw [← RegularMonomialCoordinates.spanIn_image_coe, ← hy, ← RegularMonomialCoordinates.nonUnitsIn_eq_image_maximalIdeal]
    exact maxl.symm
  exact SetLike.coe_injective (Set.image_injective.2 Subtype.coe_injective himg)

end GlobalDimensionFormula

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GlobalDimensionFormula in
theorem existsTorusVarietyWithSameBoundary (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : ExistsTorusVarietyWithSameBoundary κ := by
  intro K _ _ j F
  let G' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading κ K j := ⟨F.G.pc, F.G.one, F.G.mul, F.G.inv, F.G.indep, F.G.frac⟩
  have hvar : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsNormalSeparatedVariety F.X := F.var
  refine ⟨⟨F.X, G', F.π, hvar, F.inv, F.idl, F.πinv, ?_⟩, rfl, rfl, fun l => rfl⟩
  intro R hR h1
  have := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.LocalRingPoints.isLocalRing_of_mem hvar hR
  obtain ⟨C⟩ := F.reg R hR h1
  obtain ⟨m, z, hspan, hdim⟩ := exists_regularSystemOfParameters_of_one_mem F.π R h1 C
  have : IsNoetherianRing R :=
    ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties κ).pt (Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.LocalRingPoints.isPoint_of_mem hvar hR)).2.2.2.1
  have : IsRegularLocalRing R := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R ?_
    rw [hdim, ← hspan]
    have h := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range z)
    have h2 : (Set.range z).ncard ≤ m := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
    exact_mod_cast h.trans h2
  exact Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.goodOfRegularOfOneMem_of_sncIffRegularMonomialBoundary κ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartConditions.strictNormalCrossingsRegular κ) K F.X F.π hvar R hR inferInstance h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
