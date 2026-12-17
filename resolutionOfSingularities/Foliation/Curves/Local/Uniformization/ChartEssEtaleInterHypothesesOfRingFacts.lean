import Foliation.Curves.Local.Uniformization.ChartLocalRings
import Foliation.Curves.Local.Uniformization.ChartGaloisAction

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def chartRingAsLocalRingSubalgebra (c : TowerChart F T) (hPR : ∀ z ∈ chartLocalRing c, z ∈ c.stageRing T.numBlocks) : Subalgebra (chartLocalRing c) Ω where
  carrier := c.stageRing T.numBlocks
  mul_mem' := fun ha hb => (c.stageRing T.numBlocks).mul_mem ha hb
  add_mem' := fun ha hb => (c.stageRing T.numBlocks).add_mem ha hb
  algebraMap_mem' := fun p => hPR _ p.2

noncomputable def chartRingAsLocalRingSubalgebraEquiv (c : TowerChart F T) (hPR : ∀ z ∈ chartLocalRing c, z ∈ c.stageRing T.numBlocks) : chartRingAsLocalRingSubalgebra c hPR ≃+* c.stageRing T.numBlocks where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

section Conc

variable [CharZero k]

theorem chartEssEtaleInterHypotheses_of_ringFacts (c : TowerChart F T) (hreg : IsRegularLocalRing (chartLocalRing c))
    (hic : IsIntegrallyClosed (chartLocalRing c)) (hPK : ∀ z ∈ chartLocalRing c, z ∈ chartFunctionField c)
    (hfrac : ∀ z ∈ chartFunctionField c, ∃ a ∈ chartLocalRing c, ∃ b ∈ chartLocalRing c, b ≠ 0 ∧ z * b = a)
    (hPR : ∀ z ∈ chartLocalRing c, z ∈ c.stageRing T.numBlocks) (hKK : chartFunctionField c ≤ (chartGaloisField c).restrictScalars k)
    (hfin : FiniteDimensional (chartFunctionField c) (IntermediateField.extendScalars hKK))
    (hlocR : IsLocalRing (c.stageRing T.numBlocks)) (hicR : IsIntegrallyClosed (c.stageRing T.numBlocks))
    (hind : Algebra.LocalIndEtale (chartLocalRing c) (chartRingAsLocalRingSubalgebra c hPR))
    (hKR : ∀ x ∈ chartGaloisField c, ∃ a ∈ c.stageRing T.numBlocks, ∃ b ∈ c.stageRing T.numBlocks, b ≠ 0 ∧ x * b = a) : ChartEssEtaleInterHypotheses c := by
  classical
  let incl : chartLocalRing c →+* chartFunctionField c :=
    { toFun := fun p => ⟨p, hPK _ p.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (chartLocalRing c) (chartFunctionField c) := incl.toAlgebra
  have hinj : Function.Injective (algebraMap (chartLocalRing c) (chartFunctionField c)) := fun a b h =>
    Subtype.ext (congrArg (fun x : chartFunctionField c => (x : Ω)) h)
  have hfr : IsFractionRing (chartLocalRing c) (chartFunctionField c) := by
    refine ⟨fun ⟨p, hp⟩ => ?_, fun z => ?_, fun {x y} h => ⟨1, by simpa using hinj h⟩⟩
    · have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
      exact isUnit_iff_ne_zero.2 fun h0 => hp0 (hinj (by rw [h0, map_zero]))
    · obtain ⟨a, ha, b, hb, hb0, hz⟩ := hfrac z z.2
      have hbnz : (⟨b, hb⟩ : chartLocalRing c) ∈ nonZeroDivisors (chartLocalRing c) :=
        mem_nonZeroDivisors_of_ne_zero fun h => hb0 (congrArg Subtype.val h)
      exact ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hbnz⟩), Subtype.ext hz⟩
  have hst : IsScalarTower (chartLocalRing c) (chartFunctionField c) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hQ : Algebra ℚ (chartLocalRing c) := ((algebraMap k (chartLocalRing c)).comp (algebraMap ℚ k)).toAlgebra
  refine ⟨chartLocalRing c, chartFunctionField c, inferInstance, inferInstance, hreg, hic, hQ, inferInstance, _, hfr,
    inferInstance, inferInstance, hst, chartRingAsLocalRingSubalgebra c hPR, (chartRingAsLocalRingSubalgebraEquiv c hPR).symm.isLocalRing,
    IsIntegrallyClosed.of_equiv (chartRingAsLocalRingSubalgebraEquiv c hPR).symm, IntermediateField.extendScalars hKK, hfin,
    rfl, rfl, hind, fun x hx => hKR x hx⟩

end Conc

section Facts

theorem exists_frac_ring_of_mem_chartGaloisField {c : TowerChart F T} {G : Finset Ω} (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F)
    (h : DescentConditions c G) :
    ∀ x ∈ chartGaloisField c, ∃ a ∈ c.stageRing T.numBlocks, ∃ b ∈ c.stageRing T.numBlocks, b ≠ 0 ∧ x * b = a := by
  intro x hx
  obtain ⟨-, -, hfrac⟩ := finiteDimensional_isGalois_chartGaloisField hstd hC1 h
  have hx' : x ∈ IntermediateField.adjoin k (c.stageRing T.numBlocks : Set Ω) := hfrac hx
  rw [IntermediateField.mem_adjoin_iff_div] at hx'
  obtain ⟨r, hr, s, hs, rfl⟩ := hx'
  rw [Algebra.adjoin_eq] at hr hs
  by_cases hs0 : s = 0
  · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
    rw [hs0, div_zero, zero_mul]
  · exact ⟨r, hr, s, hs, hs0, div_mul_cancel₀ r hs0⟩

end Facts

end Foliation.Curves.Local.Uniformization
