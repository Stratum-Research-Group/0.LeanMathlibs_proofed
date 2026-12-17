import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TorusCharacter
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations DirectSum
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

instance instGradedMonoid : SetLike.GradedMonoid G.pc where
  one_mem := G.one
  mul_mem := fun i i' _ _ hx hy => G.mul i i' _ _ hx hy

abbrev DirectSumRing := ⨁ l, G.pc l

def directSumInclusion : DirectSumRing G →+* K := DirectSum.coeRingHom G.pc

theorem directSumInclusion_of (l : Fin j → ℤ) (y : G.pc l) : directSumInclusion G (of (fun l => G.pc l) l y) = y :=
  coeRingHom_of _ _ _

theorem directSumInclusion_injective : Function.Injective (directSumInclusion G) := by
  have e : ∀ x, directSumInclusion G x = DirectSum.coeLinearMap G.pc x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of l y => rw [directSumInclusion_of, coeLinearMap_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hinj : Function.Injective (DirectSum.coeLinearMap G.pc) := G.indep.dfinsupp_lsum_injective
  intro x y h
  apply hinj
  rw [← e, ← e, h]

theorem exists_directSumInclusion_eq_of_mem_iSup {x : K} (hx : x ∈ ⨆ l, G.pc l) : ∃ r, directSumInclusion G r = x := by
  refine Submodule.iSup_induction G.pc (motive := fun x => ∃ r, directSumInclusion G r = x) hx
    (fun l x hx => ⟨of (fun l => G.pc l) l ⟨x, hx⟩, directSumInclusion_of _ _ _⟩) ⟨0, map_zero _⟩ ?_
  rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, map_add _ _ _⟩

instance instIsDomainDirectSumRing : IsDomain (DirectSumRing G) := Function.Injective.isDomain (directSumInclusion G) (directSumInclusion_injective G)

instance instAlgebraDirectSumRing : Algebra (DirectSumRing G) K := (directSumInclusion G).toAlgebra

theorem algebraMap_eq_directSumInclusion : algebraMap (DirectSumRing G) K = directSumInclusion G := rfl

instance instIsFractionRingDirectSumRing : IsFractionRing (DirectSumRing G) K := by
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [directSumInclusion_injective G h]⟩⟩
  · have : (y : DirectSumRing G) ≠ 0 := nonZeroDivisors.ne_zero y.2
    exact IsUnit.mk0 _ (by rw [algebraMap_eq_directSumInclusion]; exact (map_ne_zero_iff _ (directSumInclusion_injective G)).2 this)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac z
    obtain ⟨a', rfl⟩ := exists_directSumInclusion_eq_of_mem_iSup G ha
    obtain ⟨b', rfl⟩ := exists_directSumInclusion_eq_of_mem_iSup G hb
    have hb' : b' ≠ 0 := fun h => hb0 (by rw [h, map_zero])
    refine ⟨⟨a', ⟨b', mem_nonZeroDivisors_of_ne_zero hb'⟩⟩, ?_⟩
    simp only [algebraMap_eq_directSumInclusion]
    exact div_mul_cancel₀ _ hb0

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationInvariant
