import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.UnitCharacters

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsHomogeneous
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

instance instGradedMonoidPiece : SetLike.GradedMonoid G.pc where
  one_mem := G.one
  mul_mem := fun i i' _ _ hx hy => G.mul i i' _ _ hx hy

abbrev DirectSumPieces := ⨁ l, G.pc l

def inclusion : DirectSumPieces G →+* K := DirectSum.coeRingHom G.pc

theorem inclusion_of (l : Fin j → ℤ) (y : G.pc l) : inclusion G (of (fun l => G.pc l) l y) = y :=
  coeRingHom_of _ _ _

theorem inclusion_injective : Function.Injective (inclusion G) := by
  have e : ∀ x, inclusion G x = DirectSum.coeLinearMap G.pc x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of l y => rw [inclusion_of, coeLinearMap_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hinj : Function.Injective (DirectSum.coeLinearMap G.pc) :=
    G.indep.dfinsupp_lsum_injective
  intro x y h
  apply hinj
  rw [← e, ← e, h]

theorem exists_inclusion_eq_of_mem_iSup {x : K} (hx : x ∈ ⨆ l, G.pc l) : ∃ r, inclusion G r = x := by
  refine Submodule.iSup_induction G.pc (motive := fun x => ∃ r, inclusion G r = x) hx
    (fun l x hx => ⟨of (fun l => G.pc l) l ⟨x, hx⟩, inclusion_of _ _ _⟩) ⟨0, map_zero _⟩ ?_
  rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, map_add _ _ _⟩

instance instIsDomainDirectSumPieces : IsDomain (DirectSumPieces G) := Function.Injective.isDomain (inclusion G) (inclusion_injective G)

instance instAlgebraDirectSumPieces : Algebra (DirectSumPieces G) K := (inclusion G).toAlgebra

theorem algebraMap_eq_inclusion : algebraMap (DirectSumPieces G) K = inclusion G := rfl

instance instIsFractionRingDirectSumPieces : IsFractionRing (DirectSumPieces G) K := by
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [inclusion_injective G h]⟩⟩
  · have : (y : DirectSumPieces G) ≠ 0 := nonZeroDivisors.ne_zero y.2
    exact IsUnit.mk0 _ (by rw [algebraMap_eq_inclusion]; exact (map_ne_zero_iff _ (inclusion_injective G)).2 this)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac z
    obtain ⟨a', rfl⟩ := exists_inclusion_eq_of_mem_iSup G ha
    obtain ⟨b', rfl⟩ := exists_inclusion_eq_of_mem_iSup G hb
    have hb' : b' ≠ 0 := fun h => hb0 (by rw [h, map_zero])
    refine ⟨⟨a', ⟨b', mem_nonZeroDivisors_of_ne_zero hb'⟩⟩, ?_⟩
    simp only [algebraMap_eq_inclusion]
    exact div_mul_cancel₀ _ hb0

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsHomogeneous
