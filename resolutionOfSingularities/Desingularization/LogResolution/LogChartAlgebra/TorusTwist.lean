import Desingularization.LogResolution.LogChartAlgebra.Characters
open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.NormalizationInvariant
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels DirectSum
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j)

instance instGradedMonoidPieces : SetLike.GradedMonoid G.pc where
  one_mem := G.one
  mul_mem := fun i i' _ _ hx hy => G.mul i i' _ _ hx hy

abbrev GradedDirectSum := ⨁ l, G.pc l

def coeRingHom : GradedDirectSum G →+* K := DirectSum.coeRingHom G.pc

theorem coeRingHom_of (l : Fin j → ℤ) (y : G.pc l) : coeRingHom G (of (fun l => G.pc l) l y) = y :=
  DirectSum.coeRingHom_of _ _ _

theorem coeRingHom_injective : Function.Injective (coeRingHom G) := by
  have e : ∀ x, coeRingHom G x = DirectSum.coeLinearMap G.pc x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of l y => rw [coeRingHom_of, coeLinearMap_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hinj : Function.Injective (DirectSum.coeLinearMap G.pc) := G.indep.dfinsupp_lsum_injective
  intro x y h
  apply hinj
  rw [← e, ← e, h]

theorem exists_coeRingHom_eq_of_mem_iSup {x : K} (hx : x ∈ ⨆ l, G.pc l) : ∃ r, coeRingHom G r = x := by
  refine Submodule.iSup_induction G.pc (motive := fun x => ∃ r, coeRingHom G r = x) hx
    (fun l x hx => ⟨of (fun l => G.pc l) l ⟨x, hx⟩, coeRingHom_of _ _ _⟩) ⟨0, map_zero _⟩ ?_
  rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, map_add _ _ _⟩

instance instIsDomainGradedDirectSum : IsDomain (GradedDirectSum G) := Function.Injective.isDomain (coeRingHom G) (coeRingHom_injective G)

instance instAlgebraGradedDirectSum : Algebra (GradedDirectSum G) K := (coeRingHom G).toAlgebra

theorem algebraMap_eq : algebraMap (GradedDirectSum G) K = coeRingHom G := rfl

instance instIsFractionRingGradedDirectSum : IsFractionRing (GradedDirectSum G) K := by
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [coeRingHom_injective G h]⟩⟩
  · have : (y : GradedDirectSum G) ≠ 0 := nonZeroDivisors.ne_zero y.2
    exact IsUnit.mk0 _ (by rw [algebraMap_eq]; exact (map_ne_zero_iff _ (coeRingHom_injective G)).2 this)
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac z
    obtain ⟨a', rfl⟩ := exists_coeRingHom_eq_of_mem_iSup G ha
    obtain ⟨b', rfl⟩ := exists_coeRingHom_eq_of_mem_iSup G hb
    have hb' : b' ≠ 0 := fun h => hb0 (by rw [h, map_zero])
    refine ⟨⟨a', ⟨b', mem_nonZeroDivisors_of_ne_zero hb'⟩⟩, ?_⟩
    simp only [algebraMap_eq]
    exact div_mul_cancel₀ _ hb0

end Desingularization.LogResolution.BirationalAlgebra.NormalizationInvariant
