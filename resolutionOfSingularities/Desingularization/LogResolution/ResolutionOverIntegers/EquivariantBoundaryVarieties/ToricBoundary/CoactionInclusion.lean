import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TorusCoaction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

variable (G : TorusGrading k K j)

theorem eq_zero_of_sum_eq_zero_of_mem_piece {ι : Type*} (s : Finset ι) (deg : ι → (Fin j → ℤ)) (y : ι → K) (hinj : Set.InjOn deg s)
    (hy : ∀ i ∈ s, y i ∈ G.pc (deg i)) (h0 : ∑ i ∈ s, y i = 0) : ∀ i ∈ s, y i = 0 := by
  classical
  set r : HomogeneousDirectSum G := ∑ i ∈ s.attach, of (fun l => G.pc l) (deg i) ⟨y i, hy i i.2⟩ with hr
  have hr0 : r = 0 := by
    apply coeRingHom_injective G
    rw [map_zero, hr, map_sum]
    simp only [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.coeRingHom_of]
    rw [Finset.sum_attach s (fun i => y i)]
    exact h0
  intro i0 hi0
  have e1 : ((r (deg i0) : G.pc _) : K) = y i0 := by
    rw [hr, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    simp only [of_apply_coe]
    rw [Finset.sum_eq_single ⟨i0, hi0⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e
      apply hb
      exact Subtype.ext (hinj b.2 hi0 e)
    · intro h
      exact absurd (Finset.mem_attach _ _) h
  rw [← e1, hr0]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
