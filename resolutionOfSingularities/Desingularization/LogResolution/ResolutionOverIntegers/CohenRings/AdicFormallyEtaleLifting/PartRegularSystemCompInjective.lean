import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.RegularQuotientKernel
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

universe u

theorem partRegularSystemCompInjective : PartRegularSystemCompInjective.{u} := by
  intro R _ _ n m a e he ha
  classical
  refine ⟨fun j => ha.1 (e j), fun c hc j => ?_⟩
  let c' : Fin n → R := fun i => if h : ∃ j, e j = i then c h.choose else 0
  have hc'e : ∀ j, c' (e j) = c j := by
    intro j
    have h : ∃ j', e j' = e j := ⟨j, rfl⟩
    simp only [c', dif_pos h]
    exact congrArg c (he h.choose_spec)
  have hsum : (∑ i, c' i * a i) = ∑ j, c j * (a ∘ e) j := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (fun i _ hi => by
      have h : ¬ ∃ j, e j = i := fun ⟨j, hj⟩ => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      simp only [c', dif_neg h, zero_mul])]
    rw [Finset.sum_image (fun x _ y _ hxy => he hxy)]
    simp only [hc'e, Function.comp_apply]
  have := ha.2 c' (hsum ▸ hc) (e j)
  rwa [hc'e] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
