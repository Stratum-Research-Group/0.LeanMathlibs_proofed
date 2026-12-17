import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemCompInjective
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

universe u

theorem nakayamaSpanEqOfInfLeMul : NakayamaSpanEqOfInfLeMul.{u} := by
  intro Q _ _ _ I J n f hJ hfI hI hInfLe
  refine le_antisymm (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hfI i)) ?_
  have hle : I ≤ spanRange f ⊔ J • I := by
    intro x hx
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hI hx)
    have huI : u ∈ I := (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hfI i)) hu
    have hvI : v ∈ I := by
      have : v = x - u := by rw [← huv]; ring
      rw [this]; exact Ideal.sub_mem _ hx huI
    rw [Ideal.smul_eq_mul, ← huv]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right (hInfLe ⟨hvI, hv⟩))
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (hJ.trans (maximalIdeal_le_jacobson ⊥)) hle

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
