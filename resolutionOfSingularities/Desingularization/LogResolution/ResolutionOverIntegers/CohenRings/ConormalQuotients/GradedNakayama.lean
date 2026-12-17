import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.SymmetricAlgebraRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.GradedIdempotentSplitting
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.GradedIdempotentLifting
universe u
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem gradedNakayama : GradedNakayama.{u} := by
  intro Λ _ _ r N M _ w I J hI hJ hJI hIleSupSq
  classical
  obtain ⟨GI, hIeq, hIh⟩ := hI
  obtain ⟨GJ, hJeq, hJh⟩ := hJ
  have hIH : I.IsHomogeneous (weightedHomogeneousSubmodule Λ w) := hIeq ▸ isHomogeneous_span w hIh
  have hJH : J.IsHomogeneous (weightedHomogeneousSubmodule Λ w) := hJeq ▸ isHomogeneous_span w hJh
  let Nm : Submodule (PresentationRing Λ r N) (PresentationRing Λ r N ⧸ J) := Submodule.map (Submodule.mkQ J) I
  have hfg : Nm.FG := (IsNoetherian.noetherian I).map _
  have hle : Nm ≤ I • Nm := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hIleSupSq hx)
    have hb' : b ∈ I • (I : Submodule (PresentationRing Λ r N) (PresentationRing Λ r N)) := by
      rw [pow_two] at hb; exact hb
    have : Submodule.mkQ J (a + b) = Submodule.mkQ J b := by
      rw [map_add, Submodule.mkQ_apply J a, (Submodule.Quotient.mk_eq_zero J).2 ha, zero_add]
    rw [this, ← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem hb'
  obtain ⟨δ', hδ'1, hδ'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I Nm hfg hle
  have hδJ : ∀ x ∈ I, δ' * x ∈ J := by
    intro x hx
    have := hδ' _ (Submodule.mem_map_of_mem hx)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at this
    exact this
  refine ⟨weightedHomogeneousComponent w 0 δ',
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_, ?_⟩
  · have h1 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.GradedIdempotentLifting.weightedHomogeneousComponent_mem w hIH hδ'1 0
    have h2 : weightedHomogeneousComponent w 0 (1 : PresentationRing Λ r N) = 1 := by
      rw [← coe_decompose_eq_weightedHomogeneousComponent, DirectSum.decompose_of_mem_same _ SetLike.GradedOne.one_mem]
    rwa [map_sub, h2] at h1
  · intro x hx
    have hx' := DirectSum.sum_support_decompose (weightedHomogeneousSubmodule Λ w) x
    rw [← hx', Finset.mul_sum]
    refine J.sum_mem fun e _ => ?_
    rw [coe_decompose_eq_weightedHomogeneousComponent]
    have hg : IsWeightedHomogeneous w (weightedHomogeneousComponent w e x) e :=
      weightedHomogeneousComponent_isWeightedHomogeneous _ _
    rw [← weightedHomogeneousComponent_mul_right w hg δ' (0 + e) 0 rfl]
    exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.GradedIdempotentLifting.weightedHomogeneousComponent_mem w hJH (hδJ _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.GradedIdempotentLifting.weightedHomogeneousComponent_mem w hIH hx e)) _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
