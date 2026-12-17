import Foliation.Curves.GaloisCharts.ResolutionLiftOfAutomorphism

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem resolutionLocalRingsAutStable : ResolutionLocalRingsAutStable.{u} := by
  intro R hR k L _ _ _ _ Dd hD hF _ σ hσ O hO
  have := ruleResolutionSeq_isIntegral_top R k Dd hD hR.1
  obtain ⟨y, rfl⟩ := (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF O).1 hO
  have hσ' := subalgebra_map_symm_eq_of_map_eq Dd σ hσ
  obtain ⟨τ, hτ⟩ := exists_resolutionTop_lift_of_algEquiv R k Dd hD hR.2.1 σ.symm hσ'
  refine (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF _).2 ⟨τ.hom y, ?_⟩
  have h := resolutionTopModel_pt_lift_map R hR.1 k Dd hD hF σ.symm hσ' τ hτ y
  rw [← h, Subalgebra.map_map]
  apply SetLike.coe_injective
  rw [Subalgebra.coe_map]
  ext z
  simp

end Foliation.Curves.GaloisCharts
