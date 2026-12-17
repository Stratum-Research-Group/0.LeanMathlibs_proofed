import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverComposita
import Foliation.AllRanks.Global.InvariantIdeals.FreenessAutomorphismTransport
import Foliation.AllRanks.Global.InvariantIdeals.AutomorphismTransportFixingBase

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

theorem goodCoverAutomorphismTransport' : GoodCoverAutomorphismTransport.{u} := by
  intro k E _ _ _ _ _ _ K _hK F σ A A₁ P c _hA _hKA hPA hgood
  have hmap : σ.toAlgHom.restrictScalars k = (σ.restrictScalars k).toAlgHom := AlgHom.ext fun _ => rfl
  have hσK : ∀ a ∈ K, (σ.restrictScalars k) a = a := fun a ha => σ.commutes ⟨a, ha⟩
  rw [hmap]
  obtain ⟨hadm, hpg1, hpg2⟩ := hgood
  have hPA₁ : P ⊆ A₁ := fun x hx => le_cover_of_isAdmissibleCover hadm (hPA hx)
  exact ⟨⟨isAdmissibleCover_map (σ.restrictScalars k) hadm, logDerivationsFreeOfRank_map K F (σ.restrictScalars k) hσK A₁ P hpg1,
    derivations_le_valuationRingIn_map_of_fixes K F (σ.restrictScalars k) hσK A₁ P hPA₁ hpg2⟩,
    fun hst => isIntegralClosureStable_map K F (σ.restrictScalars k) hσK A₁ P c hst⟩

end Foliation.AllRanks.Global.InvariantIdeals

namespace Foliation.AllRanks.Global.InvariantIdeals

theorem admissibleCoverCompositum : AdmissibleCoverCompositum.{u} := admissibleCoverCompositum'

theorem goodCoverAutomorphismTransport : GoodCoverAutomorphismTransport.{u} := goodCoverAutomorphismTransport'

end Foliation.AllRanks.Global.InvariantIdeals
