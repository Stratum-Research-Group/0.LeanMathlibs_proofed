import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueFieldEquivOfFrame
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})

theorem subfieldEmbedding_injective : Function.Injective (subfieldEmbedding Z K1) :=
  Subtype.val_injective.comp Subtype.val_injective

include hK1 in
theorem subfieldEmbedding_mem_compositumClosureAdjoinRoot (c : K1) : subfieldEmbedding Z K1 c ∈ (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot :=
  (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot (subfieldEmbedding_mem_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c)

noncomputable def subfieldToAdjoinRoot : K1 →+* (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot :=
  (subfieldEmbedding Z K1).codRestrict (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot (subfieldEmbedding_mem_compositumClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1)

theorem coe_subfieldToAdjoinRoot (c : K1) : (subfieldToAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c : KK) = subfieldEmbedding Z K1 c := rfl

theorem exists_lift_of_isImageFixingIsometry {σ : (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot ≃+* (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot}
    (hσ : IsImageFixingIsometry (simpleRootSetup Z θ g hm hg1 hg0 hgd) σ) :
    ∃ τ : K1 →+* K1, ∀ c, subfieldEmbedding Z K1 (τ c) = σ (subfieldToAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c) := by
  set ψ := subfieldToAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1
  have hex : ∀ c : K1, ∃ c' : K1, subfieldEmbedding Z K1 c' = σ (ψ c) := by
    intro c
    have h := (hσ.kmap (ψ c) (subfieldEmbedding_mem_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c)).1
    rw [simpleRootSetup_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1] at h
    obtain ⟨c', hc', he⟩ := Subfield.mem_map.1 h
    exact ⟨⟨c', hc'⟩, he⟩
  choose τ hτ using hex
  have key : ∀ c c' : K1, subfieldEmbedding Z K1 c' = subfieldEmbedding Z K1 c → c' = c := fun c c' h => subfieldEmbedding_injective Z K1 h
  refine ⟨{ toFun := τ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hτ⟩
  · apply key; rw [hτ, map_one, map_one, map_one]; rfl
  · intro a b; apply key; rw [hτ, map_mul, map_mul, map_mul, hτ, hτ]; rfl
  · apply key; rw [hτ, map_zero, map_zero, map_zero]; rfl
  · intro a b; apply key; rw [hτ, map_add, map_add, map_add, hτ, hτ]; rfl

end ResidueFieldFrameSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
