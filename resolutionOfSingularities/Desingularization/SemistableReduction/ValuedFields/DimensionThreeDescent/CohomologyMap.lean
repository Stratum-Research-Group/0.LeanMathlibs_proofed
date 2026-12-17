import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.RamificationIndex
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace CompletionRamification
variable (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})

theorem map_injective : Function.Injective (forwardMap Z K1) :=
  Subtype.val_injective.comp Subtype.val_injective

include hK1 in
theorem map_mem_cohomology (c : K1) : forwardMap Z K1 c ∈ (mkScalar Z θ g hm hg1 hg0 hgd).subgroup :=
  (mkScalar Z θ g hm hg1 hg0 hgd).intermediate_le_ambient (map_mem Z θ g hm hg1 hg0 hgd K1 hK1 c)

noncomputable def backwardMap : K1 →+* (mkScalar Z θ g hm hg1 hg0 hgd).subgroup :=
  (forwardMap Z K1).codRestrict (mkScalar Z θ g hm hg1 hg0 hgd).subgroup (map_mem_cohomology Z θ g hm hg1 hg0 hgd K1 hK1)

theorem inverseMap_coe (c : K1) : (backwardMap Z θ g hm hg1 hg0 hgd K1 hK1 c : KK) = forwardMap Z K1 c := rfl

theorem exists_automorphism {σ : (mkScalar Z θ g hm hg1 hg0 hgd).subgroup ≃+* (mkScalar Z θ g hm hg1 hg0 hgd).subgroup}
    (hσ : GaloisData (mkScalar Z θ g hm hg1 hg0 hgd) σ) :
    ∃ τ : K1 →+* K1, ∀ c, forwardMap Z K1 (τ c) = σ (backwardMap Z θ g hm hg1 hg0 hgd K1 hK1 c) := by
  set ψ := backwardMap Z θ g hm hg1 hg0 hgd K1 hK1
  have hex : ∀ c : K1, ∃ c' : K1, forwardMap Z K1 c' = σ (ψ c) := by
    intro c
    have h := (hσ.kmap (ψ c) (map_mem Z θ g hm hg1 hg0 hgd K1 hK1 c)).1
    rw [span_kernel Z θ g hm hg1 hg0 hgd K1 hK1] at h
    obtain ⟨c', hc', he⟩ := Subfield.mem_map.1 h
    exact ⟨⟨c', hc'⟩, he⟩
  choose τ hτ using hex
  have key : ∀ c c' : K1, forwardMap Z K1 c' = forwardMap Z K1 c → c' = c := fun c c' h => map_injective Z K1 h
  refine ⟨{ toFun := τ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hτ⟩
  · apply key; rw [hτ, map_one, map_one, map_one]; rfl
  · intro a b; apply key; rw [hτ, map_mul, map_mul, map_mul, hτ, hτ]; rfl
  · apply key; rw [hτ, map_zero, map_zero, map_zero]; rfl
  · intro a b; apply key; rw [hτ, map_add, map_add, map_add, hτ, hτ]; rfl

end CompletionRamification

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
