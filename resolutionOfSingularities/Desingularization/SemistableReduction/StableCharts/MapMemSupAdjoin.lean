import Desingularization.SemistableReduction.StableCharts.PointComposeFamilyExtension
import Desingularization.SemistableReduction.StableCharts.CenteredPointClosedSets
import Desingularization.SemistableReduction.EquivariantFamilies.HenselizationTranscendenceDegree
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleTranscendenceDegree
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem map_mem_of_forall_mem_sup_adjoin {L₀ : IntermediateField k Ω} {s : Set Ω} (φ : (L₀ ⊔ adjoin k s : IntermediateField k Ω) →ₐ[k] Ω)
    (T : IntermediateField k Ω) (h1 : ∀ x (hx : x ∈ L₀), φ ⟨x, (le_sup_left : L₀ ≤ L₀ ⊔ adjoin k s) hx⟩ ∈ T)
    (h2 : ∀ x (hx : x ∈ s), φ ⟨x, (le_sup_right : adjoin k s ≤ L₀ ⊔ adjoin k s) (subset_adjoin k s hx)⟩ ∈ T) :
    ∀ x, φ x ∈ T := by
  let L := L₀ ⊔ adjoin k s
  let S' : Subfield L := T.toSubfield.comap (φ : L →+* Ω)
  let T0 : Subfield Ω := S'.map (L.val : L →+* Ω)
  have hk : ∀ c : k, algebraMap k Ω c ∈ T0 := fun c => by
    refine ⟨algebraMap k L c, ?_, rfl⟩
    show φ (algebraMap k L c) ∈ T
    rw [AlgHom.commutes]
    exact T.algebraMap_mem c
  let T' : IntermediateField k Ω :=
    { carrier := T0, mul_mem' := fun ha hb => T0.mul_mem ha hb, one_mem' := T0.one_mem,
      add_mem' := fun ha hb => T0.add_mem ha hb, zero_mem' := T0.zero_mem,
      algebraMap_mem' := hk, inv_mem' := fun _ hx => T0.inv_mem hx }
  have hL0 : L₀ ≤ T' := fun x hx => ⟨⟨x, _⟩, h1 x hx, rfl⟩
  have hs : adjoin k s ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact ⟨⟨x, _⟩, h2 x hx, rfl⟩
  intro x
  obtain ⟨g, hg, hgx⟩ := (sup_le hL0 hs) x.2
  have hgeq : g = x := Subtype.ext hgx
  rw [← hgeq]
  exact hg

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
