import Desingularization.SemistableReduction.StableCharts.ProductChartCenteredPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace UnitBallLifting
namespace UnitTimesMonomial
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem inclusion_mk {S S' : Subalgebra k Ω} (h : S ≤ S') (z : Ω) (hz : z ∈ S) :
    Subalgebra.inclusion h ⟨z, hz⟩ = ⟨z, h hz⟩ :=
  Subtype.ext (by rw [Subalgebra.coe_inclusion])

theorem inUnitBallOf_of_comp_inclusion {C C' : MonomialChart (normValuation Ω) L} (hT : IsToricRefinement C C') (h : productChartRing C a ≤ productChartRing C' a)
    (π π' : productChartRing C' a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing C' a) C'.x π) (hπ' : IsCentredPoint (productChartRing C' a) C'.x π')
    (hS : InUnitBallOf C.x (π.comp (Subalgebra.inclusion h)) (π'.comp (Subalgebra.inclusion h))) :
    InUnitBallOf C'.x π π' := by
  have hxS : ∀ j, C.x j ∈ productChartRing C' a := fun j => h (localRing_le_productChartRing C (C.x_mem j).1)
  have hrc : ∀ j, ‖π' ⟨C.x j, hxS j⟩ - π ⟨C.x j, hxS j⟩‖ < ‖π ⟨C.x j, hxS j⟩‖ := fun j => by
    have key := hS.2 j ⟨C.x j, localRing_le_productChartRing C (C.x_mem j).1⟩ rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclusion_mk] at key
    exact key
  have hx2 : ∀ i (f : productChartRing C' a), (f : Ω) = C'.x i → ‖π' f - π f‖ < ‖π f‖ := by
    intro i f hf
    obtain ⟨α, hα⟩ := hT.2.1 i
    exact norm_map_sub_map_lt_of_eq_prod_zpow C.x hxS (monomialCoordinates_ne_zero C) π π' hrc α f (by rw [hf, hα]; rfl)
  refine ⟨?_, hx2⟩
  have hb : ∀ f, ‖π f‖ ≤ 1 := fun f => (hπ.1 f).1
  have hb' : ∀ f, ‖π' f‖ ≤ 1 := fun f => (hπ'.1 f).1
  have h1 : productChartRing C a ≤ closeSubalgebra π π' hb hb' := fun z hz => ⟨h hz, by
    have key := hS.1 ⟨z, hz⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclusion_mk] at key
    exact key⟩
  have h2 : Algebra.adjoin k (Set.range C'.x) ≤ closeSubalgebra π π' hb hb' := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    have hm : C'.x i ∈ productChartRing C' a := localRing_le_productChartRing C' (C'.x_mem i).1
    exact ⟨hm, lt_of_lt_of_le (hx2 i ⟨_, hm⟩ rfl) (hb _)⟩)
  intro f
  have hz : (f : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) (productChartRing C a ⊔ Algebra.adjoin k (Set.range C'.x)) := by
    rw [← productChartRing_eq_centerSubalgebra_sup _ hT.2.2.2.2]; exact f.2
  obtain ⟨_, hlt⟩ := mem_closeSubalgebra_of_mem_centerSubalgebra (inv_mem_productChartRing_of_norm_eq_one (a := a) C') π π' hb hb' _ (localizationAtCenterSubalgebra_mono (sup_le h1 h2) hz)
  exact hlt

end
end UnitTimesMonomial
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
