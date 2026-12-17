import Desingularization.LogResolution.StableChartRefinement.CenteredPointAdjoinExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem inclusion_mk {S S' : Subalgebra k Ω} (h : S ≤ S') (z : Ω) (hz : z ∈ S) :
    Subalgebra.inclusion h ⟨z, hz⟩ = ⟨z, h hz⟩ :=
  Subtype.ext (by rw [Subalgebra.coe_inclusion])

theorem isInUnitBallOf_of_comp_inclusion {C C' : ValuationChart (normValuation Ω) L} (hT : IsToricRefinement C C') (h : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a)
    (π π' : centerSubalgebraSupAdjoin C' a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin C' a) C'.x π) (hπ' : IsCentredPoint (centerSubalgebraSupAdjoin C' a) C'.x π')
    (hS : IsInUnitBallOf C.x (π.comp (Subalgebra.inclusion h)) (π'.comp (Subalgebra.inclusion h))) :
    IsInUnitBallOf C'.x π π' := by
  have hxS : ∀ j, C.x j ∈ centerSubalgebraSupAdjoin C' a := fun j => h (centerRing_le_centerSubalgebraAdjoin C (C.x_mem j).1)
  have hrc : ∀ j, ‖π' ⟨C.x j, hxS j⟩ - π ⟨C.x j, hxS j⟩‖ < ‖π ⟨C.x j, hxS j⟩‖ := fun j => by
    have := hS.2 j ⟨C.x j, centerRing_le_centerSubalgebraAdjoin C (C.x_mem j).1⟩ rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclusion_mk] at this
    exact this
  have hx2 : ∀ i (f : centerSubalgebraSupAdjoin C' a), (f : Ω) = C'.x i → ‖π' f - π f‖ < ‖π f‖ := by
    intro i f hf
    obtain ⟨α, hα⟩ := hT.2.1 i
    exact norm_sub_lt_norm_of_eq_prod_zpow C.x hxS (monomialCoords_ne_zero C) π π' hrc α f (by rw [hf, hα]; rfl)
  refine ⟨?_, hx2⟩
  have hb : ∀ f, ‖π f‖ ≤ 1 := fun f => (hπ.1 f).1
  have hb' : ∀ f, ‖π' f‖ ≤ 1 := fun f => (hπ'.1 f).1
  obtain ⟨θ₀, hθ₀, hS1⟩ := hS.1
  have hm : ∀ i, C'.x i ∈ centerSubalgebraSupAdjoin C' a := fun i => centerRing_le_centerSubalgebraAdjoin C' (C'.x_mem i).1
  let θ : ℝ≥0 := θ₀.toNNReal ⊔ Finset.univ.sup fun i => ‖π' ⟨_, hm i⟩ - π ⟨_, hm i⟩‖₊
  have hθ : θ < 1 := sup_lt_iff.2 ⟨Real.toNNReal_lt_one.2 hθ₀, (Finset.sup_lt_iff one_pos).2 fun i _ =>
    NNReal.coe_lt_one.1 (lt_of_lt_of_le (hx2 i ⟨_, hm i⟩ rfl) (hb _))⟩
  have h1 : centerSubalgebraSupAdjoin C a ≤ closeSubalgebra π π' hb hb' θ := fun z hz => ⟨h hz, by
    have := hS1 ⟨z, hz⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, inclusion_mk] at this
    exact this.trans ((Real.le_coe_toNNReal θ₀).trans (NNReal.coe_le_coe.2 le_sup_left))⟩
  have h2 : Algebra.adjoin k (Set.range C'.x) ≤ closeSubalgebra π π' hb hb' θ := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨hm i, NNReal.coe_le_coe.2 (le_sup_of_le_right
      (Finset.le_sup (f := fun i => ‖π' ⟨_, hm i⟩ - π ⟨_, hm i⟩‖₊) (Finset.mem_univ i)))⟩)
  refine ⟨θ, NNReal.coe_lt_one.2 hθ, fun f => ?_⟩
  have hz : (f : Ω) ∈ centerSubalgebra (normValuation Ω) (centerSubalgebraSupAdjoin C a ⊔ Algebra.adjoin k (Set.range C'.x)) := by
    rw [← centerSubalgebraAdjoin_eq_of_eq_centerSubalgebra_sup _ hT.2.2.2.2]; exact f.2
  obtain ⟨_, hlt⟩ := mem_closeSubalgebra_of_mem_centerSubalgebra (inv_mem_centerSubalgebraAdjoin_of_norm_eq_one (a := a) C') π π' hb hb' θ _ (centerSubalgebra_mono (sup_le h1 h2) hz)
  exact hlt

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
