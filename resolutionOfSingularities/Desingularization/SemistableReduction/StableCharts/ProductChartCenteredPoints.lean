import Desingularization.SemistableReduction.StableCharts.ToricRefinementCenteredPoints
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

theorem exists_isCentredPoint_extension_productChartRing (hTP : PointsExtendToToricRefinement k Ω) (hP1 : ExistsProductChart k Ω) (C C' : MonomialChart (normValuation Ω) L) (hT : IsToricRefinement C C')
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (h : productChartRing C a ≤ productChartRing C' a) (ρ : productChartRing C a →ₐ[k] Ω) (hρ : IsCentredPoint (productChartRing C a) C.x ρ) :
    ∃ π' : productChartRing C' a →ₐ[k] Ω, IsCentredPoint (productChartRing C' a) C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = ρ := by
  obtain ⟨hLE, hxm, ⟨hrT, hcT, -, hyT⟩, ⟨hsT, hWCoordMem⟩, hCR⟩ := hT
  obtain ⟨D, hDR, ⟨hr, hc, hx, hy⟩, e, heW⟩ := hP1 L C N a hG
  obtain ⟨D', hD'R, ⟨hr', hc', hx', hy'⟩, e', he'W⟩ := hP1 L C' N a hG
  have hRR : D.R ≤ D'.R := by rw [hDR, hD'R]; exact h
  let σ : Fin D'.s → Fin D.s := fun l => e.symm (Sum.map (Fin.cast hsT) id (e' l))
  have hσ : ∀ l, D.W (σ l) = D'.W l := by
    intro l
    rw [heW, he'W]
    simp only [σ, Equiv.apply_symm_apply]
    generalize e' l = t
    rcases t with j | i
    · simp [hWCoordMem j]
    · rfl
  let D'' := withResidueBasis D D' hRR σ hσ
  have hD''R : D''.R = productChartRing C' a := hD'R
  have hr'' : D''.r = C'.r := hr'
  have hD'x : ∀ i, D''.x i = C'.x (Fin.cast hr'' i) := hx'
  have hfx : D''.x = fun i => C'.x (Fin.cast hr'' i) := funext hD'x
  have hTR : IsToricRefinement D D'' := by
    refine ⟨⟨⟨?_, fun f hf => ?_⟩, fun i => ?_⟩, fun i => ?_,
      ⟨rfl, hc'.trans (hcT.trans hc.symm), fun i => rfl, fun j => ?_⟩, ⟨rfl, fun l => rfl⟩, ?_⟩
    · rw [hDR, hD''R]; exact h
    · rw [hD''R] at hf
      obtain ⟨b, hb, hm, hfb⟩ := exists_isUnitTimesMonomial_mul_mem_productChartRing (a := a) hLE f hf
      refine ⟨b, by rw [hDR]; exact hb, (isMonomial_iff_isUnitTimesMonomial D'' b).2 ?_, by rw [hDR]; exact hfb⟩
      rw [hD''R, hfx, isUnitTimesMonomial_comp_finCast_iff]; exact hm
    · have hm := ((isMonomial_iff_isUnitTimesMonomial C' _).1 (hLE.2 (Fin.cast hr i))).of_le (localRing_le_productChartRing (a := a) C')
      refine (isMonomial_iff_isUnitTimesMonomial D'' _).2 ?_
      rw [hD''R, hfx, isUnitTimesMonomial_comp_finCast_iff, hx i]; exact hm
    · obtain ⟨α, hα⟩ := hxm (Fin.cast hr'' i)
      refine ⟨fun m => α (Fin.cast hr m), ?_⟩
      rw [hD'x i, hα]
      simp only [Desingularization.SemistableReduction.LocalMonomialization.laurentMonomial]
      exact (Fintype.prod_equiv (finCongr hr) _ _ fun m => by simp [hx m]).symm
    · rw [show D''.y j = D'.y j from rfl, hy' j, hyT, hy]
      rfl
    · have hrange : Set.range D''.x = Set.range C'.x := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, (hD'x i).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr''.symm j, by rw [hD'x]; simp⟩
      rw [hD''R, hDR, hrange]; exact productChartRing_eq_centerSubalgebra_sup _ hCR
  obtain ⟨π', hπ', hcomp⟩ := exists_isCentredPoint_extension_of_isToricRefinement hTP D D'' hTR hDR hD''R h ρ
    (isCentredPoint_of_range_subset (fun i => ⟨Fin.cast hr i, hx i⟩) hρ)
  exact ⟨π', isCentredPoint_of_range_subset (fun j => ⟨Fin.cast hr''.symm j, by rw [hD'x]; simp⟩) hπ', hcomp⟩

end
end UnitTimesMonomial
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
