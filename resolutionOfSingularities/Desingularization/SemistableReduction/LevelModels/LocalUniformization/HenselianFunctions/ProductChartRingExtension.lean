import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace BallPointCompatibility
namespace UnitTimesMonomial
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem exists_isCentredPoint_extend_productChartRing (hTP : PointsExtendToToricRefinement k Ω) (hP1 : ExistsProductChartSamePi k Ω) (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C')
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (h : productChartRing C a ≤ productChartRing C' a) (ρ : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hρ : IsCentredPoint (productChartRing C a) C.x ρ) :
    ∃ π' : productChartRing C' a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint (productChartRing C' a) C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = ρ := by
  obtain ⟨hLE, hxm, ⟨hrT, hcT, -, hyT⟩, ⟨hsT, hGenMem⟩, hCR, hxT, hx0T⟩ := hT
  obtain ⟨D, hDR, ⟨hr, hc, hx, hy⟩, ⟨-, hDx0⟩, e, heW⟩ := hP1 L C N a hG
  obtain ⟨D', hD'R, ⟨hr', hc', hx', hy'⟩, ⟨-, hD'x0⟩, e', he'W⟩ := hP1 L C' N a hG
  have hRR : D.R ≤ D'.R := by rw [hDR, hD'R]; exact h
  let σ : Fin D'.s → Fin D.s := fun l => e.symm (Sum.map (Fin.cast hsT) id (e' l))
  have hσ : ∀ l, D.W (σ l) = D'.W l := by
    intro l
    rw [heW, he'W]
    simp only [σ, Equiv.apply_symm_apply]
    generalize e' l = t
    rcases t with j | i
    · simp [hGenMem j]
    · rfl
  let D'' := withResidueBasis D D' hRR σ hσ
  have hD''R : D''.R = productChartRing C' a := hD'R
  have hr'' : D''.r = C'.r := hr'
  have hD'x : ∀ i, D''.x i = C'.x (Fin.cast hr'' i) := hx'
  have hfx : D''.x = fun i => C'.x (Fin.cast hr'' i) := funext hD'x
  have hTR : IsToricRefinement D D'' := by
    refine ⟨⟨⟨?_, fun f hf => ?_⟩, fun i => ?_⟩, fun i => ?_,
      ⟨rfl, hc'.trans (hcT.trans hc.symm), fun i => rfl, fun j => ?_⟩, ⟨rfl, fun l => rfl⟩, ?_, fun i => ?_, ?_⟩
    · rw [hDR, hD''R]; exact h
    · rw [hD''R] at hf
      obtain ⟨b, hb, hm, hfb⟩ := exists_isUnitTimesMonomial_mul_mem_productChartRing (a := a) hLE f hf
      refine ⟨b, by rw [hDR]; exact hb, (chart_mono_iff_monomial D'' b).2 ?_, by rw [hDR]; exact hfb⟩
      rw [hD''R, hfx, monomial_cast_iff]; exact hm
    · have hm := ((chart_mono_iff_monomial C' _).1 (hLE.2 (Fin.cast hr i))).of_le (ring_le_productChartRing (a := a) C')
      refine (chart_mono_iff_monomial D'' _).2 ?_
      rw [hD''R, hfx, monomial_cast_iff, hx i]; exact hm
    · obtain ⟨γ, α, hγ, hα⟩ := hxm (Fin.cast hr'' i)
      refine ⟨γ, fun m => α (Fin.cast hr m), hγ, ?_⟩
      rw [hD'x i, hα]
      simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial]
      congr 1
      exact (Fintype.prod_equiv (finCongr hr) _ _ fun m => by simp [hx m]).symm
    · rw [show D''.y j = D'.y j from rfl, hy' j, hyT, hy]
      rfl
    · have hrange : Set.range D''.x = Set.range C'.x := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, (hD'x i).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr''.symm j, by rw [hD'x]; simp⟩
      rw [hD''R, hDR, hrange, show D''.x0 = C'.x0 from hD'x0]; exact productChartRing_eq_centerSubalgebra_sup _ hCR
    · obtain ⟨c, a₀, α, hc1, hcx⟩ := hxT (Fin.cast hr i)
      refine ⟨c, a₀, fun m => α (Fin.cast hr'' m), hc1, ?_⟩
      rw [hx i, hcx, show D''.x0 = C'.x0 from hD'x0]
      congr 1
      exact Fintype.prod_equiv (finCongr hr''.symm) _ _ fun j => by simp [hD'x]
    · obtain ⟨c, a₀, α, hc1, hcx⟩ := hx0T
      refine ⟨c, a₀, fun m => α (Fin.cast hr'' m), hc1, ?_⟩
      rw [hDx0, hcx, show D''.x0 = C'.x0 from hD'x0]
      congr 1
      exact Fintype.prod_equiv (finCongr hr''.symm) _ _ fun j => by simp [hD'x]
  obtain ⟨π', hπ', hcomp⟩ := exists_isCentredPoint_extend_of_isToricRefinement hTP D D'' hTR hDR hD''R h ρ
    (isCentredPoint_of_forall_exists_eq (fun i => ⟨Fin.cast hr i, hx i⟩) hρ)
  exact ⟨π', isCentredPoint_of_forall_exists_eq (fun j => ⟨Fin.cast hr''.symm j, by rw [hD'x]; simp⟩) hπ', hcomp⟩

end
end UnitTimesMonomial
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
