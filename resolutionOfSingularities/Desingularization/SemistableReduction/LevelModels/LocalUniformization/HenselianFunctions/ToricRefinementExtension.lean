import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CentredPointsOfProductChart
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

theorem exists_isCentredPoint_extend_of_isToricRefinement (hTP : PointsExtendToToricRefinement k Ω) {M : IntermediateField k Ω} (D D' : ValuationChart (normValuation Ω) M) (hT : IsToricRefinement D D')
    {S S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hS : D.R = S) (hS' : D'.R = S') (h : S ≤ S') (ρ : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hρ : IsCentredPoint S D.x ρ) :
    ∃ π' : S' →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S' D'.x π' ∧ π'.comp (Subalgebra.inclusion h) = ρ := by
  subst hS hS'
  obtain ⟨π', h1, h2, -⟩ := hTP M D D' h hT ρ hρ
  exact ⟨π', h1, h2⟩

def withResidueBasis {M : IntermediateField k Ω} (D D' : ValuationChart (normValuation Ω) M) (hR : D.R ≤ D'.R) (σ : Fin D'.s → Fin D.s)
    (hσ : ∀ l, D.W (σ l) = D'.W l) : ValuationChart (normValuation Ω) M :=
  { D' with
    s := D.s
    W := D.W
    W_mem := fun l => hR (D.W_mem l)
    resIndep := D.resIndep
    res_sep := fun f hf => by
      obtain ⟨G', h1, h2⟩ := D'.res_sep f hf
      have hmap : (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) D.W).toRingHom.comp (MvPolynomial.rename (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) σ).toRingHom =
          (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) D'.W).toRingHom := by
        apply RingHom.ext; intro p
        have hfun : D.W ∘ σ = D'.W := funext hσ
        simp [MvPolynomial.aeval_rename, hfun]
      refine ⟨G'.map (MvPolynomial.rename σ).toRingHom, ?_, ?_⟩
      · rw [Polynomial.map_map, hmap]; exact h1
      · rw [Polynomial.map_map, hmap]; exact h2
    s_eq := D.s_eq
    dim_eq := by rw [D.s_eq, ← D'.s_eq]; exact D'.dim_eq }

end
end UnitTimesMonomial
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
