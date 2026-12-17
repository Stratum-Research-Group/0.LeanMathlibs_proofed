import Desingularization.SemistableReduction.StableCharts.ProductChartRing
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

theorem exists_isCentredPoint_extension_of_isToricRefinement (hTP : PointsExtendToToricRefinement k Ω) {M : IntermediateField k Ω} (D D' : MonomialChart (normValuation Ω) M) (hT : IsToricRefinement D D')
    {S S' : Subalgebra k Ω} (hS : D.R = S) (hS' : D'.R = S') (h : S ≤ S') (ρ : S →ₐ[k] Ω) (hρ : IsCentredPoint S D.x ρ) :
    ∃ π' : S' →ₐ[k] Ω, IsCentredPoint S' D'.x π' ∧ π'.comp (Subalgebra.inclusion h) = ρ := by
  subst hS hS'
  obtain ⟨π', h1, h2, -⟩ := hTP M D D' h hT ρ hρ
  exact ⟨π', h1, h2⟩

def withResidueBasis {M : IntermediateField k Ω} (D D' : MonomialChart (normValuation Ω) M) (hR : D.R ≤ D'.R) (σ : Fin D'.s → Fin D.s)
    (hσ : ∀ l, D.W (σ l) = D'.W l) : MonomialChart (normValuation Ω) M :=
  { D' with
    s := D.s
    W := D.W
    W_mem := fun l => hR (D.W_mem l)
    resIndep := D.resIndep
    res_sep := fun f hf => by
      obtain ⟨G', h1, h2⟩ := D'.res_sep f hf
      have hmap : (MvPolynomial.aeval (R := k) D.W).toRingHom.comp (MvPolynomial.rename (R := k) σ).toRingHom =
          (MvPolynomial.aeval (R := k) D'.W).toRingHom := by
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
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
