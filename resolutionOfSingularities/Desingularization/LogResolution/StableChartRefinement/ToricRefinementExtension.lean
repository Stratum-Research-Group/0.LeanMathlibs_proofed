import Desingularization.LogResolution.StableChartRefinement.CenteredPointOfUnitBall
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

theorem exists_isCenteredPoint_extension_of_isToricRefinement (hTP : PointsExtendToToricRefinement k Ω) {M : IntermediateField k Ω} (D D' : ValuationChart (normValuation Ω) M) (hT : IsToricRefinement D D')
    {S S' : Subalgebra k Ω} (hS : D.R = S) (hS' : D'.R = S') (h : S ≤ S') (ρ : S →ₐ[k] Ω) (hρ : IsCentredPoint S D.x ρ) :
    ∃ π' : S' →ₐ[k] Ω, IsCentredPoint S' D'.x π' ∧ π'.comp (Subalgebra.inclusion h) = ρ := by
  subst hS hS'
  obtain ⟨π', h1, h2, -⟩ := hTP M D D' h hT ρ hρ
  exact ⟨π', h1, h2⟩

theorem sum_prod_pow_mul_comp_equiv {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {q : ℕ} (σ : ι' ≃ ι)
    {W : ι → Ω} {W' : ι' → Ω} (h : ∀ l, W (σ l) = W' l) (g : (ι → Fin q) → Ω) :
    ∑ I : ι → Fin q, (∏ l, W l ^ (I l : ℕ)) * g I = ∑ I : ι' → Fin q, (∏ l, W' l ^ (I l : ℕ)) * g (I ∘ σ.symm) := by
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl _)) _ _ fun I => ?_
  have e : (σ.symm.arrowCongr (Equiv.refl (Fin q)) I) ∘ σ.symm = I := funext fun l => by simp
  rw [e, ← σ.prod_comp]
  simp [h]

def withGeneratorsOf {M : IntermediateField k Ω} (D D' : ValuationChart (normValuation Ω) M) (hR : D.R ≤ D'.R) (σ : Fin D'.s ≃ Fin D.s)
    (hσ : ∀ l, D.W (σ l) = D'.W l) : ValuationChart (normValuation Ω) M :=
  { D' with
    s := D.s
    W := D.W
    W_mem := fun l => hR (D.W_mem l)
    res_pb := fun f hf => by
      obtain ⟨g, h1, h2⟩ := D'.res_pb f hf
      refine ⟨fun I => g (I ∘ σ), fun I => h1 _, ?_⟩
      rw [sum_prod_pow_mul_comp_equiv σ hσ fun I => g (I ∘ σ) ^ ringExpChar Ω]
      simpa [Function.comp_assoc] using h2
    res_pind := fun g h1 h2 I => by
      rw [sum_prod_pow_mul_comp_equiv σ hσ fun I => g I ^ ringExpChar Ω] at h2
      simpa [Function.comp_assoc] using D'.res_pind (fun I => g (I ∘ σ.symm)) (fun I => h1 _) h2 (I ∘ σ)
    pb := fun f hf => by
      let τ : Fin D'.r ⊕ Fin D'.c ⊕ Fin D'.s ≃ Fin D'.r ⊕ Fin D'.c ⊕ Fin D.s :=
        Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) σ)
      have hτ : ∀ l, Sum.elim D'.x (Sum.elim D'.y D.W) (τ l) = Sum.elim D'.x (Sum.elim D'.y D'.W) l := by
        rintro (l | l | l)
        exacts [rfl, rfl, hσ l]
      obtain ⟨g, ⟨h1, h2⟩, hu⟩ := D'.pb f hf
      refine ⟨fun I => g (I ∘ τ), ⟨fun I => h1 _, ?_⟩, fun g' ⟨h1', h2'⟩ => funext fun I => ?_⟩
      · rw [sum_prod_pow_mul_comp_equiv τ hτ fun I => g (I ∘ τ) ^ ringExpChar Ω]
        simpa [Function.comp_assoc] using h2
      · rw [sum_prod_pow_mul_comp_equiv τ hτ fun I => g' I ^ ringExpChar Ω] at h2'
        rw [← hu (fun I => g' (I ∘ τ.symm)) ⟨fun I => h1' _, h2'⟩]
        simp [Function.comp_assoc] }

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
