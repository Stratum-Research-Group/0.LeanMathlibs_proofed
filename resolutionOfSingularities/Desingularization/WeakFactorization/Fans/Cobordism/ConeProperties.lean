import Desingularization.WeakFactorization.Fans.Cobordism.Hypotheses
import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

noncomputable def cobordismFan {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (h : CobordismHypotheses Δ₀ Δ' ψ)
    (hf : CobordismConesClosedUnderFaces) (hi : CobordismConesLinearIndependent) (hp : CobordismConesPrimitive) (hn : CobordismConesMeetInFaces) : SimplicialFan (m + 1) where
  cones := cobordismCones Δ₀ Δ' ψ
  subset_mem := hf Δ₀ Δ' ψ h
  linearIndependent := hi Δ₀ Δ' ψ h
  isPrimitive := hp Δ₀ Δ' ψ h
  cone_inter := hn Δ₀ Δ' ψ h

theorem exists_projective_cobordism_of_cone_properties (hf : CobordismConesClosedUnderFaces) (hi : CobordismConesLinearIndependent) (hp : CobordismConesPrimitive) (hn : CobordismConesMeetInFaces) (hc : CobordismConesIsToricCobordism) (hpc : CobordismConesIsProjective) :
    CobordismOfProjective := by
  intro m Δ₀ Δ' href hproj
  obtain ⟨ψ, hψ⟩ := hproj
  have h : CobordismHypotheses Δ₀ Δ' ψ := ⟨href, hψ⟩
  refine ⟨cobordismFan Δ₀ Δ' ψ h hf hi hp hn, heightInterpolant Δ₀ Δ' ψ, ?_, ?_⟩
  · exact hc Δ₀ Δ' ψ h _ rfl
  · exact hpc Δ₀ Δ' ψ h _ rfl

end Desingularization.WeakFactorization.Fans.Cobordism
