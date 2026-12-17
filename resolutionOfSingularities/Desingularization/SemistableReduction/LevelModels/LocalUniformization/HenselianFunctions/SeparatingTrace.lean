import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRootMinpoly
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace PrimitiveHenselRoot

theorem exists_map_trace_eq_sum_extensions {F L M E : Type*} [Field F] [Field L] [Field M] [Field E] [Algebra F L] [Algebra F M]
    [Algebra L M] [IsScalarTower F L M] [FiniteDimensional L M] [Algebra.IsSeparable L M]
    [Algebra F E] [IsAlgClosed E] (σ : L →ₐ[F] E) (x : M) :
    ∃ S : Finset (M →ₐ[F] E), (∀ ρ, ρ ∈ S ↔ ρ.comp (IsScalarTower.toAlgHom F L M) = σ) ∧
      σ (Algebra.trace L M x) = ∑ ρ ∈ S, ρ x := by
  classical
  letI : Algebra L E := σ.toRingHom.toAlgebra
  haveI : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun c => (σ.commutes c).symm
  have h := trace_eq_sum_embeddings (K := L) (L := M) (E := E) (x := x)
  refine ⟨Finset.univ.image fun τ : M →ₐ[L] E => τ.restrictScalars F, fun ρ => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨τ, rfl⟩
      ext l
      show τ (algebraMap L M l) = σ l
      rw [τ.commutes]; rfl
    · intro hρ
      refine ⟨{ ρ with commutes' := fun l => congrArg (fun f => f l) hρ }, ?_⟩
      ext; rfl
  · rw [Finset.sum_image (fun τ₁ _ τ₂ _ h => AlgHom.restrictScalars_injective F h)]
    exact h

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [IsAlgClosed Ω]

theorem exists_separating_isIntegral_of_le {K : IntermediateField k Ω} (C : ValuationChart w K) (L M : IntermediateField K Ω) (hLM : L ≤ M)
    [FiniteDimensional K M] [Algebra.IsSeparable K M] (Θ : M) (hint : IsIntegral C.R (Θ : Ω))
    (h1 : w ((Θ : Ω) - 1) < 1) (hρ : ∀ ρ : M →ₐ[K] Ω, ρ ≠ M.val → w (ρ Θ) < 1) :
    ∃ θ : L, IsIntegral C.R (θ : Ω) ∧ w ((θ : Ω) - 1) < 1 ∧ ∀ σ : L →ₐ[K] Ω, σ ≠ L.val → w (σ θ) < 1 := by
  classical
  letI : Algebra L M := (inclusion hLM).toAlgebra
  letI : Module L M := Algebra.toModule
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun c => rfl
  haveI : FiniteDimensional L M := FiniteDimensional.right K L M
  haveI : Algebra.IsSeparable L M := Algebra.isSeparable_tower_top_of_isSeparable K L M
  have hmin : minpoly K (Θ : Ω) = minpoly K Θ := minpoly.algHom_eq M.val M.val.injective Θ
  have hconj : ∀ ρ : M →ₐ[K] Ω, IsIntegral C.R (ρ Θ) := fun ρ => by
    refine isIntegral_of_aeval_minpoly_eq_zero C hint ?_
    rw [hmin, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hval : (M.val).comp (IsScalarTower.toAlgHom K L M) = L.val := by ext; rfl
  refine ⟨Algebra.trace L M Θ, ?_, ?_, ?_⟩
  · obtain ⟨S, -, hS⟩ := exists_map_trace_eq_sum_extensions L.val Θ
    show IsIntegral C.R (L.val (Algebra.trace L M Θ))
    rw [hS]
    have : ∑ ρ ∈ S, ρ Θ ∈ integralClosure C.R Ω :=
      Subalgebra.sum_mem _ fun ρ _ => (mem_integralClosure_iff _ _).2 (hconj ρ)
    exact (mem_integralClosure_iff _ _).1 this
  · obtain ⟨S, hSm, hS⟩ := exists_map_trace_eq_sum_extensions L.val Θ
    have hM : M.val ∈ S := (hSm _).2 hval
    show w (L.val (Algebra.trace L M Θ) - 1) < 1
    rw [hS, ← Finset.add_sum_erase S _ hM]
    have hrest : w (∑ ρ ∈ S.erase M.val, ρ Θ) < 1 :=
      Valuation.map_sum_lt _ one_ne_zero fun ρ hρS => hρ ρ (Finset.ne_of_mem_erase hρS)
    have : M.val Θ + ∑ ρ ∈ S.erase M.val, ρ Θ - 1 = ((Θ : Ω) - 1) + ∑ ρ ∈ S.erase M.val, ρ Θ := by
      simp only [IntermediateField.coe_val]; ring
    rw [this]
    exact Valuation.map_add_lt _ h1 hrest
  · intro σ hσ
    obtain ⟨S, hSm, hS⟩ := exists_map_trace_eq_sum_extensions σ Θ
    rw [hS]
    refine Valuation.map_sum_lt _ one_ne_zero fun ρ hρS => hρ ρ fun h => hσ ?_
    rw [← (hSm ρ).1 hρS, h, hval]

end PrimitiveHenselRoot
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
