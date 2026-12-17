import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeOpennessConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LogBlowupOpenInModel
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.EquivariantLogBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ (R : Set K) := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hy

theorem isMonomialIdealAt_self_of_isPrincipalAt {π : IdealSheaf k K} {R : Subalgebra k K} (hsub : π R ⊆ R) (h : IsPrincipalAt π R) :
    IsMonomialIdealAt π π R := by
  obtain ⟨g, hg⟩ := h
  unfold IsMonomialIdealAt
  apply Set.Subset.antisymm
  · by_cases hg0 : g = 0
    · intro x hx
      rw [hg, hg0] at hx
      unfold spanIn at hx
      rw [Submodule.span_singleton_eq_bot.2 rfl] at hx
      rw [(Submodule.mem_bot R).1 hx]
      exact Submodule.zero_mem _
    · have hgJ : g ∈ π R := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
      have hgM : g ∈ boundaryMonoid π R := ⟨hsub hgJ, hg0, fun y hy => ⟨hsub hy, 1, by rw [pow_one, ← hg]; exact hy⟩⟩
      have hsp : spanIn R {g} ⊆ spanIn R (π R ∩ boundaryMonoid π R) :=
        Submodule.span_mono (Set.singleton_subset_iff.2 ⟨hgJ, hgM⟩)
      intro x hx; rw [hg] at hx; exact hsp hx
  · intro x hx
    have hle : Submodule.span R (π R ∩ boundaryMonoid π R) ≤ Submodule.span R {g} :=
      Submodule.span_le.2 (fun y hy => by have h1 := hy.1; rw [hg] at h1; exact h1)
    rw [hg]; exact hle hx

theorem spanIn_top_eq_spanIn_one {S : Set K} {f : K} (hf : f ∈ S) (hf0 : f ≠ 0) :
    spanIn (⊤ : Subalgebra k K) S = spanIn (⊤ : Subalgebra k K) {1} := by
  have key : ∀ (T : Set K) (g : K), g ∈ T → g ≠ 0 → spanIn (⊤ : Subalgebra k K) T = Set.univ := by
    intro T g hg hg0
    apply Set.eq_univ_of_forall
    intro x
    have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k K) T)
      (⟨x * g⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (Submodule.subset_span hg)
    have e : (⟨x * g⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) • g = x := by
      show (x * g⁻¹) * g = x
      rw [mul_assoc, inv_mul_cancel₀ hg0, mul_one]
    rw [e] at h; exact h
  rw [key S f hf hf0, key {1} 1 (Set.mem_singleton 1) one_ne_zero]

theorem comapBase_top {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] :
    comapBase (K := K) (⊤ : Subalgebra k K') = ⊤ := by
  unfold comapBase; exact Algebra.comap_top _

theorem isLogRegular_of_isStrictNormalCrossingsPrincipal {π : IdealSheaf k K} {R : Subalgebra k K} (h : IsStrictNormalCrossingsPrincipal π R) : IsLogRegular π R := by
  obtain ⟨⟨C, -⟩, -⟩ := h
  exact ⟨C⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
