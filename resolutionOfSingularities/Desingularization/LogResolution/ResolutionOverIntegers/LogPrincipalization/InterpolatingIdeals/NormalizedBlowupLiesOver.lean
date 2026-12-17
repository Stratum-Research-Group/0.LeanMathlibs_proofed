import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupIsVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHull
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace BlowupModelLiesOver

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isOpenSubspace_trans {A B C : PointSpace k K} (h₁ : IsOpenSubspace A B) (h₂ : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨h₁.1.trans h₂.1, h₁.2⟩

theorem isOpenSubspace_of_subset {A B C : PointSpace k K} (hs : A ⊆ B) (h : IsOpenSubspace A C) : IsOpenSubspace A B :=
  ⟨hs, h.2⟩

theorem isOpenSubspace_empty (B : PointSpace k K) : IsOpenSubspace (∅ : PointSpace k K) B :=
  ⟨Set.empty_subset _, fun _ h => absurd h (Set.notMem_empty _)⟩

theorem isCoveredByHomogeneousCharts_empty {j : ℕ} (G : TorusGrading k K j) : G.IsCoveredByHomogeneousCharts (∅ : PointSpace k K) :=
  fun _ h => absurd h (Set.notMem_empty _)

theorem dominates_trans {R₂ R₁ R₀ : Subalgebra k K} (h₁ : Dominates R₂ R₁) (h₀ : Dominates R₁ R₀) :
    Dominates R₂ R₀ :=
  ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R₁ R₀ : Subalgebra k K} (hw : w.IsCentredAt R₁) (hd : Dominates R₁ R₀) :
    w.IsCentredAt R₀ := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    have : f ∈ nonUnitsIn R₀ := ⟨hf, h⟩
    exact (hd.2 this).2 hu

theorem liesOver_normalizedBlowup {W Y : PointSpace k K} {J : IdealSheaf k K} (h : StablePrincipalization.LiesOver W Y) :
    StablePrincipalization.LiesOver (normalizedBlowup W J) Y := by
  intro R hR
  obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominates_of_mem_normalizedBlowup hR
  obtain ⟨R₀, hR₀, hd₀⟩ := h R₁ hR₁
  exact ⟨R₀, hR₀, dominates_trans hd₁ hd₀⟩

theorem liesOver_refl (Y : PointSpace k K) : StablePrincipalization.LiesOver Y Y :=
  fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩

theorem liesOver_of_subset {W W' Y : PointSpace k K} (hs : W ⊆ W') (h : StablePrincipalization.LiesOver W' Y) : StablePrincipalization.LiesOver W Y :=
  fun R hR => h R (hs hR)

theorem normalizedBlowup_liesOver_self (Y : PointSpace k K) (J : IdealSheaf k K) : StablePrincipalization.LiesOver (normalizedBlowup Y J) Y :=
  fun _ hR => exists_dominates_of_mem_normalizedBlowup hR

end

end BlowupModelLiesOver
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
