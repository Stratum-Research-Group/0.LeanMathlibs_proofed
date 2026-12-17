import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TubeTopology
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace AdmissibleIdealProducts
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_idem (R : Subalgebra k K) (T : Set K) : spanIn R (spanIn R T) = spanIn R T := by
  unfold spanIn; rw [Submodule.span_eq]

theorem isMonomialIdealAt_self_of_isPrincipalAt {J : IdealSheaf k K} {R : Subalgebra k K} (hsub : J R ⊆ R) (hJ : IsPrincipalAt J R) :
    IsMonomialIdealAt J J R := by
  obtain ⟨g, hg⟩ := hJ
  unfold IsMonomialIdealAt
  apply le_antisymm
  · by_cases g0 : g = 0
    · intro x hx
      rw [hg, g0] at hx
      have : x = 0 := by simpa [spanIn] using hx
      rw [this]; exact (Submodule.span R _).zero_mem
    · have hgJ : g ∈ J R := by rw [hg]; exact Submodule.mem_span_singleton_self _
      have hgM : g ∈ boundaryMonoid J R := by
        refine ⟨hsub hgJ, g0, fun f hf => ⟨hsub hf, 1, ?_⟩⟩
        rw [pow_one, ← hg]; exact hf
      intro x hx
      rw [hg] at hx
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R (J R ∩ boundaryMonoid J R) ⟨hgJ, hgM⟩)) hx
  · intro x hx
    have : x ∈ spanIn R (J R) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset (fun y (hy : y ∈ J R ∩ boundaryMonoid J R) =>
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R _ hy.1) hx
    have e : spanIn R (J R) = J R := by rw [hg, spanIn_idem]
    rwa [e] at this

theorem isOpenSubspace_self {A V : PointSpace k K} (h : IsOpenSubspace A V) : IsOpenSubspace A A := ⟨subset_rfl, h.2⟩

theorem isCosupportedIn_of_isMonomialIdealAt (hi : IdealSheafProperties k) {V : PointSpace k K} {m π : IdealSheaf k K} (hV : IsOpenSubspace V V) (hm : IsCoherentIdeal V m)
    (hmo : ∀ R ∈ V, IsMonomialIdealAt π m R) : IsCosupportedIn V m π := by
  intro R hR f hf
  obtain ⟨-, -, T, -, ⟨g, hgT, hg0⟩, hT⟩ := hi.at_pt hV hm hR
  rcases Set.eq_empty_or_nonempty (m R ∩ boundaryMonoid π R) with h0 | ⟨μ, hμm, hμM⟩
  · exfalso
    have hgm : g ∈ m R := hT ▸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R T hgT
    rw [hmo R hR, h0] at hgm
    exact hg0 (by simpa [spanIn] using hgm)
  obtain ⟨hfR, n, hn⟩ := hμM.2.2 hf
  refine ⟨hfR, n, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset ?_ hn⟩
  rw [Set.singleton_subset_iff]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R _ hμm

end AdmissibleIdealProducts
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
