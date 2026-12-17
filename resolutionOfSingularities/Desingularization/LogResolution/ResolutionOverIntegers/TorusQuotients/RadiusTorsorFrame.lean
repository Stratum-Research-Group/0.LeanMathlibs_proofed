import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isOpenSubspace_self {X : PointSpace k K} (h : IsNormalVariety X) : IsOpenSubspace X X := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := h
  rw [hXs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hXs]
  exact Set.subset_biUnion_of_mem hA

theorem nonempty_of_isNormalVariety {X : PointSpace k K} (h : IsNormalVariety X) : X.Nonempty := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, -, hXs⟩, -⟩ := h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  refine ⟨localizationAt A m, ?_⟩
  rw [hXs]
  exact Set.mem_iUnion₂.2 ⟨A, hA, m, hm.isPrime, rfl⟩

theorem idealNorm_nonneg (W : PointSpace k K) (J : IdealSheaf k K) (w : LocalSeminorm k K) : 0 ≤ idealNorm W J w :=
  Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)

theorem boundaryMonoid_congr {J J' : IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) :
    boundaryMonoid J R = boundaryMonoid J' R := by
  unfold boundaryMonoid
  rw [h]

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
