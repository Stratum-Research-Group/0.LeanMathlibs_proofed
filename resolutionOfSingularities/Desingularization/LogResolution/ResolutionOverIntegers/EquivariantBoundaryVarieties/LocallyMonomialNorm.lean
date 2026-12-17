import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanInAndPointValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace Domination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

lemma dominates_trans {R2 R1 R0 : Subalgebra k K} (h21 : Dominates R2 R1) (h10 : Dominates R1 R0) :
    Dominates R2 R0 := ⟨h10.1.trans h21.1, h10.2.trans h21.2⟩

lemma isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

lemma isCenteredAt_of_dominates {w : LocalSeminorm k K} {R R' : Subalgebra k K} (hc : w.IsCentredAt R') (hd : Dominates R' R) :
    w.IsCentredAt R := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro h hu; exact h (isUnitIn_of_le hd.1 hu)
  · intro h; exact (hd.2 ⟨hf, h⟩).2

end Domination
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
