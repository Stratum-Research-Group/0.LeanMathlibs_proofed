import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R R0 : Subalgebra k K} (c : w.IsCentredAt R) (d : Dominates R R0) :
    w.IsCentredAt R0 := by
  refine ⟨le_trans d.1 c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨d.1 hu.1, hu.2.1, d.1 hu.2.2⟩
  · intro h
    exact (d.2 ⟨hf, h⟩).2

theorem dominates_of_isCentredAt {w : LocalSeminorm k K} {S A : Subalgebra k K} (hS : w.IsCentredAt S) (hA : w.IsCentredAt A) (hle : A ≤ S) :
    Dominates S A :=
  ⟨hle, fun f hf => ⟨hle hf.1, (hS.2 f (hle hf.1)).2.mp ((hA.2 f hf.1).2.mpr hf.2)⟩⟩

theorem exists_eq_mul_of_mem_spanIn {w : LocalSeminorm k K} {S : Subalgebra k K} (hS : w.IsCentredAt S) {g t : K} (hg : g ∈ S)
    (ht : t ∈ spanIn S {g}) : ∃ c ∈ S, t = c * g ∧ w.v t = w.v c * w.v g := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (show t ∈ Submodule.span S {g} from ht)
  refine ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul], ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul]
  exact w.mul _ (hS.1 a.2) _ (hS.1 hg)

theorem toFun_le_of_mem_spanIn {w : LocalSeminorm k K} {S : Subalgebra k K} (hS : w.IsCentredAt S) {g t : K} (hg : g ∈ S)
    (ht : t ∈ spanIn S {g}) : w.v t ≤ w.v g := by
  obtain ⟨c, hc, -, hv⟩ := exists_eq_mul_of_mem_spanIn hS hg ht
  rw [hv]
  exact mul_le_of_le_one_left (w.nonneg g) (hS.2 c hc).1

theorem isOpenSubspace_self_of_isNormalVariety {W : PointSpace k K} [FaithfulSMul k K] (hV : VarietyProperties k) (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h
  exact ⟨R, hR, hdom⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogRegularLocusIntersection
