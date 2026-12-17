import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PointLifting
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiniteClopenCondition
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum in
theorem isClopen_of_finite {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hConn : FibersConnected.{u} p) (hAmb : ambientAlgebraicClosure.{u}) (hAm : amalgamation.{u}) : ClopenOfFinite.{u} p := by
  intro C N _ _ _ _ _ _ _ _ U honto hU hx0
  obtain ⟨Nh, _, _, _, _, j, hj⟩ := hAmb N
  have hB := algebraicClosure_of_base (C := C) (j := j) p hj honto
  have hconn : _root_.IsConnected (specPair (indicator (C := C) j) Nh Nh) := hConn (indicator (C := C) j) Nh hB Nh
  have himg : maximalSubring C N = (fun y z => y (phi j z)) '' specPair (indicator (C := C) j) Nh Nh := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := exists_lift_point p hAmb hAm honto j hj x hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact comap_mem j hj y hy
  have hpc : IsPreconnected (maximalSubring C N) := by
    rw [himg]
    exact (hconn.image _ (continuous_comap j).continuousOn).isPreconnected
  have hx0M : (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ maximalSubring C N := by
    refine ⟨⟨fun a b => by simp, fun a b => ?_, fun a b => by simp⟩, fun a _ => by simp⟩
    simp only [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  exact exists_reduction U hU _ hx0M hx0 hpc

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
