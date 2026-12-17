import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ChartKrullDimBound
import Desingularization.LogResolution.LocalPrincipalization.CubeFilling
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals
universe u

namespace CenterValuationDimension

noncomputable def logValueSpan {k L : Type u} [CommRing k] [Field L] [Algebra k L] (w : LocalSeminorm k L) (R : Subalgebra k L) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range fun x : {x : L // x ∈ R ∧ 0 < w.v x} => Real.log (w.v x.1))

theorem log_idealNorm_mem_logValueSpan {k L : Type u} [CommRing k] [Field L] [Algebra k L] {X : PointSpace k L} {J : IdealSheaf k L} {w : LocalSeminorm k L}
    {R : Subalgebra k L} (hX : IsNormalVariety X) (hJ : IsCoherentIdeal X J) (hR : R ∈ X) (hc : w.IsCentredAt R)
    (hpos : 0 < idealNorm X J w) : Real.log (idealNorm X J w) ∈ logValueSpan w R := by
  obtain ⟨g, hg, -, -, hb, he⟩ := exists_mem_idealNorm_eq_toFun hX hJ hR hc
  rw [he] at hpos ⊢
  exact Submodule.subset_span ⟨⟨g, (hb g hg).1, hpos⟩, rfl⟩

end CenterValuationDimension

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
