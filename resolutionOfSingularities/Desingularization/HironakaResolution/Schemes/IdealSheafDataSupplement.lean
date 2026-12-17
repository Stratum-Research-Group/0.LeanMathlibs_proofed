import Mathlib
import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Scheme.Hom

theorem radical_ker {X Y : Scheme.{u}} (f : X ⟶ Y) [IsReduced X] :
    f.ker.radical = f.ker := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  show f.ker.radical ≤
    Scheme.IdealSheafData.ofIdeals (fun U : Y.affineOpens => RingHom.ker (f.app U.1).hom)
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  refine le_trans (Ideal.radical_mono (Scheme.IdealSheafData.ideal_ofIdeals_le _ U)) ?_
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker] at hn ⊢
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow]; exact hn⟩

end AlgebraicGeometry.Scheme.Hom

