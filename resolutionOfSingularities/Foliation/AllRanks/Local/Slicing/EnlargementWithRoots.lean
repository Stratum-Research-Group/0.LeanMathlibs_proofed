import Foliation.AllRanks.Local.Slicing.EnlargementGGTransfer
import Foliation.AllRanks.Local.Slicing.EnlargeWithRoots

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts Slicing

theorem existsEnlargementWithRoots_holds (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] : ExistsEnlargementWithRoots k Ω := by
  intro E _ _ D n ρ hv _hconv C hrat hGG N hN s hs
  have hb := hv.toIsValidWithoutGoodOrDensity
  obtain ⟨C₂, hE, hrat₂, hroots⟩ := exists_enlarge_with_roots hb.isAlgClosed hb.algClosedΩ hb.completeSpace C hrat N hN s hs
  have hE' := hE
  obtain ⟨κ₂, R₂, hR, eps₂, rfl, -, -⟩ := hE
  exact ⟨_, hE', hrat₂, enlarge_isFreeStronglyGood_of_isFreeStronglyGood hv C hrat hE' hrat₂ hGG, hroots⟩

end Foliation.AllRanks.Local.Slicing
