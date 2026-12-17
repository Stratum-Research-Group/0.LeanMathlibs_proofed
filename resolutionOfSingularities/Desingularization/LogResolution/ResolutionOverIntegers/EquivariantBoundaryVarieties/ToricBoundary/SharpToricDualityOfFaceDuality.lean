import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem sharpToricDuality_of_toricFaceDuality (h : LaurentLocalization.ToricFaceDuality) : SharpToricDuality := by
  intro r Q hQt hQs x hx
  obtain ⟨b, hb, f, hf, e⟩ := h Q {0} hQt (by simpa using Q.zero_mem) rfl (fun a ha b hb => by
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hab
      have hb' : b = -a := eq_neg_of_add_eq_zero_right hab
      have ha0 : a = 0 := hQs a ha (by rw [← hb']; exact hb)
      exact ⟨ha0, by rw [hb', ha0, neg_zero]⟩
    · rintro ⟨rfl, rfl⟩
      simp) x (fun lam h0 _ hpos => hx lam h0 fun q hq hq0 => hpos q hq hq0)
  rw [Set.mem_singleton_iff.1 hf, add_zero] at e
  rw [e]
  exact hb

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
