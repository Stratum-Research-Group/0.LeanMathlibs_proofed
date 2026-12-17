import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBound
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

theorem hasCodimBound_iff_hasCodimLE (k : Type u) [Field k] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame k) (m : ℕ) : CodimensionBoundPredicate.HasCodimBound k A m ↔ A.HasCodimLE m := by
  constructor
  · intro h w hw
    by_cases hc : ∀ z ∈ A.space, w.HasCenterOn z → NoUnitRadius A.c z
    · exact h w hw hc
    · push Not at hc
      obtain ⟨z, hz, hwz, hnu⟩ := hc
      unfold NoUnitRadius at hnu
      push Not at hnu
      obtain ⟨m₀, hm₀, q, hq, hu⟩ := hnu
      exact Or.inl ⟨z, hz, hwz, m₀, hm₀, q, hq, hu⟩
  · intro h w hw _
    exact h w hw

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound
