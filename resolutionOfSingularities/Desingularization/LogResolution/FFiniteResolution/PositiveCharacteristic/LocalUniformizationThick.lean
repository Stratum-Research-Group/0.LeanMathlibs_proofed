import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
universe u

namespace Desingularization.LogResolution.FFiniteRings.PDegree

def LocalUniformizationThickOfDimLE (k : Type u) [Field k] (n : ℕ) : Prop := ∀ m ≤ n, Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick k (ringExpChar k) m

end Desingularization.LogResolution.FFiniteRings.PDegree
