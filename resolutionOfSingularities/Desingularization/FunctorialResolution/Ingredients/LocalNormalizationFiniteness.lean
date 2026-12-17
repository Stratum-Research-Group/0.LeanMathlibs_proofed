import Desingularization.FunctorialResolution.FunctorialBlowupTower.Defs
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def LocalNormalizationFinite : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (j : ℕ) (R : Desingularization.FunctorialResolution.FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme)
    (U : (R.localScheme W w).affineOpens),
    Module.Finite Γ(R.localScheme W w, U.1) (integralClosure Γ(R.localScheme W w, U.1) (FractionRing Γ(R.localScheme W w, U.1)))

end Desingularization.FunctorialResolution.Ingredients
