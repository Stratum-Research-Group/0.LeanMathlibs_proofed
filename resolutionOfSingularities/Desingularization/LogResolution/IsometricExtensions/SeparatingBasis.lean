import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
universe u
namespace Desingularization.LogResolution.FiberSystems.SeparatingBasis
open Desingularization.LogResolution.AlgClosedValuedFields

theorem isSeparatingBasis_of_isPBasis {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [CharP k p] {n : ℕ}
    {t : Fin n → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : IsSeparatingBasis k t := by
  have hK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · have : ExpChar K p := ExpChar.prime hp
    unfold IsSeparatingBasis IsPBasis
    rw [ringExpChar.eq K p]
    exact ht
  · exfalso
    obtain ⟨a, ha, -⟩ := ht 0
    obtain ⟨b, hb, -⟩ := ht 1
    simp only [pow_zero, mul_one] at ha hb
    exact zero_ne_one (ha.trans hb.symm)

end Desingularization.LogResolution.FiberSystems.SeparatingBasis
