import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TorusCharacterTwist

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def character {J : ℕ} (c : Fin J → (WittVector p O)ˣ) (v : Fin J → ℤ) :
    (WittVector p O)ˣ := ∏ k, c k ^ v k

variable {S : Type w} [CommRing S] {J : ℕ} (𝒜 : (Fin J → ℤ) → AddSubgroup S) [GradedRing 𝒜]

noncomputable def twistComponent (c : Fin J → (WittVector p O)ˣ) (j : S →+* WittVector p O)
    (v : Fin J → ℤ) : 𝒜 v →+ WittVector p O :=
  (AddMonoidHom.mulLeft (character c v : WittVector p O)).comp
    ((j : S →+ WittVector p O).comp (𝒜 v).subtype)

theorem twistComponent_apply (c : Fin J → (WittVector p O)ˣ) (j : S →+* WittVector p O)
    (v : Fin J → ℤ) (x : 𝒜 v) :
    twistComponent 𝒜 c j v x = (character c v : WittVector p O) * j x := rfl

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TorusCharacterTwist
