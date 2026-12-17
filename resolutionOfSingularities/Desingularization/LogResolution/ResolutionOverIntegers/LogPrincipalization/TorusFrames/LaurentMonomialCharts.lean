import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
universe u

namespace UntiltFieldNorm

def IsLaurentMonomial {K₂ : Type u} [Field K₂] {n : ℕ} (x : Fin n → K₂) (T : K₂) (a : Fin n → ℤ) (b : ℤ) (m : K₂) : Prop :=
  m * ((∏ i, x i ^ (-a i).toNat) * T ^ (-b).toNat) = (∏ i, x i ^ (a i).toNat) * T ^ b.toNat

end UntiltFieldNorm

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
