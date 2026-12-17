import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FiniteIdealProduct
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ} {t : Fin m → k} {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem stable_finProd (h : BaseGermAxioms V t B T) {i : ℕ} :
    ∀ (n : ℕ) (J : Fin n → IdealSheaf k (T.Kf i)), (∀ l, IsStableOnCube V t B T i (J l)) → IsStableOnCube V t B T i (idealFinProd n J)
  | 0, _, _ => h.stab_one i
  | n + 1, J, hJ => h.stab_mul i _ _ (hJ 0) (stable_finProd h n _ (fun l => hJ l.succ))

theorem principalAtPoint_finProd (h : BaseGermAxioms V t B T) {i : ℕ} (s : CubeStableModel V t B T i) (w : CubeNormSphere T i)
    (h1 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1) : ∀ (n : ℕ) (J : Fin n → IdealSheaf k (T.Kf i)), (∀ l, IsStableOnCube V t B T i (J l)) →
      (∀ l, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 (J l) w.1) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 (idealFinProd n J) w.1
  | 0, _, _, _ => h1
  | n + 1, J, hJ, hp => (h.ps_mul i s _ _ (hJ 0) (stable_finProd h n _ (fun l => hJ l.succ)) w).2
      ⟨hp 0, principalAtPoint_finProd h s w h1 n _ (fun l => hJ l.succ) (fun l => hp l.succ)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance
