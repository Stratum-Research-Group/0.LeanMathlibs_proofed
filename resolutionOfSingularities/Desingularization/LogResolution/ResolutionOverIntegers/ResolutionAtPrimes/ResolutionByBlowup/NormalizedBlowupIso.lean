import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizedBlowup
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup

def IsIsoFromNormalizationOfNormal : Prop :=
  ∀ {X W : Scheme.{u}} (ν : W ⟶ X) [QuasiCompact ν] [QuasiSeparated ν], IsIntegral X → IsNormalScheme X →
    IsIntegral W → (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (ν ∣_ U)) → IsIso ν.fromNormalization

def NormalizedBlowupIntegralIsoOverOpen : Prop :=
  ∀ {X W : Scheme.{u}} (J : X.IdealSheafData) (ν : W ⟶ X), IsIntegral X → IsLocallyNoetherian X → J ≠ ⊥ →
    IsNormalizedBlowup ν J →
      IsIntegral W ∧ QuasiCompact ν ∧ QuasiSeparated ν ∧
        ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (ν ∣_ U)

def SupportNowhereDenseOfNeBot : Prop :=
  ∀ {X : Scheme.{u}} (J : X.IdealSheafData), IsIntegral X → J ≠ ⊥ → IsNowhereDense (J.support : Set X)

def IsBlowupCompIso : Prop :=
  ∀ {W N X : Scheme.{u}} (h : W ⟶ N) (e : N ⟶ X) [IsIso e] (K : N.IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf h K → Desingularization.Blowup.IsBlowupAlongIdealSheaf (h ≫ e) (K.comap (inv e))

def SupportIntegralClosurePowEq : Prop :=
  ∀ {X : Scheme.{u}} (K J : X.IdealSheafData) (d : ℕ), 0 < d →
    (∀ V : X.affineOpens, (J.ideal V : Set Γ(X, V)) = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.integralClosureIdeal (K.ideal V ^ d)) →
      J.support = K.support

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup
