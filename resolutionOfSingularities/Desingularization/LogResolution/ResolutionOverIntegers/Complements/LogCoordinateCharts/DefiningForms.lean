import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ]

structure DefiningForms (S : EmbeddedPointData Λ) (c : ℕ) where
  d : ℕ
  P : Fin c → MvPolynomial (Fin (S.N + 1)) Λ
  hom : ∀ i, (P i).IsHomogeneous d
  nz : ∀ i, MvPolynomial.aeval S.s (P i) ≠ 0
  onX : ∀ i, ∀ x : S.e.η, (x : S.KY) ∈ formIdeal S.s d (P i) S.e.η → S.e.ρ x = 0
  gen : spanIn S.wY.R (⋃ i, formIdeal S.s d (P i) S.wY.R) = {x | x ∈ S.wY.R ∧ ¬ IsUnitIn S.e.η x}
  indep : ∀ a : Fin (S.N + 1), (∀ b, S.s b / S.s a ∈ S.wY.R) → ∀ l : Fin c → S.KY, (∀ k, l k ∈ S.wY.R) →
    (∑ k, l k * (MvPolynomial.aeval S.s (P k) / S.s a ^ d)) ∈
      spanIn S.wY.R {z | ∃ x ∈ nonUnitsIn S.wY.R, ∃ y ∈ nonUnitsIn S.wY.R, z = x * y} →
    ∀ k, l k ∈ nonUnitsIn S.wY.R

def DefiningForms.ideal {S : EmbeddedPointData Λ} {c : ℕ} (fd : DefiningForms S c) (i : Fin c) : IdealSheaf Λ S.KY := formIdeal S.s fd.d (fd.P i)

def IsIntersectionFrameAt {S : EmbeddedPointData Λ} {c : ℕ} (fd : DefiningForms S c) (XT : RadiusTorsorTower S) (j : ℕ) (H : BundledFrame Λ j) (ym : EquivariantAmbientMap S H)
    (xm : TowerLevelPoint XT H) (C : Set (LocalSeminorm Λ S.K)) : Prop :=
  S.IsNhdInNormSphere C ∧
  Algebra.trdeg Λ H.K = S.N ∧ (∀ R ∈ H.F.X, IsStrictNormalCrossingsPrincipal (pullback H.F.X H.F.π) R) ∧ Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections H.F) ∧
  H.F.p = S.F.p ∧
  (∀ i : Fin c, i.val < j → ∀ x : ym.η, (x : S.KY) ∈ fd.ideal i ym.η → ym.ρ x = 0) ∧
  (∀ R ∈ H.F.X, ∀ i, ym.T i ∈ R ∧ H.F.π R = spanIn R {ym.T i ^ S.torsorRootExponent}) ∧
  (∀ x : S.e.η, ∃ hx : (x : S.KY) ∈ ym.η, ∃ hy : ym.ρ ⟨x, hx⟩ ∈ xm.η, xm.ρ ⟨_, hy⟩ = XT.toLevelField j (S.e.ρ x)) ∧
  (∀ i, ∃ h : ym.T i ∈ xm.η, xm.ρ ⟨_, h⟩ = XT.torusCoords j i) ∧
  ∀ w₀ ∈ C, ∀ w' ∈ XT.pointLifts j w₀, ∃ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X ∧ PointOverResidue xm.η xm.ρ wH w' ∧
    ∃ R ∈ H.F.X, wH.IsCentredAt R

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
