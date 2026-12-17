import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

namespace TorsorPointExtension
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

structure GenericTorsorPoint (D : DivisorConstructionData Λ p e t) where
  ξ : Subalgebra Λ D.Hp.K
  ξmem : ξ ∈ D.Hp.F.X
  ξoff : (1 : D.Hp.K) ∈ D.Hp.F.π ξ
  ξover : comapBase (K := D.H.K) ξ = D.xm.η
  ξT : IsUnitIn ξ D.Tp
  ξgen : nonUnitsIn ξ = spanIn ξ ((algebraMap D.H.K D.Hp.K) '' nonUnitsIn D.xm.η)

def principalIdeal {D : DivisorConstructionData Λ p e t} (X : GenericTorsorPoint D) (f : D.Hp.K) (hf : f ∈ X.ξ) : Ideal X.ξ := Ideal.span {⟨f, hf⟩}

def localizationAtForm {D : DivisorConstructionData Λ p e t} (X : GenericTorsorPoint D) (f : D.Hp.K) (hf : f ∈ X.ξ) : Subalgebra Λ D.Hp.K := localizationAt X.ξ (principalIdeal X f hf)

end TorsorPointExtension

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def GenericTorsorPointExists : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ D : DivisorConstructionData.{u} Λ p e t, Nonempty (TorsorPointExtension.GenericTorsorPoint D)

def ExistsFormGeneratorAtGenericPoint : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (X : TorsorPointExtension.GenericTorsorPoint D),
  ∃ f : D.Hp.K, D.formIdeal X.ξ = spanIn X.ξ {f} ∧ f ∈ nonUnitsIn X.ξ

def FormGeneratorIsPrime : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (X : TorsorPointExtension.GenericTorsorPoint D) (f : D.Hp.K) (hf : f ∈ nonUnitsIn X.ξ),
  D.formIdeal X.ξ = spanIn X.ξ {f} → f ≠ 0 ∧ (TorsorPointExtension.principalIdeal X f hf.1).IsPrime

def GenericSlicePrimeHomogeneous : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (X : TorsorPointExtension.GenericTorsorPoint D) (f : D.Hp.K) (hf : f ∈ nonUnitsIn X.ξ),
  D.formIdeal X.ξ = spanIn X.ξ {f} → f ≠ 0 → (TorsorPointExtension.principalIdeal X f hf.1).IsPrime →
  ∃ A : Subalgebra Λ D.Hp.K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ D.Hp.F.G.IsHomogeneous A ∧ TorsorPointExtension.localizationAtForm X f hf.1 ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ D.blowupSpace ∧
    ∀ a ∈ A, a ∈ nonUnitsIn (TorsorPointExtension.localizationAtForm X f hf.1) →
      a ∈ AddSubmonoid.closure {x | x ∈ A ∧ x ∈ nonUnitsIn (TorsorPointExtension.localizationAtForm X f hf.1) ∧ ∃ l, x ∈ D.Hp.F.G.pc l}

def ExistsSliceResidueIso : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (X : TorsorPointExtension.GenericTorsorPoint D) (f : D.Hp.K) (hf : f ∈ nonUnitsIn X.ξ),
  D.formIdeal X.ξ = spanIn X.ξ {f} → f ≠ 0 → (TorsorPointExtension.principalIdeal X f hf.1).IsPrime →
  ∀ (K' : Type u) [Field K'] [Algebra Λ K'] (ρ : TorsorPointExtension.localizationAtForm X f hf.1 →ₐ[Λ] K'), Function.Surjective ρ →
  (∀ x, ρ x = 0 ↔ ¬ IsUnitIn (TorsorPointExtension.localizationAtForm X f hf.1) (x : D.Hp.K)) →
  ∃ ρX : imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ →ₐ[Λ] D.XT.KT (D.j + 1), Function.Surjective ρX ∧
    (∀ x, ρX x = 0 ↔ ¬ IsUnitIn (imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ) (x : K')) ∧
    (∀ (z : D.xm.η) (x : TorsorPointExtension.localizationAtForm X f hf.1), (x : D.Hp.K) = algebraMap D.H.K D.Hp.K z →
      ∀ h : ρ x ∈ imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ,
      ρX ⟨_, h⟩ = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.xm.ρ z)) ∧
    ∀ (x : TorsorPointExtension.localizationAtForm X f hf.1), (x : D.Hp.K) = D.Tp → ∀ h : ρ x ∈ imageInResidueField (TorsorPointExtension.localizationAtForm X f hf.1) ρ X.ξ,
      ρX ⟨_, h⟩ = D.XT.T D.j

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
