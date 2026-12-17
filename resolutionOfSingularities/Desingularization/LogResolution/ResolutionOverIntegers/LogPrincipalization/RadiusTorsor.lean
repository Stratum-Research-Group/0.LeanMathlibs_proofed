import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

namespace StablePrincipalization

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
variable (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (eqv : PointSpace Λ K → Prop) (eqv₂ : PointSpace Λ K₂ → Prop)

def preimageOver (W : PointSpace Λ K₂) (V : PointSpace Λ K) : PointSpace Λ K₂ := {R | R ∈ W ∧ comapBase (K := K) R ∈ V}

def IsRadiusTorsorVariable (T : K₂) (r₀ : ℕ) : Prop := IsRadiusTorsorFrame F F.X F.π (unitIdeal : IdealSheaf Λ K) r₀ T F₂

def radiusTorsor (V : PointSpace Λ K) (r₀ : ℕ) (T : K₂) : PointSpace Λ K₂ := radiusTorsorOfIdeals F.G V (frameBoundaryIdeal F) (unitIdeal : IdealSheaf Λ K) r₀ T

def IsUnitRadiusQuotient (T : K₂) (r₀ : ℕ) (VL : PointSpace Λ K₂) : Prop :=
  ∀ R ∈ VL, ∃ f : K, pullToExtension F.X F.π R = spanIn R {algebraMap K K₂ f} ∧ IsUnitIn R (T ^ r₀ / algebraMap K K₂ f)

def descent (r₀ : ℕ) (VL : PointSpace Λ K₂) : PointSpace Λ K := torusQuotient (K := K) (normalizedBlowup VL (weightIdealProduct F₂.G r₀))

def TorsorOpenInPulledModel : Prop :=
  ∀ (V : PointSpace Λ K) (J : IdealSheaf Λ K) (r₀ : ℕ) (T : K₂), F.IsAdmissibleIdeal F.X J → IsOpenSubspace V (normalizedBlowup F.X J) → F.G.IsCoveredByHomogeneousCharts V →
    (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ →
    radiusTorsor F V r₀ T = preimageOver (normalizedBlowup F₂.X (pullToExtension F.X J)) V ∧ IsOpenSubspace (radiusTorsor F V r₀ T) (normalizedBlowup F₂.X (pullToExtension F.X J))

def DescentOpenOfOpen : Prop :=
  ∀ (T : K₂) (r₀ : ℕ) (V₁ O' : PointSpace Λ K₂), 0 < r₀ → (∀ R ∈ F.X, IsPrincipalAt F.π R) → IsRadiusTorsorVariable F F₂ T r₀ →
    IsSncDomain F₂ eqv₂ V₁ → IsUnitRadiusQuotient F T r₀ V₁ → IsOpenSubspace O' V₁ → F₂.G.IsCoveredByHomogeneousCharts O' →
    IsOpenSubspace (descent (K := K) F₂ r₀ O') (descent (K := K) F₂ r₀ V₁)

def DescentOpenInLogBlowup : Prop :=
  ∀ (V : PointSpace Λ K) (T : K₂) (r₀ : ℕ) (m : IdealSheaf Λ K₂) (O' : PointSpace Λ K₂),
    IsSncDomain F eqv V → (∀ R ∈ F.X, IsPrincipalAt F.π R) → 0 < r₀ → IsRadiusTorsorVariable F F₂ T r₀ →
    IsCoherentIdeal (radiusTorsor F V r₀ T) m → F₂.G.IsHomogeneousIdeal (radiusTorsor F V r₀ T) m → (∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (frameBoundaryIdeal F₂) m R) →
    (∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) m, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F₂) R) → IsOpenSubspace O' (normalizedBlowup (radiusTorsor F V r₀ T) m) → O'.Nonempty →
    F₂.G.IsCoveredByHomogeneousCharts O' →
    ∃ m', IsCoherentIdeal V m' ∧ F.G.IsHomogeneousIdeal V m' ∧ (∀ R ∈ V, IsMonomialIdealAt (frameBoundaryIdeal F) m' R) ∧ IsOpenSubspace (descent F₂ r₀ O') (normalizedBlowup V m')

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def IsSncInvariantOpen (V : PointSpace Λ K) : Prop :=
  (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) ∧ V.Nonempty ∧ (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) ∧ F.G.IsCoveredByHomogeneousCharts V

end

end StablePrincipalization
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
