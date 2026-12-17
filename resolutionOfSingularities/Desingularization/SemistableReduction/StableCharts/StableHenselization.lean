import Desingularization.SemistableReduction.StableCharts.SecondChartLocalPoint
import Desingularization.SemistableReduction.StableCharts.SameUnitBall
import Desingularization.SemistableReduction.StableCharts.ExtensionMapsUnderIsometry
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInHenselization
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.StableCharts.ExtendedEmbeddingRange
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace CompatibleAutomorphisms
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def IsCompatibleAut (Z : LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) : Prop := (∀ y, ‖g y‖ = ‖y‖) ∧
  (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
  IsStableInHenselization Z.R₁ (Fin.append a Y.c) g

structure StableHenselization (Z : LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) where
  S : Subalgebra k Ω
  hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing Z.R₁ (Fin.append a Y.c))
  C : MonomialChart (normValuation Ω) (adjoinTuple Z.Qb.fieldRange (Fin.append a Y.c))
  hC : C.R = productChartRing Z.R₁ (Fin.append a Y.c)
  TS : productChartRing Z.R₁ (Fin.append a Y.c) ≤ S
  baseRing_le : productChartRing Z.R₁ a ≤ S
  le1 : ∀ f ∈ S, ‖f‖ ≤ 1
  inv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S
  gS : ∀ f ∈ S, g f ∈ S
  gS' : ∀ f ∈ S, g.symm f ∈ S

variable {Z : LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem translationVariables_mem_productChartRing (Z : LaterGaussExtension Y) (i : Fin X.e) : Y.c i ∈ productChartRing Z.R₁ (Fin.append a Y.c) := by
  have := tuple_mem_productChartRing (a := Fin.append a Y.c) Z.R₁ (Fin.natAdd N i)
  simpa using this

def StableHenselization.param (E : StableHenselization Z g) (i : Fin X.e) : E.S := ⟨Y.c i, E.TS (translationVariables_mem_productChartRing Z i)⟩

def StableHenselization.restrictBase (E : StableHenselization Z g) (σ : E.S →ₐ[k] Ω) : productChartRing Z.R₁ a →ₐ[k] Ω := σ.comp (Subalgebra.inclusion E.baseRing_le)

def StableHenselization.restrictHom (E : StableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) : E.S →ₐ[k] E.S :=
  AlgHom.codRestrict ((h : Ω →ₐ[k] Ω).comp E.S.val) E.S (fun f => hh _ f.2)

def StableHenselization.compAut (E : StableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (σ : E.S →ₐ[k] Ω) : E.S →ₐ[k] Ω :=
  σ.comp (E.restrictHom h hh)

@[simp] theorem StableHenselization.compAut_apply (E : StableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (σ : E.S →ₐ[k] Ω)
    (f : E.S) : E.compAut h hh σ f = σ ⟨h f, hh _ f.2⟩ := rfl

@[simp] theorem StableHenselization.restrictBase_apply (E : StableHenselization Z g) (σ : E.S →ₐ[k] Ω) (f : productChartRing Z.R₁ a) :
    E.restrictBase σ f = σ ⟨f, E.baseRing_le f.2⟩ := rfl

def StableHenselization.IsPoint (E : StableHenselization Z g) (σ : E.S →ₐ[k] Ω) : Prop := IsCentredPoint E.S ![] σ

def StableHenselization.MovesBoundaryByUnits (E : StableHenselization Z g) (h : Ω ≃ₐ[k] Ω) : Prop := ∀ i, ∃ w ∈ E.S, ‖w‖ = 1 ∧ h (Z.R₁.x i) = Z.R₁.x i * w

end
end CompatibleAutomorphisms
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
