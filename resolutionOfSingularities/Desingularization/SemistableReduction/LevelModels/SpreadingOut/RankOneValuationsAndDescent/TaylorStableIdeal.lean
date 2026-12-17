import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def IsMonomialIdeal {kk : Type u} [Field kk] (g : ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] {R : Subalgebra g.vE.integer K} {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (I : Set K) : Prop :=
  I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q})

def IsTaylorStableIdeal {kk : Type u} [Field kk] (g : ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] {R : Subalgebra g.vE.integer K} {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (τ : K →ₐ[g.Eb] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = f) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsLogTranslation C 1 τ ∧ I ⊆ R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I = I ∧
    ∀ f ∈ I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn I (τ f)

def TaylorStableIsMonomialAtHorizontal : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) (πR : Set K),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) → ∀ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR)
    (τ : K →ₐ[g.Eb] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K), IsTaylorStableIdeal g C τ I → IsMonomialIdeal g C I

def TaylorStableIsMonomialAtVertical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (R : Subalgebra g.vE.integer K) (πR : Set K),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R → IsVertical g R → ∀ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR)
    (τ : K →ₐ[g.Eb] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K), IsTaylorStableIdeal g C τ I → IsMonomialIdeal g C I

def ExistsLevelAtVerticalPoint : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (R : Subalgebra g.vE.integer K) (πR : Set K), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R → IsVertical g R → ∀ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (f : K),
    ∃ L : FunctionFieldForm g K, f ∈ Set.range L.incl ∧ IsPointDefinedOver L R ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra R) ∧ (∀ i, (C.e i : K) ∈ Set.range L.incl) ∧
      (∀ i, C.y i ∈ Set.range L.incl) ∧ (∀ i, C.W i ∈ Set.range L.incl) ∧ ∀ s i, (C.t s i : g.Eb) ∈ L.E

theorem taylorStableIdealEqSpanTerms_of_horizontal_of_vertical (hH : TaylorStableIsMonomialAtHorizontal.{u}) (hV : TaylorStableIsMonomialAtVertical.{u}) (p : ℕ) [Fact p.Prime] {kk : Type u} [Field kk] [IsAlgClosed kk]
    [CharP kk p] (g : ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms g.vE := by
  intro K _ _ π R hR C τ I h0 hT hIdealSubset hsp hk
  by_cases hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)
  · exact hH kk g K R (π R) hR hU C τ I ⟨h0, hT, hIdealSubset, hsp, hk⟩
  · exact hV p kk g K R (π R) hR ⟨R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), hU⟩ C τ I ⟨h0, hT, hIdealSubset, hsp, hk⟩

end Desingularization.SemistableReduction.LevelSubrings
