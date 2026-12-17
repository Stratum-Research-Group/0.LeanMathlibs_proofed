import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EtaleToroidalChartLift
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AwayLocalization
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GordanLemma
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.BlowupChartIntegralClosure
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueMonoidTermAlgebra
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.IntegrallyClosedPolynomialRings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogCoordinateIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LiftOfPolytopeMonoid
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
noncomputable section
open scoped BigOperators
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.EtaleLogChart
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem monoidTermAlgebra_polytopeMonoid_fg (L₀ : DiscreteSubfield g) {Ks : Type u} [Field Ks] [Algebra L₀.E Ks] {r n m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (hm : 0 < m) (e : Fin r → Ksˣ)
    (w : Fin n → Ks) : (monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) w (Fin.elim0 : Fin 0 → Ks)).FG := by
  classical
  obtain ⟨G, hG1, hG2⟩ := polytopeMonoidFG g L₀ r m t hm
  rw [Subalgebra.fg_def]
  refine ⟨(fun s => monomialTerm e s) '' (G : Set (L₀.E × (Fin r → ℤ))) ∪ Set.range w,
    (G.finite_toSet.image _).union (Set.finite_range w),
    le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · rintro x (⟨s, hs, rfl⟩ | hx)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨s, (hG1 s hs).1, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
  · rintro x ((⟨q, hq, rfl⟩ | hx) | ⟨i, -⟩)
    · obtain ⟨ν, c, hc, h1, h2⟩ := hG2 q hq
      have hq' : q = (c * ∏ s ∈ G, s.1 ^ ν s, ∑ s ∈ G, ν s • s.2) := Prod.ext h1 h2
      rw [hq', Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mul_prod_pow, SetLike.mem_coe]
      have hcm : algebraMap L₀.E Ks c ∈ Algebra.adjoin L₀.valuation.integer
          ((fun s => monomialTerm e s) '' (G : Set (L₀.E × (Fin r → ℤ))) ∪ Set.range w) :=
        Subalgebra.algebraMap_mem _ (⟨c, hc⟩ : L₀.valuation.integer)
      have hgen : ∀ s ∈ G, monomialTerm e s ∈ Algebra.adjoin L₀.valuation.integer
          ((fun s => monomialTerm e s) '' (G : Set (L₀.E × (Fin r → ℤ))) ∪ Set.range w) :=
        fun s hs => Algebra.subset_adjoin (Or.inl ⟨s, hs, rfl⟩)
      exact mul_mem hcm (prod_mem fun s hs => pow_mem (hgen s hs) _)
    · exact Algebra.subset_adjoin (Or.inr hx)
    · exact i.elim0
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.EtaleLogChart
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.EtaleLogChart
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart
universe u

theorem etaleLiftOfLogSmoothChart_of_integrallyClosed {kk : Type u} [Field kk] (g : RankOneBase kk) (hB : ∀ L₀ : DiscreteSubfield g, SpecLocalizationProperties L₀.valuation)
    (hU : ∀ L₀ : DiscreteSubfield g, EtaleOfFormallyUnramifiedInjective L₀.valuation) (hN : LogSmoothChartIntegrallyClosed g) : EtaleLiftOfLogSmoothChart g := by
  intro L₀ Ks TargetResidueField _ _ _ _ A'' r s m t eb zb hA'' hm ξ B C ρ c y e z hξ hBl hBξ hρ hT hcl htr he hQ hz hC hCf hBC hnfS hnftS hnfT hnftT
  obtain ⟨hAc, hmr, ⟨hPA, hEt⟩, hLI⟩ := hA''
  have hyB : ∀ l, y l ∈ B := fun l => by
    have : y l ∈ closureIdeal ξ B := by rw [hcl]; exact Submodule.subset_span ⟨l, rfl⟩
    exact this.1
  have hPB : monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) (Fin.append z y) (Fin.elim0 : Fin 0 → Ks) ≤ B :=
    monoidTermAlgebra_le _ _ _ _ _ hQ (fun i => by
      refine Fin.addCases (fun i => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact (hz i).1
      · rw [Fin.append_right]; exact hyB l) (fun i => i.elim0)
  have hEss : Algebra.EssFiniteType L₀.valuation.integer B := by
    have hle : C ≤ B := (((hB L₀).spec_iff.1 hBC).2).1
    obtain ⟨p, hpP, -, -, hIsLoc⟩ := (hB L₀).atPrime hle hBC
    let R := L₀.valuation.integer
    letI : CommRing C := C.toCommRing
    letI : CommRing B := B.toCommRing
    letI aCB : Algebra C B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    let aRC : Algebra R C := C.algebra
    let aRB : Algebra R B := B.algebra
    have : IsLocalization.AtPrime B p := hIsLoc
    have : Algebra.FiniteType L₀.valuation.integer C := (Subalgebra.fg_iff_finiteType C).1 hC
    have : Algebra.EssFiniteType C B := Algebra.EssFiniteType.of_isLocalization B p.primeCompl
    letI : @IsScalarTower R C B aRC.toSMul aCB.toSMul aRB.toSMul :=
      @IsScalarTower.of_algebraMap_eq R C B inferInstance C.toCommSemiring B.toSemiring
        aRC aCB aRB (fun _ => rfl)
    exact Algebra.EssFiniteType.comp L₀.valuation.integer C B
  have hUn := formallyUnramified_of_isEtaleInclusion_residue (hB L₀) hBl hBξ hρ hT hcl he (fun i => (hz i).2) hPA hEt hEss hPB
  have htT := trdeg_eq_of_isEtaleInclusion (hB L₀) hAc hPA hEt hLI
  have htr' : Algebra.trdeg L₀.E Ks = ((r + (s + c) : ℕ) : Cardinal.{u}) := by
    rw [htr, htT]; push_cast; ring
  obtain ⟨hind, A₁, hA₁, hEt₁, hBA₁, hsub⟩ :=
    Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart.logMonomialsLinearIndependent_and_exists_etale_chart (hB L₀) hnfS (hU L₀) hC hCf hBC hPB hUn
      (Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.EtaleLogChart.monoidTermAlgebra_polytopeMonoid_fg L₀ t hm e _)
      (hN L₀ Ks r (s + c) m t e (Fin.append z y) hmr) htr'
  exact ⟨A₁, ⟨hA₁, hmr, hEt₁, hind⟩, hBA₁, hsub⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
