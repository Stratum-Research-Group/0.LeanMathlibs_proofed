import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalDilatation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalPointConditions
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogChartTerms
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatedAlgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NonunitsInAdjoin
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.MonomialIdealGenerators
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationReduction
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped BigOperators NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem blowupPointIsToroidal_of_stableBoundaryPowMul [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, SpecLocalizationProperties L.valuation) (hV : ∀ L : DiscreteSubfield g, VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g)
    (hO : IsGoodIdealClosedUnderOps g) (hC : ClosureIsGoodIdeal g) (hH : MonomialIdealsCoherentStable g) (hR : PreimageIntegralClosureGood g) (hAu : StableBoundaryPowMulIntegralClosure kk) : BlowupPointIsToroidal g := by
  classical
  intro X D hD hX Hf hHf s d hs M'
  refine ⟨0, fun P _ _ _ hAt M₁ M co h ν c1 c2 c3 c4 c5 => ?_⟩
  have hS : LocalBlowupConditions D co h M' ν := ⟨hD, hX, hAt, ⟨M₁, c1⟩, ⟨Hf, M, c2⟩, c3, c4⟩
  obtain ⟨m, t, ε, As, hε1, hε2, hch, hBsA, hcarr⟩ := c5
  have hB' := hB X.L.toDiscreteSubfieldOver
  have hN' := hN X.L
  have hv : IsInClosedFiber X.L X.ξ := hX.set.str.1
  have hπ0 : X.L.uniformizerForm ≠ 0 := LocalBlowupConditions.uniformizerForm_ne_zero X
  have hloc : IsLocalSubalgebra P.R' := isLocalSubalgebra_point hAt
  have hR'n : IsNormal P.R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_of_mem_spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_normalization hB' _) hAt.sp
  have hm0 : 0 < m := by
    by_contra h0
    have h00 : m = 0 := by omega
    subst h00
    have h1 : ((1 : X.L.E) * X.L.subfieldUniformizer ^ (-1 : ℤ), (0 : Fin (D.r + co.C.r) → ℤ)) ∈ polytopeMonoid X.L.toDiscreteSubfieldOver t := fun s => s.elim0
    have h2 := ((hcarr 1 (-1) 0 (map_one _)).1 h1).1
    have h3 : D.monomial ((-1 : ℤ), fun i => (0 : Fin (D.r + co.C.r) → ℤ) (Fin.castAdd _ i)) = X.L.uniformizerForm⁻¹ := by simp [MonomialData.monomial, Desingularization.SemistableReduction.LevelIdeals.Dilatation.laurentMonomial]
    rw [h3] at h2
    exact hv.2 ⟨hv.1, hπ0, h2⟩
  have hXle : adjoinSet P.centerDilatedAlgebra (Set.range fun k => normalizedMonomial D co h (D.q k)) ≤ P.R' := adjoin_le (chartLocalRing_le_point hAt) (by rintro _ ⟨k, rfl⟩; exact (c3.mem k).1)
  have hBsR' : sharpCenterAlgebra D co h ≤ P.R' := centerOn_le hXle
  have hB1Bs : P.centerDilatedAlgebra ≤ sharpCenterAlgebra D co h := (le_adjoin _ _).trans (le_centerOn _ _)
  have hAsBs : As ≤ sharpCenterAlgebra D co h := LocalSubalgebras.le_of_mem_spec hBsA
  let q' : Fin D.l → X.L.E × (Fin (D.r + co.C.r) → ℤ) := fun k =>
    (X.L.subfieldUniformizer ^ (D.q k).1, Fin.append (D.q k).2 (fun i => ν k i - ((4 * P.e * D.generatorLevel k : ℕ) : ℤ) * (co.μ i : ℤ)))
  have hterm : ∀ k, ∃ u, IsUnitIn P.centerDilatedAlgebra u ∧ h (D.generatorMonomial k) / P.j ^ (4 * P.e * D.generatorLevel k) = u * monomialTerm ε (q' k) := by
    intro k
    obtain ⟨u, hu, e1⟩ := exists_unit_div_generator_pow_eq hS k (4 * P.e * D.generatorLevel k)
    exact ⟨u, hu, by rw [e1, monomialTerm_append_eq_levelMonomial_mul D co h ε hε1 hε2]⟩
  have hxk : ∀ k, (D.generatorMonomial k, D.generatorLevel k) ∈ D.monomialLevelList := fun k => (List.mem_ofFn' _ _).2 ⟨k, rfl⟩
  have hxQ : ∀ k, D.generatorMonomial k ∈ D.monomialList := fun k => List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)
  have hTS' : ∀ q ∈ Finset.univ.image q', monomialTerm ε q ∈ P.R' := by
    intro q hq
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨u, hu, e1⟩ := hterm k
    have h1 : h (D.generatorMonomial k) / P.j ^ (4 * P.e * D.generatorLevel k) ∈ P.R' :=
      chartBase_le_point hAt (subset_adjoin _ _ ⟨(D.generatorMonomial k, D.generatorLevel k), hxk k, h (D.generatorMonomial k), (c2.mem _ (hxQ k)).2, rfl⟩)
    have e2' : monomialTerm ε (q' k) = u⁻¹ * (h (D.generatorMonomial k) / P.j ^ (4 * P.e * D.generatorLevel k)) := by
      rw [e1, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
    rw [e2']
    exact mul_mem (chartLocalRing_le_point hAt hu.2.2) h1
  have hT0 : ∀ q ∈ Finset.univ.image q', q.1 ≠ 0 := by
    intro q hq
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    exact zpow_ne_zero _ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := X.L.valuation))
  have hu : ¬ IsUnitIn P.R' X.L.uniformizerForm := fun hu => hv.2 (LocalSubalgebras.IsUnitIn.mono hAt.le hu)
  obtain ⟨m', t', A₁, hch1, hAA1, hTA1, hA1R'⟩ := exists_isLogChartWith_mem_terms_le X.L hB' hN' hch hm0 (Finset.univ.image q') hT0 hR'n (hAsBs.trans hBsR') hTS' hu
  have hR''sp := centerOn_mem_spec hloc hA1R'
  have hR''loc := isLocalSubalgebra_centerOn hloc hA1R'
  have hR''dom := dominates_centerOn hloc hA1R'
  have hR''n : IsNormal (centerOn P.R' A₁) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_of_mem_spec hch1.1.2.2 hR''sp
  have hBsR'' : sharpCenterAlgebra D co h ≤ centerOn P.R' A₁ := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB'.spec_iff.1 hBsA).2.2 x hx
    exact (mem_centerOn_iff hloc hA1R').2 ⟨a, hAA1 ha, b, hAA1 hb, LocalSubalgebras.IsUnitIn.mono hBsR' hbu, rfl⟩
  have hB0R'' : P.dilatedAlgebra D.monomialLevelList ≤ centerOn P.R' A₁ := by
    refine adjoin_le (((le_centerOn _ _).trans hB1Bs).trans hBsR'') ?_
    rintro _ ⟨x, hx, f, hf, rfl⟩
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    obtain ⟨u, hu, e1⟩ := hterm k
    have hh0 := hS.apply_generatorMonomial_ne_zero k
    have e3 : f / P.j ^ (4 * P.e * D.generatorLevel k) = f / h (D.generatorMonomial k) * (h (D.generatorMonomial k) / P.j ^ (4 * P.e * D.generatorLevel k)) := by
      rw [div_mul_div_cancel₀ hh0]
    show f / P.j ^ (4 * P.e * D.generatorLevel k) ∈ centerOn P.R' A₁
    rw [e3, e1]
    exact mul_mem (hBsR'' (hB1Bs (c2.gen _ (hxQ k) f hf)))
      (mul_mem (hBsR'' (hB1Bs hu.1)) (le_centerOn _ _ (hTA1 _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩))))
  have hnB0 : normalization (P.dilatedAlgebra D.monomialLevelList) ≤ centerOn P.R' A₁ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalization_le hB' hB0R'' hR''n
  have hR'R'' : P.R' ∈ spec (centerOn P.R' A₁) := hB'.mid hAt.sp hnB0 hR''dom.1
  have hEq : P.R' = centerOn P.R' A₁ :=
    (hB'.centre hloc hR''dom.1).unique ⟨hR'R'', LocalSubalgebras.dominates_refl _⟩ ⟨hB'.self hR''loc, hR''dom⟩
  have hR'A1 : P.R' ∈ spec A₁ := by rw [hEq]; exact hEq ▸ hR''sp
  have hY : IsSeparatedVariety X.Y := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.isSeparatedVariety_of_verticalSetting hV hN hX.set
  have hJ := isGoodIdeal_dilatationIdeal hO hC hH hR hAu hD hX P.s P.d P.e
  have hmem := blowupPoint_mem_normalizedBlowup hD hv hAt
  obtain ⟨⟨c, -, -, hcc, hc⟩, -⟩ := (hN'.var hY hJ.idl).1
  have hmem' := hmem
  rw [hc] at hmem'
  obtain ⟨A2, hA2c, hR'A2⟩ := Set.mem_iUnion₂.1 hmem'
  have hA2sub : spec A2 ⊆ normalizedBlowup X.Y (X.dilatationIdeal D.monomialLevelList P.s P.d P.e) := fun S hS' => by
    rw [hc]; exact Set.mem_iUnion₂.2 ⟨A2, hA2c, hS'⟩
  obtain ⟨f, hf, g', hg', hfu, hgu, hfg⟩ := hB'.refine hch1.1 (hcc A2 hA2c) hR'A1 hR'A2
  refine ⟨away A₁ f, ⟨_, _, _, t', ε, _, logChartAway_of_specLocalization X.L hB' A₁ _ _ _ t' ε _ f hch1 hf hfu.2.1⟩, ?_, ?_⟩
  · rw [(hB'.away_chart hch1.1 hf hfu.2.1).2]; exact ⟨hR'A1, hfu⟩
  · intro S hS'
    rw [hfg, (hB'.away_chart (hcc A2 hA2c) hg' hgu.2.1).2] at hS'
    exact hA2sub hS'.1

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
