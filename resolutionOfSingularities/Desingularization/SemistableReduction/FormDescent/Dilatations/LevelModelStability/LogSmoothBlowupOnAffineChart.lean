import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedBlowupChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BlowupChartGeneration
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalBlowupLargePower
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BlowupLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ConormalGeneration
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleCutNormality
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.BlowupChartIntegralClosure
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.DilatationInBlowupChart
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PowerMultiplierSet
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.AdjoinQuotientsFiniteGeneration
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ChartAlgebraFiniteGeneration
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartIntegralClosure
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
universe u

set_option maxHeartbeats 1600000 in
theorem logSmoothBlowupOnAffineChart_of_existsLift {kk : Type u} [Field kk] (g : RankOneBase kk) (hBa : ∀ L₀ : DiscreteSubfield g, SpecLocalizationProperties L₀.valuation)
    (hIa : ∀ (L₀ : DiscreteSubfield g) (K : Type u) [Field K] [Algebra L₀.E K], Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation K → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation (RatFunc K) → Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties L₀.valuation K)
    (hNo : IsNoetherianRingChartsAtLevels.{u}) (hLift : ExistsLiftOfLogSmoothChart g) : LogSmoothBlowupOnAffineChart g := by
  intro L₀ K K' _ _ _ _ O ξ ρ c y0 φ S 𝒜 hO hξ hρ hφπ hφ hcut hSf hSN hφS h𝒜f h𝒜 hcov hyMG hΔ hnfS hnftS hnfT hnftT
  have hB : SpecLocalizationProperties L₀.valuation := hBa L₀
  have hNF : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation K' := hnfT
  have hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties L₀.valuation K' := hIa L₀ K' hnfT hnftT
  have hLG : BlowupChartGeneratesClosureIdeal L₀.valuation := blowupChartGeneratesClosureIdeal_of_discretelyValued
  have hNP : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.EventuallyBlowupChartEqAdjoinIntegralClosurePow L₀.valuation K' := Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart.eventuallyBlowupChartEqAdjoinIntegralClosurePow_of_normalizationFinite hB hI hNF
  have hBI : Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart.DilatationLiesInBlowupChart L₀.valuation K' := Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart.dilatationLiesInBlowupChart_of_integralClosureProperties hB hI
  have hDG : GeneratesConormalOfPrincipalMinors L₀.valuation := generatesConormalOfPrincipalMinors_of_discretelyValued hB
  have hN : IsNoetherianRing O := hNo kk g _ L₀ K O (Or.inl hO.1)
  set x : Fin 0 → K := Fin.elim0 with hx
  have hxO : ∀ i, x i ∈ O := fun i => i.elim0
  have hxN : ∀ i, x i ∈ nonunitsIn ξ := fun i => i.elim0
  have hφO : (φ : K) ∈ O := by
    rw [hφπ]; exact O.algebraMap_mem (⟨L₀.subfieldUniformizer, (show L₀.valuation L₀.subfieldUniformizer < 1 from L₀.lt).le⟩ : L₀.valuation.integer)
  have hOξ : O ≤ ξ := by
    first
    | exact le_of_mem_spec hξ
    | exact (hB.spec_iff.1 hξ).2.1
  have hξl := (hB.spec_iff.1 hξ).1
  have hφ0 : (φ : K) ≠ 0 := hφ.2.1
  have h1π : ∀ R : Subalgebra L₀.valuation.integer K, IsUnitIn R (φ : K) → (1 : K) ∈ _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerIdeal L₀ K R := by
    intro R hR
    have h := (Submodule.span R {algebraMap L₀.E K L₀.subfieldUniformizer}).smul_mem (⟨(φ : K)⁻¹, hR.2.2⟩ : R) (Submodule.subset_span rfl)
    have e1 : ((⟨(φ : K)⁻¹, hR.2.2⟩ : R) • algebraMap L₀.E K L₀.subfieldUniformizer : K) = 1 := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      show (φ : K)⁻¹ * uniformizerInField L₀ K = 1
      rw [← hφπ, inv_mul_cancel₀ hφ0]
    rw [e1] at h; exact h
  have hcd := fun R (hR : R ∈ spec O) (hRξ : R ≤ ξ) (hRφ : IsUnitIn R (φ : K)) =>
    Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra.isNormal_and_trdeg_eq_of_isEtaleCutAt (ρ := ρ) hB hR hRξ hξ hρ (hcut R hR hRξ hRφ) x
  obtain ⟨_, _, htr⟩ := hcd ξ hξ le_rfl hφ
  have htr' : Algebra.trdeg L₀.E K = (c : Cardinal.{u}) + Algebra.trdeg L₀.E K' := by simpa using htr
  obtain ⟨t0, ht0⟩ := Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart.exists_pow_mul_mem_residueImage_of_mem_normalization hB hNF hO hξ hρ φ hφO hφ (fun R hR hRξ hRφ => (hcd R hR hRξ hRφ).1)
  have hNc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) := (hNF (residueImage_fg ρ hOξ hO.1) (isFractionSubalgebra_residueImage hB hξ hρ)).1
  obtain ⟨d1, hd1⟩ := hNP (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S hNc hSf hSN
  have hLf : ∀ A'' ∈ 𝒜, ∃ N : ℕ, ∀ (B A' C : Subalgebra L₀.valuation.integer K) (y : Fin c → K),
      IsLocalSubalgebra B → B ≤ ξ → A' ≤ B → uniformizerInField L₀ K ∈ nonunitsIn B →
      residueImage ρ B ∈ spec A'' → residueImage ρ B ≤ residueImage ρ A' → closureIdeal ξ B = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (Set.range y) →
      (∀ z ∈ A', z ∈ nonunitsIn ξ → z / uniformizerInField L₀ K ^ N ∈ closureIdeal ξ B) → C.FG → IsFractionSubalgebra C → B ∈ spec C →
      ∃ A₁, IsLogSmoothChart L₀ A₁ ∧ B ∈ spec A₁ ∧ spec A₁ ⊆ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization C) := by
    intro A'' hA''
    obtain ⟨N, hN'⟩ := hLift L₀ K' A'' (h𝒜 A'' hA'') hnfT hnftT
    exact ⟨N, fun B A' C y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      hN' K ξ B A' C ρ c y hξl h1 h2 h3 hρ (hφπ ▸ hφ) h4 h5 h6 h7 htr' h8 h9 h10 h11 hnfS hnftS⟩
  choose! Nf hNf using hLf
  refine ⟨t0 + 1, max d1 1, fun s hs d hd => ?_⟩
  obtain ⟨hJO, hJ0, hJc, hJ2, ⟨n0, hn0⟩, hJ5⟩ := Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart.preimageChartIntegralClosure_spec hI hρ hOξ hφO hφ hNc.2.2 hSN hφS ht0 hs
  obtain ⟨t1, ht1⟩ := exists_pow_mul_mem_nonUnitIdeal_sq_sup_span hB hN hO hξ hφO hφ0 x hxO (fun R hR hRξ hRφ => (hcd R hR hRξ hRφ).2.1)
  have hJφI : Submodule.span O (preimageChartIntegralClosure O ρ φ S s d) ≤ Submodule.span O {(φ : K)} ⊔ nonUnitIdeal O ξ := by
    refine Submodule.span_le.2 (fun f hf => ?_)
    obtain ⟨u, huO, hu⟩ := hJ2 f hf
    refine Submodule.mem_sup.2 ⟨φ * u, ?_, f - φ * u, (mem_nonUnitIdeal_iff hξl hOξ).2 ⟨O.sub_mem (hJO hf)
      (O.mul_mem hφO huO), hu⟩, by ring⟩
    have := Submodule.smul_mem (Submodule.span O {(φ : K)}) (⟨u, huO⟩ : O) (Submodule.mem_span_singleton_self _)
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
  have hI1 : nonUnitIdeal O ξ ≤ 1 := fun f hf => mem_one_submodule_of_mem ((mem_nonUnitIdeal_iff hξl hOξ).1 hf).1
  obtain ⟨eL, hL⟩ := hLG O ξ (nonUnitIdeal O ξ) (Submodule.span O (preimageChartIntegralClosure O ρ φ S s d)) (infSubmodule hOξ (nonUnitIdeal O ξ) (sqMaxIdealSupSpan ξ x))
    0 c t1 x hN hξl hOξ (fun f => mem_nonUnitIdeal_iff hξl hOξ)
    (fun f hf => Submodule.subset_span (hJ5 f ((mem_nonUnitIdeal_iff hξl hOξ).1 hf).1 ((mem_nonUnitIdeal_iff hξl hOξ).1 hf).2))
    (Submodule.span_le.2 fun f hf => mem_one_submodule_of_mem (hJO hf))
    (fun i => i.elim0) (fun m hm => ((mem_infSubmodule_iff hOξ (I := nonUnitIdeal O ξ) (M := sqMaxIdealSupSpan ξ x)).1 hm).1)
    (pow_mul_le_of_le_span_sup hφO hJφI hI1 (fun m hm => ((mem_infSubmodule_iff hOξ (I := nonUnitIdeal O ξ) (M := sqMaxIdealSupSpan ξ x)).1 hm).1) le_sup_left t1 ht1)
  refine ⟨max (max eL (h𝒜f.toFinset.sup Nf)) 1, fun e he g hg0 R' => ?_⟩
  intro Js hgJ hR' hR'ξ hR'π
  have he1 : 1 ≤ e := le_of_max_le_right he
  have heL : eL ≤ e := le_trans (le_max_left _ _) (le_of_max_le_left he)
  have heN : h𝒜f.toFinset.sup Nf ≤ e := le_trans (le_max_right _ _) (le_of_max_le_left he)
  have hR'l := hB.spec_iff.1 hR'
  have hadj : Algebra.adjoin L₀.valuation.integer ((O : Set K) ∪ (fun f => f / g) '' Js) ≤ R' := by
    first
    | exact (le_normalization _).trans (le_of_mem_spec hR')
    | exact (_root_.Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra.le_normalization _).trans (hB.spec_iff.1 hR').2.1
  have hOR : O ≤ R' := fun z hz => hadj (Algebra.subset_adjoin (Or.inl hz))
  have hR'g : ∀ h ∈ Js, h / g ∈ R' := fun h hh => hadj (Algebra.subset_adjoin (Or.inr ⟨h, hh, rfl⟩))
  obtain ⟨j, hjJ, hjξ, hJR, hxR, hIdealSubset, hgU⟩ := exists_generator_of_weightedCenterIdeal_div_mem hB hOR hR'ξ hR'l.1 hξl hJO
    ⟨_, hn0, isUnitIn_pow hφ n0⟩ x hxO hxN e hg0 hgJ hR'g
  have hj0 := hjξ.2.1
  have hCR := chartAlgebra_le (x := x) (e := e) hξl hOR hR'ξ hJR hxR hIdealSubset
  obtain ⟨B, ⟨hBC, hDom⟩, -⟩ := hB.centre hR'l.1 hCR
  have hBl := (hB.spec_iff.1 hBC).1
  have hBloc := (hB.spec_iff.1 hBC).2
  have hBξ : B ≤ ξ := hDom.1.trans hR'ξ
  have hCB' := hBloc.1
  have hOB : O ≤ B := le_chartAlgebra.trans hCB'
  have hO1B : adjoinQuotientsSpan O (preimageChartIntegralClosure O ρ φ S s d) j ≤ B := adjoinQuotientsSpan_le_chartAlgebra.trans hCB'
  obtain ⟨hcl1, hcl2, hcl3⟩ := hL e heL (2 * e) (by omega) j (Submodule.subset_span hjJ) hjξ B hBl hBξ hBloc
  have hTl := isLocalSubalgebra_residueImage hρ hBξ hBl
  have hTloc := residueImage_isLocalizationOf_adjoin hρ hOξ hBξ hOB hJO (j := ⟨j, hOξ (hJO hjJ)⟩) hjξ (s := s) hφ hJ0
    (fun h hh => (hJc h hh).2) hO1B hcl2
  obtain ⟨a, haS, ha0, hTspec, -⟩ := hBI (residueImage ρ O) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (residueImage ρ B) S (ρ φ ^ s)
    (ρ ⟨j, hOξ (hJO hjJ)⟩) d (le_normalization _) hSf hSN (by omega) (pow_ne_zero _ (residueMap_ne_zero_of_isUnitIn hρ hφ))
    (residueMap_ne_zero_of_isUnitIn hρ (b := ⟨j, hOξ (hJO hjJ)⟩) hjξ) (hd1 d (le_of_max_le_left hd)) (fun h hh => (hJc h hh).1)
    (hJ0 j hjJ _) hTl hTloc
  have hNormalizationLeResidueImage : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O) ≤ residueImage ρ B := by
    intro z hz
    first
    | exact le_of_mem_spec hTspec (le_normalization _ (Algebra.subset_adjoin (Or.inl hz)))
    | exact (hB.spec_iff.1 hTspec).2.1 (_root_.Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra.le_normalization _ (Algebra.subset_adjoin (Or.inl hz)))
  obtain ⟨y, hyI, hyσ⟩ : ∃ y : Fin c → K, (∀ l, y l ∈ nonUnitIdeal O ξ) ∧ ∀ h ∈ nonUnitIdeal O ξ, ∃ (σ : K) (α : Fin c → K) (N : ℕ),
      σ ∈ Submodule.span O (preimageChartIntegralClosure O ρ φ S s d) ^ N ∧ (∀ l, α l ∈ Submodule.span O (preimageChartIntegralClosure O ρ φ S s d) ^ N) ∧
      IsUnitIn B (σ / j ^ N) ∧ σ * h - ∑ l, α l * y l ∈ infSubmodule hOξ (nonUnitIdeal O ξ) (sqMaxIdealSupSpan ξ x) := by
    obtain ⟨g', hg'0, hg'⟩ := hΔ a haS ha0 _ hTspec
    obtain ⟨f, hfI, hfα⟩ := hDG ξ ρ c y0 (closureIdeal ξ O) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (residueImage ρ B) g' hξl hρ hyMG
      (fun f hf => hf.2 hOξ) hTl hNormalizationLeResidueImage hg'0 hg'
    exact ⟨f, fun l => (mem_nonUnitIdeal_iff hξl hOξ).2 ⟨(hfI l).1, (hfI l).2 hOξ⟩,
      exists_mul_sub_sum_mem_infSubmodule hρ hξl hOξ hBξ hJO hjJ hjξ hcl2 f hfI hfα x⟩
  have hclB := hcl3 y hyI hyσ
  have hclB' : closureIdeal ξ B = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (Set.range fun l => y l / j ^ (2 * e)) := by
    rw [hclB, Set.range_eq_empty, Set.empty_union]
  have hIB : ∀ f ∈ O, f ∈ nonunitsIn ξ → f / j ^ (2 * e) ∈ B := fun f hfO hfN =>
    hCB' (Algebra.subset_adjoin (Or.inr ⟨f, (mem_nonUnitIdeal_iff hξl hOξ).2 ⟨hfO, hfN⟩, rfl⟩))
  have hjB : j ∈ B := hOB (hJO hjJ)
  have hwB : j / φ ∈ B := div_mem_of_sub_mul_mem_nonunitsIn hBl hBξ hOB hφO hφ0 (hJO hjJ) hjξ he1 (hJ2 j hjJ) hIB
  have hφB : (φ : K) ∈ nonunitsIn B := ⟨hOB hφO, fun h => hR'π.2 (isUnitIn_of_le hDom.1 h)⟩
  have hφT : ρ φ ∈ nonunitsIn (residueImage ρ B) := by
    refine ⟨mem_residueImage_iff.2 ⟨φ, hOB hφO, rfl⟩, fun h => hφB.2 ?_⟩
    obtain ⟨w, hwB', hw⟩ := mem_residueImage_iff.1 h.2.2
    have h1 : ρ (1 - φ * w) = 0 := by
      rw [map_sub, map_one, map_mul, hw, mul_inv_cancel₀ h.2.1, sub_self]
    have h2 : (1 : K) - φ * w ∈ nonunitsIn ξ := ⟨(1 - φ * w : ξ).2, (hρ.2 _).1 h1⟩
    have h3 : IsUnitIn B (1 - (1 - (φ : K) * w)) := isUnitIn_one_sub_of_mem_nonunitsIn hBl hBξ (B.sub_mem B.one_mem (B.mul_mem (hOB hφO) hwB')) h2
    rw [sub_sub_cancel] at h3
    refine ⟨hOB hφO, hφ0, ?_⟩
    have e1 : (φ : K)⁻¹ = w * ((φ : K) * w)⁻¹ := by
      have hw0 : (w : K) ≠ 0 := fun h0 => h3.2.1 (by rw [h0, mul_zero])
      field_simp
    rw [e1]; exact B.mul_mem hwB' h3.2.2
  obtain ⟨A'', hA''𝒜, hTA''⟩ := hcov a haS ha0 _ hTspec hφT
  have hNe : Nf A'' ≤ e := le_trans (Finset.le_sup (f := Nf) (h𝒜f.mem_toFinset.2 hA''𝒜)) heN
  have hA'z : ∀ z ∈ localizationAtUnits B (adjoinQuotientsSpan O (preimageChartIntegralClosure O ρ φ S s d) j), z ∈ nonunitsIn ξ → z / uniformizerInField L₀ K ^ Nf A'' ∈ closureIdeal ξ B := by
    rintro _ ⟨n, hn, s', hs', hsU, rfl⟩ hzN
    have hnN : n ∈ nonunitsIn ξ := by
      have e1 : n = s' * (n / s') := by field_simp [hsU.2.1]
      rw [e1]; exact mul_mem_nonunitsIn (hBξ hsU.1) hzN
    have h1 := hcl1 n hn hnN
    rw [show 2 * e - e = e by omega] at h1
    obtain ⟨h1B, h1N⟩ := (mem_closureIdeal_iff hBξ).1 h1
    obtain ⟨e', rfl⟩ : ∃ e', e = Nf A'' + e' := ⟨e - Nf A'', by omega⟩
    rw [← show (φ : K) = uniformizerInField L₀ K from hφπ]
    have e2 : n / s' / (φ : K) ^ Nf A'' = ((j / φ) ^ Nf A'' * j ^ e' * s'⁻¹) * (n / j ^ (Nf A'' + e')) := by
      have := hsU.2.1
      rw [pow_add, div_pow]; field_simp
    rw [e2]
    have hb : (j / φ) ^ Nf A'' * j ^ e' * s'⁻¹ ∈ B := B.mul_mem (B.mul_mem (B.pow_mem hwB _) (B.pow_mem hjB _)) hsU.2.2
    exact (mem_closureIdeal_iff hBξ).2 ⟨B.mul_mem hb h1B, mul_mem_nonunitsIn (hBξ hb) h1N⟩
  have hTA' : residueImage ρ B ≤ residueImage ρ (localizationAtUnits B (adjoinQuotientsSpan O (preimageChartIntegralClosure O ρ φ S s d) j)) := by
    intro z hz
    obtain ⟨w, hwB', rfl⟩ := mem_residueImage_iff.1 hz
    obtain ⟨n, hn, s', hs', hsU, hcl⟩ := hcl2 w hwB'
    have hns : n / s' ∈ ξ := by
      rw [div_eq_mul_inv]; exact ξ.mul_mem (hBξ (hO1B hn)) (hBξ hsU.2.2)
    refine mem_residueImage_iff.2 ⟨⟨n / s', hns⟩, ⟨n, hn, s', hs', hsU, rfl⟩, ?_⟩
    exact (residueMap_eq_of_sub_mem_nonunitsIn hρ w.2 hns ((mem_closureIdeal_iff hBξ).1 hcl).2).symm
  have hu : g / j ^ (e + 2 * e + 1) ∈ B := hCB' (div_pow_mem_chartAlgebra hξl hOξ hjJ hj0 g hgJ)
  have huB : IsUnitIn B (g / j ^ (e + 2 * e + 1)) := by
    by_contra hc; exact (hDom.2 ⟨hu, hc⟩).2 hgU
  have hsub : ∀ h ∈ Js, h / g ∈ B := by
    intro h hh
    have e1 : h / g = h / j ^ (e + 2 * e + 1) * (g / j ^ (e + 2 * e + 1))⁻¹ := by
      field_simp
    rw [e1]; exact B.mul_mem (hCB' (div_pow_mem_chartAlgebra hξl hOξ hjJ hj0 h hh)) huB.2.2
  have hDB : adjoinQuotients O Js g ≤ B :=
    Algebra.adjoin_le (Set.union_subset (fun z hz => hOB hz) (by rintro _ ⟨h, hh, rfl⟩; exact hsub h hh))
  have hJsO : Js ⊆ O := by
    intro z hz
    rw [show Js = _ from weightedCenterIdeal_eq_span_mul_coordinateFactorSet O ξ (preimageChartIntegralClosure O ρ φ S s d) x e] at hz
    refine span_subset_of_subset ?_ hz
    rintro _ ⟨a', ha', b', hb', rfl⟩
    exact O.mul_mem (hJO ha') (coordinateFactorSet_subset hJO hxO hb')
  have hDfrac : IsFractionSubalgebra (adjoinQuotients O Js g) := by
    intro z
    obtain ⟨u, hu', w, hw, hw0, rfl⟩ := hO.2.1 z
    exact ⟨u, Algebra.subset_adjoin (Or.inl hu'), w, Algebra.subset_adjoin (Or.inl hw), hw0, rfl⟩
  obtain ⟨A₁, hA₁, hBA₁, hA₁sub⟩ := hNf A'' hA''𝒜 B (localizationAtUnits B (adjoinQuotientsSpan O (preimageChartIntegralClosure O ρ φ S s d) j)) (adjoinQuotients O Js g)
    (fun l => y l / j ^ (2 * e)) hBl hBξ (localizationAtUnits_le hO1B) (hφπ ▸ hφB) hTA'' hTA' hclB' hA'z
    (DilatationCharts.BlowupChartAlgebra.adjoinQuotients_fg hB hN hO.1 hJsO g) hDfrac (mem_spec_adjoinQuotients hB hξl hOξ hjJ hj0 hg0 hBC hDB huB)
  have hBblc : B ∈ spec (normalizedBlowupChart O Js g) := hA₁sub hBA₁
  have hR'le : normalizedBlowupChart O Js g ≤ R' := by
    first
    | exact le_of_mem_spec hR'
    | exact (hB.spec_iff.1 hR').2.1
  have hRB : R' = B := by
    obtain ⟨R₀, -, huniq⟩ := hB.centre hR'l.1 hR'le
    rw [huniq R' ⟨hR', le_rfl, subset_rfl⟩, huniq B ⟨hBblc, hDom⟩]
  rw [hRB]
  exact ⟨A₁, hA₁, hBA₁, hA₁sub⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
