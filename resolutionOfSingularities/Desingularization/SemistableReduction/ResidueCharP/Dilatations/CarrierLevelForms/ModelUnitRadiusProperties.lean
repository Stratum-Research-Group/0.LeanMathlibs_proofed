import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CutMonomialTerms
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitMinorIntegralPoint
open scoped NNReal BigOperators
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {T T' : Subalgebra vk.integer K}

private theorem span_subset_of_subset_over_valuationInteger {S : Set K} (h : S ⊆ T) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span T S ⊆ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact T.zero_mem
  | add a b _ _ h1 h2 => exact T.add_mem h1 h2
  | smul a b _ h1 => exact T.mul_mem a.2 h1

private theorem isUnitIn_mono (h : T ≤ T') {x : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T x) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

private theorem isUnitIn_mul_over_valuationInteger {x y : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T x) (hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T y) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T (x * y) :=
  ⟨T.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact T.mul_mem hx.2.2 hy.2.2⟩

private theorem isUnitIn_inv_over_valuationInteger {x : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T x) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

private theorem isUnitIn_left_of_isUnitIn_mul_div {a f x : K} (hf : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T f) (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T (a * f / x))
    (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T x) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T a := by
  have e : a = a * f / x * x * f⁻¹ := by
    have := hf.2.1
    have := hx.2.1
    field_simp
  rw [e]
  exact isUnitIn_mul_over_valuationInteger (isUnitIn_mul_over_valuationInteger hu hx) (isUnitIn_inv_over_valuationInteger hf)

private theorem isUnitIn_den_of_isUnitIn_mul_div {a f x : K} (ha : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T a) (hf : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T f)
    (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T (a * f / x)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T x := by
  have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, div_zero])
  have e : x = a * f * (a * f / x)⁻¹ := by
    have := hf.2.1
    have := ha.2.1
    field_simp
  rw [e]
  exact isUnitIn_mul_over_valuationInteger (isUnitIn_mul_over_valuationInteger ha hf) (isUnitIn_inv_over_valuationInteger hu)
end

theorem existsLogCoordNonUnitTerms_of_pointsOfLogChartGood (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood g.vE) :
    ExistsLogCoordNonUnitTerms g := by
  intro A L 𝔰 G Y ξ φ h R hRY hRξ h1 R₀ hR₀X hPt hdn hle0
  obtain ⟨hRG, hcutR⟩ := h.mem_good_and_cut_of_one_mem_boundary R hRY hRξ h1
  obtain ⟨A', ⟨r, s, m, t, e, z, hC⟩, hRA', hA'G⟩ := h.gok.lg R hRG
  have hlt : g.vE A.F.ϖ < 1 := by
    have h1 : ((g.vE A.F.ϖ : ℝ≥0) : ℝ) < 1 := by
      rw [A.F.nrm]; exact Real.exp_lt_one_iff.2 (by norm_num)
    exact_mod_cast h1
  have hne : A.F.ϖ ≠ 0 := by
    intro h0
    have h1 := A.F.nrm
    rw [h0, map_zero] at h1
    exact absurd h1.symm (Real.exp_pos _).ne'
  have hL := adjoinedChartIsEtaleLogChart g g.E₀ A.K L A' r s m t e z hC A.F.ϖ hne hlt
  obtain ⟨Ac, hAc, hR₀Ac, -⟩ := hVo.pt A.F.var hR₀X
  obtain ⟨hloc, hnorm, -⟩ := hBo.pt ⟨Ac, hAc, hR₀Ac⟩
  obtain ⟨hP, -⟩ := hC.2.2.1
  have hA'R : A' ≤ R := by
    obtain ⟨q, hq, hRq⟩ := hRA'
    rw [hRq]
    exact fun x hx => RestrictedLocalization.mem_localizationAt_of_mem _ hx
  have h𝔰R : 𝔰 R ⊆ R := by
    obtain ⟨S, -, hSA, -, hS⟩ := h.mod.idl A' hC.1 (hA'G.trans h.gok.op.1)
    rw [hS R hRA']
    exact span_subset_of_subset_over_valuationInteger (fun x hx => hA'R (hSA hx))
  have hupS : extendedIdeal L 𝔰 R₀ ⊆ R₀ := by
    refine span_subset_of_subset_over_valuationInteger ?_
    rintro x ⟨y, hy, rfl⟩
    rw [hdn] at hy
    have : y ∈ L.restrictSubalgebra R₀ := hdn ▸ h𝔰R hy
    exact this
  have h1up : (1 : A.K) ∈ extendedIdeal L 𝔰 R₀ :=
    Submodule.subset_span ⟨1, by rw [hdn]; exact h.gok.one R hRG, map_one _⟩
  have hR₀n : R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (extendedIdeal L 𝔰) := by
    refine ⟨R₀, hR₀X, 1, h1up, one_ne_zero, _, rfl, ?_, ⟨le_rfl, subset_rfl⟩⟩
    have hB1 : Algebra.adjoin g.vE.integer ((R₀ : Set A.K) ∪ (fun f => f / 1) '' extendedIdeal L 𝔰 R₀) = R₀ := by
      refine le_antisymm (Algebra.adjoin_le ?_) (fun x hx => Algebra.subset_adjoin (Or.inl hx))
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hx
      · show y / 1 ∈ R₀
        rw [div_one]
        exact hupS hy
    rw [hB1]
    have hB2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization R₀ = R₀ :=
      le_antisymm (Algebra.adjoin_le fun x hx => hnorm x hx)
        (fun x hx => Algebra.subset_adjoin (isIntegral_algebraMap (R := R₀) (A := A.K) (x := ⟨x, hx⟩)))
    rw [hB2]
    exact hBo.self hloc
  have hRs := dominatingPointMemAdjoinedChart g A L 𝔰 h.ok h.mod R (h.op.1 hRY) A' r s m t e z hC hRA' hL.1.2.2 R₀ hR₀n
    (by rw [hdn]; exact ⟨le_rfl, subset_rfl⟩)
  obtain ⟨C, φ', -, -, hback, -⟩ := hCG A.K _ _ _ _ _ _ _ _ _ _ hL R₀ hRs
  obtain ⟨R₁, hR₁X, -, hPt₁, hdn₁⟩ := h.gok.good ξ h.memG h.str.1
  have hdnΞ : L.restrictSubalgebra (L.baseChangePoint ξ) = ξ := by
    have h2 := hPt₁
    rw [IsPointDefinedOverForm, hdn₁] at h2
    rw [← h2]
    exact hdn₁
  refine ⟨logCoordCastOfRadEq C (radical_boundaryIdeal_eq_radical_principalBoundary A hR₀X ⟨le_rfl, subset_rfl⟩), fun q hq hq0 hqn => ?_⟩
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint ξ)
  have hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R₀ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem_nonunitsIn_of_inv_not_mem_monoid C hq hq0 hqn
  obtain ⟨q₁, hq₁, f, hf, hq₁0, hf0, hfU, hU⟩ := hback q hq hq0
  have hAR₀ : adjoinTermsChart L A' t e ≤ R₀ := (hBo.spec_iff.1 hRs).2.1
  have hX1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) q₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R₀ :=
    ⟨hAR₀ (Algebra.subset_adjoin (Or.inr ⟨q₁, hq₁, rfl⟩)), fun hu => hT.2 (isUnitIn_left_of_isUnitIn_mul_div hfU hU hu)⟩
  have hXΞ := monomialTerm_mem_nonunitsIn_of_isCut hP hA'R hcutR hdn hle0 hdnΞ hq₁ hq₁0 hX1
  exact ⟨hle0 hT.1, fun hProdUnit =>
    hXΞ.2 (isUnitIn_den_of_isUnitIn_mul_div hProdUnit (isUnitIn_mono hle0 hfU) (isUnitIn_mono hle0 hU))⟩

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
