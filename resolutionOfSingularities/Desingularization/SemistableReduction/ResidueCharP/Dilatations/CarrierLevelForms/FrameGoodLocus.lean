import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableIdealLogCoordinates
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelIdeals
universe u
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def frameGoodLocus (A : LocalizedFrame g.vE) : ModelSpace g.vE A.K := {R ∈ A.variety | HasLogCoordinates A.F.π R}

theorem model_eq_formSpace {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldFormOver g B K} {X : ModelSpace g.vE K} (s : FormModel L X) :
    s.𝒳 = L.formSpace X := by
  ext S
  constructor
  · intro hS
    obtain ⟨R, hR, rfl⟩ := s.loc S hS
    exact ⟨R, hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact s.sub R hR

theorem le_of_restrictSubalgebra_le {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldFormOver g B K} {A₀ R : Subalgebra g.vE.integer K}
    (h : IsChartDefinedOverForm L A₀) (hle : L.restrictSubalgebra A₀ ≤ L.restrictSubalgebra R) : A₀ ≤ R := by
  rw [h]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hle hx

theorem isStrictlyStable_formSpace_of_isStrictlyStable (hB : SpecLocalizationProperties g.vE) (A : LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (hL : IsAdmissibleLevel A L) {φ : IdealSheaf g.vE A.K} (hSS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c φ)
    {φs : IdealSheaf L.valuation L.FormField} (hφs : ∀ R ∈ A.variety, φs (L.restrictSubalgebra R) = L.restrictSet (φ R)) : IsStrictlyStable A L (L.formSpace A.variety) φs := by
  rintro _ ⟨R, hR, rfl⟩ p hp f hf d
  rw [hφs R hR] at hf ⊢
  have hK : PresentationPreserves L p Set.univ := by
    rcases hp with rfl | ⟨m, hm, i, rfl, -⟩
    · exact hL.tor
    · exact (hL.pres m hm i).2.1
  have hat : p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt R := by
    rcases hp with rfl | ⟨m, hm, i, rfl, hle⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨m, hm, i, rfl, ?_⟩
      obtain ⟨A₀, S, -, -, hRA, -⟩ := exists_isAffineChart_finite_span_eq A.F.var A.F.idl hR
      obtain ⟨R₀, ⟨h1, h2⟩, -⟩ := hB.centre (hB.spec_iff.1 hRA).1 (le_of_restrictSubalgebra_le (hL.pres m hm i).1 hle)
      exact ⟨R₀, h1, h2⟩
  obtain ⟨c, -, hc⟩ := hK f trivial d
  refine ⟨c, ?_, hc⟩
  show L.incl c ∈ φ R
  rw [hc]
  exact hSS R hR p hat (L.incl f) hf d

theorem frame_boundaryConstant_ne_zero (A : LocalizedFrame g.vE) : A.F.ϖ ≠ 0 := by
  intro h1
  have := A.F.nrm
  rw [h1, map_zero] at this
  simp at this
  exact (Real.exp_pos _).ne this

theorem exists_pow_mul_mem_of_isStableIdeal (hI : IdealSheafProperties g.vE) (A : LocalizedFrame g.vE) {φ : IdealSheaf g.vE A.K} (hSt : A.IsStableIdeal φ) :
    ∃ M : ℕ, ∀ R ∈ A.variety, ∀ c : g.Eb, g.vE c ≤ g.vE A.F.ϖ ^ M → ∀ r ∈ R, r * algebraMap g.Eb A.K c ∈ φ R := by
  have hcos : IsCosupportedIn A.variety φ A.F.π := fun R hR f hf =>
    hSt.1.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩)
  obtain ⟨M, hM⟩ := hI.pow_le A.F.var hSt.1.1 A.F.idl hcos
  refine ⟨M, fun R hR c hc r hr => ?_⟩
  have h1 : algebraMap g.Eb A.K A.F.ϖ ^ M ∈ φ R := by
    refine hM M le_rfl R hR ?_
    show _ ∈ (Submodule.span R (A.F.π R)) ^ M
    refine Submodule.pow_mem_pow _ (Submodule.subset_span ?_) M
    rw [A.F.const R hR]
    exact Submodule.subset_span rfl
  obtain ⟨A₀, S, -, -, -, -, -, hS⟩ := exists_isAffineChart_finite_span_eq A.F.var hSt.1.1 hR
  have hne : A.F.ϖ ^ M ≠ 0 := pow_ne_zero _ (frame_boundaryConstant_ne_zero A)
  have hu : g.vE (c / A.F.ϖ ^ M) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hc zero_le
  have hmem : algebraMap g.Eb A.K (c / A.F.ϖ ^ M) ∈ R := R.algebraMap_mem (⟨c / A.F.ϖ ^ M, hu⟩ : g.vE.integer)
  rw [hS] at h1 ⊢
  have := Submodule.smul_mem (Submodule.span R S) (⟨r * algebraMap g.Eb A.K (c / A.F.ϖ ^ M), R.mul_mem hr hmem⟩ : R) h1
  rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, ← map_pow, ← map_mul, div_mul_cancel₀ _ hne] at this
  exact this

theorem containsUniformizerPow_formSpace_of_isStableIdeal (hI : IdealSheafProperties g.vE) (A : LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) {φ : IdealSheaf g.vE A.K} (hSt : A.IsStableIdeal φ)
    {φs : IdealSheaf L.valuation L.FormField} (hφs : ∀ R ∈ A.variety, φs (L.restrictSubalgebra R) = L.restrictSet (φ R)) : ContainsUniformizerPow L (L.formSpace A.variety) φs := by
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_of_isStableIdeal hI A hSt
  have h0 : 0 < g.vE A.F.ϖ ^ M := pow_pos (zero_lt_iff.2 ((g.vE.ne_zero_iff).2 (frame_boundaryConstant_ne_zero A))) M
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h0 L.lt
  refine ⟨N, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  rw [hφs R hR]
  show L.incl (L.uniformizerForm ^ N) ∈ φ R
  have := hM R hR (L.ϖ ^ N) (by rw [map_pow]; exact hN.le) 1 R.one_mem
  rw [one_mul, map_pow] at this
  rw [map_pow, L.inclusion_uniformizerForm]
  exact this

theorem isCosupportedIn_groundConstantIdealOnBase (hI : IdealSheafProperties g.vE) (A : LocalizedFrame g.vE) {φ : IdealSheaf g.vE A.K} (hSt : A.IsStableIdeal φ) : IsCosupportedIn A.variety φ (groundConstantIdealOnBase g A.K) := by
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_of_isStableIdeal hI A hSt
  intro R hR x hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hπ : algebraMap g.Eb A.K g.π ∈ R := R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)
  have hv : g.vE g.π = g.vE A.F.ϖ := NNReal.coe_injective (g.nrm.trans A.F.nrm.symm)
  refine ⟨R.mul_mem r.2 hπ, M, Submodule.subset_span ?_⟩
  have := hM R hR (g.π ^ M) (by rw [map_pow, hv]) ((r : A.K) ^ M) (R.pow_mem r.2 M)
  rw [Subalgebra.smul_def, smul_eq_mul, mul_pow, ← map_pow]
  exact this

end Desingularization.SemistableReduction.LevelIdeals
