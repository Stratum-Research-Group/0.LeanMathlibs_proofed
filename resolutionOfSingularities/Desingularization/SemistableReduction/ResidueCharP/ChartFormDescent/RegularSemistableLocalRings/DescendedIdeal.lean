import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BaseChangeSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.GradedCharts
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def descendedIdeal (M : FunctionFieldFormOver g B K) (X : ModelSpace g.vE K) (𝔱 : IdealSheaf g.vE K) : IdealSheaf M.valuation M.FormField :=
  fun S => {x | ∃ R ∈ X, M.restrictSubalgebra R = S ∧ M.incl x ∈ 𝔱 R}

theorem descendedIdeal_eq_span_of_isLevelChartGeneratingIdeal (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) (M : FunctionFieldFormOver g B K)
    (hvO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) {X : ModelSpace g.vE K} {𝔱 : IdealSheaf g.vE K} (hX : IsSeparatedVariety X) {A : Subalgebra g.vE.integer K}
    {T : Set M.FormField} (hG : IsLevelChartGeneratingIdeal M X 𝔱 A T) : ∀ S ∈ spec (M.restrictSubalgebra A), descendedIdeal M X 𝔱 S = span S T := by
  obtain ⟨-, hl, hsub, -, hT, hgen⟩ := hG
  intro S hS'
  rw [spec_restrictSubalgebra_eq_image h4 h5 M hl] at hS'
  obtain ⟨R₀, hR₀, rfl⟩ := hS'
  ext x
  constructor
  · rintro ⟨R, hRX, hRS, hx⟩
    have hAR : A ≤ R := hl.le.trans (baseChangeSubalgebra_le_of_le_restrictSubalgebra M (hRS ▸ fun y hy => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR₀ hy))
    have hR : R ∈ spec A := hvO.chart_mem hX hsub hRX hAR
    rw [hgen R hR] at hx
    rw [← hRS, ← restrictSet_span_eq_span_restrictSubalgebra hS hD h4 M hl hR hT]
    exact hx
  · intro hx
    rw [← restrictSet_span_eq_span_restrictSubalgebra hS hD h4 M hl hR₀ hT] at hx
    exact ⟨R₀, hsub hR₀, rfl, by rw [hgen R₀ hR₀]; exact hx⟩

theorem exists_uniformizer_pow_mem_span (M : FunctionFieldFormOver g B K) {X : ModelSpace g.vE K} {𝔱 : IdealSheaf g.vE K} (hC : IsCosupportedIn X 𝔱 (groundConstantIdealOnBase g K))
    {A : Subalgebra g.vE.integer K} {T : Set M.FormField} (hG : IsLevelChartGeneratingIdeal M X 𝔱 A T) :
    ∃ n : ℕ, algebraMap g.Eb K g.π ^ n ∈ Submodule.span A (M.incl '' T) := by
  obtain ⟨-, -, hsub, -, -, hgen⟩ := hG
  have hπ : algebraMap g.Eb K g.π ∈ A := A.algebraMap_mem (⟨g.π, le_of_lt g.π_lt⟩ : g.vE.integer)
  let I : Ideal A := (Submodule.span A (M.incl '' T)).comap (Algebra.linearMap A K)
  have hrad : (⟨_, hπ⟩ : A) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hIp, hp⟩
    by_contra hnp
    have hR : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
    have hU : IsUnitIn (localizationAt A p) (algebraMap g.Eb K g.π) := by
      by_contra h; exact hnp ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hp ⟨_, hπ⟩).2 h)
    obtain ⟨-, n, hn⟩ := hC _ (hsub hR) (Submodule.subset_span (Set.mem_singleton _))
    rw [hgen _ hR, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.span_span_of_le le_rfl] at hn
    obtain ⟨b, hb, hbU, hbn⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_of_isLocalizationOf (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationOf_localizationAt hp)).1 hn
    have hmem : (⟨b, hb⟩ * ⟨_, hπ⟩ ^ n : A) ∈ p := hIp hbn
    rcases hp.mem_or_mem hmem with h | h
    · exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hp ⟨b, hb⟩).1 h hbU
    · exact hnp (hp.mem_of_pow_mem n h)
  obtain ⟨n, hn⟩ := hrad
  exact ⟨n, hn⟩

theorem exists_uniformizer_pow_eq_mul (L : DiscreteSubfieldOver g B) : ∃ (e : ℕ) (y : g.Eb), g.vE y ≤ 1 ∧ L.ϖ ^ e = g.π * y := by
  have h0 : 0 < g.vE g.π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 g.π_ne)
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one h0 L.lt
  refine ⟨e, g.π⁻¹ * L.ϖ ^ e, ?_, by rw [← mul_assoc, mul_inv_cancel₀ g.π_ne, one_mul]⟩
  rw [map_mul, map_inv₀, map_pow]
  calc (g.vE g.π)⁻¹ * g.vE L.ϖ ^ e ≤ (g.vE g.π)⁻¹ * g.vE g.π := by gcongr
    _ = 1 := inv_mul_cancel₀ h0.ne'

end

theorem idealDescends (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u}) (h1 : AdjoinHasFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) :
    IdealDescends.{u} := by
  intro kk _ g B K _ _ M X 𝔱 hbO hbL hX hI hC hXl hIl
  have hvO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties g.vE hbO (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties g.vE hbO)
  have hgen := fun A T (hG : IsLevelChartGeneratingIdeal M X 𝔱 A T) => descendedIdeal_eq_span_of_isLevelChartGeneratingIdeal hS hD h4 h5 M hvO hX hG
  obtain ⟨s, hsf, hs, hXs⟩ := id hXl
  have hsub : ∀ A ∈ s, spec A ⊆ X := fun A hA => hXs ▸ Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  have hpw : ∀ A ∈ s, ∃ n : ℕ, ∀ R ∈ spec A, ∀ c : g.Eb, g.vE c ≤ 1 →
      algebraMap g.Eb K (g.π ^ n * c) ∈ 𝔱 R := by
    intro A hA
    obtain ⟨T, hTf, hT, hTg⟩ := hIl A (hs A hA).1 (hs A hA).2 (hsub A hA)
    obtain ⟨n, hn⟩ := exists_uniformizer_pow_mem_span M hC (⟨(hs A hA).1, (hs A hA).2, hsub A hA, hTf, hT, hTg⟩ : IsLevelChartGeneratingIdeal M X 𝔱 A T)
    refine ⟨n, fun R hR c hc => ?_⟩
    rw [hTg R hR, map_mul, map_pow, mul_comm]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span (R.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_of_le (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR) hn)
  choose! f hf using hpw
  obtain ⟨N, hN⟩ := (hsf.image f).bddAbove
  obtain ⟨e, y, hy, hey⟩ := exists_uniformizer_pow_eq_mul M.toDiscreteSubfieldOver
  refine ⟨descendedIdeal M X 𝔱, e * N, ?_, ?_, hgen⟩
  · intro A' hA' hsp
    obtain ⟨hc, hl, hdn, hsX⟩ := isAffineChart_baseChangeSubalgebra_of_spec_subset h1 h4 M hbO hbL hXl hA' hsp
    obtain ⟨T, hTf, hT, hTg⟩ := hIl _ hc hl hsX
    have hG : IsLevelChartGeneratingIdeal M X 𝔱 (M.baseChangeSubalgebra A') T := ⟨hc, hl, hsX, hTf, hT, hTg⟩
    refine ⟨T, hTf, hdn ▸ hT, ?_, hdn ▸ hgen _ T hG⟩
    by_contra hno
    push Not at hno
    obtain ⟨S', -, -, ⟨f', hf', hf0⟩, hS'⟩ := hI _ hc hsX
    have htop := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.top_mem_spec hc.2.1
    have h2 : f' ∈ 𝔱 ⊤ := by rw [hS' _ htop]; exact Submodule.subset_span hf'
    rw [hTg _ htop] at h2
    have h3 : Submodule.span (⊤ : Subalgebra g.vE.integer K) (M.incl '' T) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨t, ht, rfl⟩
      rw [hno t ht, map_zero]
    have h4' : f' ∈ Submodule.span (⊤ : Subalgebra g.vE.integer K) (M.incl '' T) := h2
    rw [h3] at h4'
    exact hf0 ((Submodule.mem_bot _).1 h4')
  · rintro n hn _ ⟨R, hR, rfl⟩
    refine ⟨R, hR, rfl, ?_⟩
    rw [hXs] at hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    have hfA : f A ≤ N := hN ⟨A, hA, rfl⟩
    have h6 : M.incl (M.uniformizerForm ^ n) = algebraMap g.Eb K (g.π ^ f A * (g.π ^ (N - f A) * y ^ N * M.ϖ ^ (n - e * N))) := by
      have h7 : M.incl M.uniformizerForm = algebraMap g.Eb K M.ϖ := M.compat M.subfieldUniformizer
      rw [map_pow, h7, ← map_pow]
      congr 1
      calc M.ϖ ^ n = (M.ϖ ^ e) ^ N * M.ϖ ^ (n - e * N) := by rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hn]
        _ = g.π ^ (f A + (N - f A)) * y ^ N * M.ϖ ^ (n - e * N) := by rw [hey, mul_pow, Nat.add_sub_cancel' hfA]
        _ = _ := by rw [pow_add]; ring
    rw [h6]
    refine hf A hA R hRA _ ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (pow_le_one' (le_of_lt g.π_lt) _) (pow_le_one' hy _)) (pow_le_one' (le_of_lt M.lt) _)

end Desingularization.SemistableReduction.LevelIdeals
