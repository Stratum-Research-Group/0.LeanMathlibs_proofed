import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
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
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra vk.integer K) {c : k} (hc : vk c ≤ 1) : algebraMap k K c ∈ R :=
  R.algebraMap_mem (⟨c, hc⟩ : vk.integer)

theorem ringKrullDim_quotient_nonpos_of_mem (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} (h1 : IsRankOneValuation ξ) (I : Ideal ξ) {f : ξ} (hf : f ∈ I) (hf0 : (f : K) ≠ 0) :
    ringKrullDim (ξ ⧸ I) ≤ 0 := by
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff, Ring.krullDimLE_zero_iff]
  intro P hP
  have key : ∀ x : ξ, Ideal.Quotient.mk I x ∉ P → IsUnit x := by
    intro x hx
    by_contra hu
    have hxN : (x : K) ∈ nonunitsIn ξ := ⟨x.2, fun h => hu ((hB.isU_iff x).1 h)⟩
    obtain ⟨n, a, ha, e⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent.exists_pow_eq_mul_of_isRankOneValuation h1 hf0 hxN
    have e' : x ^ n = (⟨a, ha⟩ : ξ) * f := Subtype.ext e
    have h2 : Ideal.Quotient.mk I (x ^ n) = 0 := by
      rw [e']; exact Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_left _ hf)
    rw [map_pow] at h2
    exact hx (hP.mem_of_pow_mem n (h2 ▸ P.zero_mem))
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), ?_⟩
  intro J x _ hxP hxJ
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
  have hu := (key x' hxP).map (Ideal.Quotient.mk I)
  exact (Ideal.eq_top_iff_one J).1 (Ideal.eq_top_of_isUnit_mem J hxJ hu)

theorem isUnitIn_or_dvd_nonunitsIn_of_logCoordinates (hB : SpecLocalizationProperties vk) (hD : DimensionFormulaPoint vk) {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1) (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1)
    {ξ : Subalgebra vk.integer K} (hξ : IsPoint ξ) (h1 : IsRankOneValuation ξ) {πR : Set K} (C' : LogCoordinates ξ πR) :
    IsUnitIn ξ (algebraMap k K ϖ) ∨ (algebraMap k K ϖ ∈ nonunitsIn ξ ∧ ∀ x ∈ nonunitsIn ξ, x * (algebraMap k K ϖ)⁻¹ ∈ ξ) := by
  classical
  have hϖK : algebraMap k K ϖ ≠ 0 := (map_ne_zero _).2 h0
  by_cases hm : C'.m = 0
  · left
    exact ⟨(C'.hor hm).2 ϖ, hϖK, by rw [← map_inv₀]; exact (C'.hor hm).2 ϖ⁻¹⟩
  right
  have : IsLocalRing ξ := hB.loc_iff.1 (hB.pt hξ).1
  have hv0 : vk ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  let s₀ : Fin C'.m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hϖN : algebraMap k K ϖ ∈ nonunitsIn ξ := by
    rw [C'.maxl]
    refine Submodule.subset_span (Or.inl ⟨(ϖ, 0), ?_, h0, ?_, ?_⟩)
    · intro s; simpa using hlt.le
    · intro h
      have h2 := h s₀
      simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at h2
      have h3 : (1 : ℝ≥0) ≤ vk ϖ := (inv_le_one₀ (zero_lt_iff.2 hv0)).1 h2
      exact absurd hlt (not_lt.2 h3)
    · simp [monomialTerm]
  obtain ⟨h, d, W, hW, hsum, -, hv⟩ := hD K ξ (C'.r + C'.c + C'.d) hξ C'.dim
  have hd : d = C'.d := RegularityOfSemistableCharts.card_eq_of_isResidueTranscendenceBasis ξ W C'.W hW C'.res
  have hdim := hv ⟨ϖ, h0, hϖN⟩
  have hle := ringKrullDim_quotient_nonpos_of_mem hB h1 (Ideal.span {x : ξ | ∃ c : k, vk c < 1 ∧ (x : K) = algebraMap k K c})
    (f := ⟨algebraMap k K ϖ, hϖN.1⟩) (Ideal.subset_span ⟨ϖ, hlt, rfl⟩) hϖK
  rw [hdim] at hle
  have hh : h = 0 := by
    have : h ≤ 0 := by exact_mod_cast hle
    omega
  have hr : C'.r = 0 := by omega
  have hc : C'.c = 0 := by omega
  have : IsEmpty (Fin C'.r) := by rw [hr]; infer_instance
  refine ⟨hϖN, ?_⟩
  intro x hx
  rw [C'.maxl] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨q, hq, hq0, hqn, rfl⟩ | ⟨i, rfl⟩
    · have hq1 : vk q.1 < 1 := by
        by_contra hge
        apply hqn
        intro s
        have h3 : (1 : ℝ≥0) ≤ vk q.1 := not_lt.1 hge
        simp only [Finset.univ_eq_empty, Finset.prod_empty, Units.val_one, mul_one, map_inv₀]
        exact inv_le_one_of_one_le₀ h3
      have e : monomialTerm C'.e q * (algebraMap k K ϖ)⁻¹ = algebraMap k K (q.1 / ϖ) := by
        simp [monomialTerm, div_eq_mul_inv]
      rw [e]
      exact algebraMap_mem_of_valuation_le_one ξ (hun _ hq1)
    · exact absurd i.2 (by omega)
  | zero => rw [zero_mul]; exact ξ.zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact ξ.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact ξ.mul_mem a.2 hx

theorem mem_span_of_pow_mem_of_logCoordinates (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk) (hGC : LogChartNearGoodPoint vk) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk) (hD : DimensionFormulaPoint vk)
    {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1) (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1)
    {S : Subalgebra vk.integer K} (hS : IsPoint S) (C : LogCoordinates S (span S {algebraMap k K ϖ}))
    {y : K} {m : ℕ} (hy : y ∈ S) (hym : y ^ m ∈ span S {algebraMap k K ϖ}) :
    y ∈ span S {algebraMap k K ϖ} := by
  have hϖK : algebraMap k K ϖ ≠ 0 := (map_ne_zero _).2 h0
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hym
  have ha' : (a : K) * algebraMap k K ϖ = y ^ m := ha
  obtain ⟨A, hA, hSA⟩ := id hS
  let π : IdealSheaf vk K := fun R => span R {algebraMap k K ϖ}
  have hgen : IsGeneratedOn A π {algebraMap k K ϖ} := ⟨Set.singleton_subset_iff.2 (algebraMap_mem_of_valuation_le_one A hlt.le), fun R _ => rfl⟩
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π A S hA hSA ⟨_, Set.finite_singleton _, hgen⟩ C
  obtain ⟨hA', hspA'⟩ := hB.away_chart hA hsA hsU.2.1
  have hSA' : S ∈ spec (away A s) := by rw [hspA']; exact ⟨hSA, hsU⟩
  have hq : y * (algebraMap k K ϖ)⁻¹ ∈ S := by
    refine (hK.mem hS).2 ?_
    intro ξ hξ h1
    have hyξ : y ∈ ξ := (hK.mem hS).1 hy ξ hξ h1
    have haξ : (a : K) ∈ ξ := (hK.mem hS).1 a.2 ξ hξ h1
    have hξA : ξ ∈ spec (away A s) := hB.trans hSA' hξ
    by_cases hv : algebraMap k K ϖ ∈ nonunitsIn ξ
    swap
    · have hu : IsUnitIn ξ (algebraMap k K ϖ) := by
        by_contra hn; exact hv ⟨algebraMap_mem_of_valuation_le_one ξ hlt.le, hn⟩
      exact ξ.mul_mem hyξ hu.2.2
    obtain ⟨C', -⟩ := hCG K π _ _ _ _ _ _ _ _ a₀ hLC ξ hξA ⟨ϖ, h0, hlt, hv⟩
    rcases isUnitIn_or_dvd_nonunitsIn_of_logCoordinates hB hD h0 hlt hun ⟨_, hA', hξA⟩ h1 C' with hu | ⟨hN, hall⟩
    · exact ξ.mul_mem hyξ hu.2.2
    · refine hall y ⟨hyξ, fun hU => hN.2 ⟨hN.1, hϖK, ?_⟩⟩
      have e : (algebraMap k K ϖ)⁻¹ = a * y⁻¹ ^ m := by
        have ha0 : (a : K) ≠ 0 := fun h => pow_ne_zero m hU.2.1 (by rw [← ha', h, zero_mul])
        rw [inv_pow, ← ha', mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
      rw [e]; exact ξ.mul_mem haξ (ξ.pow_mem hU.2.2 m)
  have : y = (⟨y * (algebraMap k K ϖ)⁻¹, hq⟩ : S) • algebraMap k K ϖ := by
    show y = y * (algebraMap k K ϖ)⁻¹ * algebraMap k K ϖ
    rw [mul_assoc, inv_mul_cancel₀ hϖK, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end

theorem uniformizerSpanRadical_of_levelPropertiesOfDiscrete (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g) : UniformizerSpanRadicalOfSemistable.{u} := by
  intro p _ kk _ _ _ g K _ _ L S hS hSS y m hy hym _
  obtain ⟨C, -⟩ := hSS
  have h := hL p kk g
  have hO := h.valuedFieldFoundations L.toDiscreteSubfieldOver
  have hΛ := h.inf L.toDiscreteSubfieldOver
  have hun : ∀ c : L.E, L.valuation c < 1 → L.valuation (c / L.subfieldUniformizer) ≤ 1 := by
    intro c hc
    obtain ⟨z, hz, hz1, e⟩ := L.unif c.1 c.2 hc
    have hp0 : L.subfieldUniformizer ≠ 0 := fun h0 => L.ne (congrArg Subtype.val h0)
    have e' : c / L.subfieldUniformizer = ⟨z, hz⟩ := by
      rw [div_eq_iff hp0]; exact Subtype.ext (by rw [e, mul_comm]; rfl)
    rw [e']; exact hz1
  exact mem_span_of_pow_mem_of_logCoordinates (ValuedFieldAxioms.specLocalization_properties L.valuation hO hΛ) (ValuedFieldAxioms.krullDomainProperty L.valuation hO hΛ) (ValuedFieldAxioms.logChartNearGoodPoint L.valuation hO hΛ) (ValuedFieldAxioms.logChartGoodAtVerticalPoints L.valuation hO hΛ)
    (ValuedFieldAxioms.dimensionFormulaPoint L.valuation hO hΛ) (ϖ := L.subfieldUniformizer) (fun h0 => L.ne (congrArg Subtype.val h0)) L.lt hun hS C hy hym

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
