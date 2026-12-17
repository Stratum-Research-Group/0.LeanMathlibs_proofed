import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GivenByHenselianFunction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}
variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem mem_of_mem_firstChart_ring (X : ChartTower p K a FF ℓA) : ∀ x ∈ X.C₁.R, x ∈ K := by
  intro x hx
  obtain ⟨B, hB', hR⟩ := X.C₁.aff
  have hxc : x ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hx
  obtain ⟨g, hg, h', hh, -, rfl⟩ := hxc
  have hgK : g ∈ K := (hB'.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  have hhK : h' ∈ K := (hB'.2.2 h').2 ⟨h', hh, 1, one_mem _, (div_one h').symm⟩
  exact div_mem hgK hhK

theorem exists_eq_div_isGivenByHenselianFunction (hB : HenselianFunctionsForCompleteAlgClosed.{u}) (Z : LaterGaussExtension Y) (h : gaussExtensionField Z) :
    ∃ y z : gaussExtensionField Z, IsGivenByHenselianFunction Z y ∧ IsGivenByHenselianFunction Z z ∧ h = y / z := by
  classical
  set T : Set Ω := (X.C₁.R : Set Ω) ∪ Set.range (BallDynamics.allVars Z) with hT
  have hTL : T ⊆ gaussExtensionField Z := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact le_gaussExtensionField Z (mem_of_mem_firstChart_ring X x hx)
    · exact variables_mem_gaussExtensionField Z i
  let E : IntermediateField k Ω := Subfield.toIntermediateField (Subfield.closure T)
    fun c => by
      by_cases h : normValuation Ω (algebraMap k Ω c) ≤ 1
      · exact Subfield.subset_closure (Or.inl (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one X.C₁.R h))
      · have hi : normValuation Ω (algebraMap k Ω c⁻¹) ≤ 1 := by
          rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
        have h2 := inv_mem (Subfield.subset_closure (s := T)
          (Or.inl (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one X.C₁.R hi)))
        rwa [map_inv₀, inv_inv] at h2
  have hcen : ∀ {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω},
      (X.C₁.R : Set Ω) = localizationAtCenter (normValuation Ω) B → ∀ g ∈ B, g ∈ X.C₁.R :=
    fun {B} hR g hg => by
      rw [← SetLike.mem_coe, hR]; exact ⟨g, hg, 1, one_mem _, by simp, (div_one g).symm⟩
  have hLE : gaussExtensionField Z ≤ E := by
    have hK : K ≤ E := by
      intro x hx
      obtain ⟨B, hB', hR⟩ := X.C₁.aff
      obtain ⟨g, hg, h', hh, rfl⟩ := (hB'.2.2 x).1 hx
      show g / h' ∈ Subfield.closure T
      exact div_mem (Subfield.subset_closure (Or.inl (hcen hR g hg)))
        (Subfield.subset_closure (Or.inl (hcen hR h' hh)))
    refine sup_le (sup_le hK ?_) ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show _ ∈ Subfield.closure T
      refine Subfield.subset_closure (Or.inr ⟨0, ?_⟩)
      fin_cases i; simp [BallDynamics.allVars]
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show _ ∈ Subfield.closure T
      exact Subfield.subset_closure (Or.inr ⟨i.succ, by simp [BallDynamics.allVars]⟩)
  have hh : (h : Ω) ∈ Subfield.closure T := hLE h.2
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hh
  have key : ∀ x ∈ Subring.closure T, ∃ hx : x ∈ gaussExtensionField Z, IsGivenByHenselianFunction Z ⟨x, hx⟩ := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i, rfl⟩
      · exact ⟨hTL (Or.inl hx), isGivenByHenselianFunction_of_mem_firstChart hB Z ⟨⟨x, mem_of_mem_firstChart_ring X x hx⟩, hx⟩ _ rfl⟩
      · exact ⟨variables_mem_gaussExtensionField Z i, isGivenByHenselianFunction_variables hB Z i⟩
    | zero => exact ⟨zero_mem _, isGivenByHenselianFunction_zero hB Z⟩
    | one => exact ⟨one_mem _, isGivenByHenselianFunction_one hB Z⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, g1⟩ := hx
      obtain ⟨h2, g2⟩ := hy
      exact ⟨add_mem h1 h2, isGivenByHenselianFunction_add hB Z g1 g2⟩
    | neg x _ hx =>
      obtain ⟨h1, g1⟩ := hx
      exact ⟨neg_mem h1, isGivenByHenselianFunction_neg hB Z g1⟩
    | mul x y _ _ hx hy =>
      obtain ⟨h1, g1⟩ := hx
      obtain ⟨h2, g2⟩ := hy
      exact ⟨mul_mem h1 h2, isGivenByHenselianFunction_mul hB Z g1 g2⟩
  obtain ⟨hyL, gy⟩ := key y hy
  obtain ⟨hzL, gz⟩ := key z hz
  refine ⟨⟨y, hyL⟩, ⟨z, hzL⟩, gy, gz, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div]
  exact hyz.symm

theorem exists_common_specialization_norm_eq (hB : HenselianFunctionsForCompleteAlgClosed.{u}) (Z : LaterGaussExtension Y) (j₀ : Fin Z.m) (hj₀ : Z.r j₀ = Y.ru)
    {ι : Type*} (S : Finset ι) (g : ι → gaussExtensionField Z) (hg : ∀ j ∈ S, IsGivenByHenselianFunction Z (g j)) :
    ∃ c : Fin X.e → Polynomial k, (∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) ∧
      (∀ i, c i ≠ 0 → ∃ n, ‖algebraMap k Ω ((c i).coeff n)‖ = 1) ∧
      ∀ j ∈ S, ∀ ϑ, IsSpecialization Z j₀ c ϑ → ‖ϑ (g j)‖ = ‖Z.Qb (g j)‖ := by
  classical
  choose! f hf1 hf2 hf3 using hg
  obtain ⟨c, hc1, hc2, hc⟩ := exists_common_point_norm_isHenselianFunction_eq (extensionValuation Z) hB (norm_aeval_gaussVar_div_var_eq_one Z hj₀ (isGaussTuple_variables Z)) (inclusionPoint Z)
    (nnnorm_inclusionPoint Z) Y.s' (isGaussPoint_inclusionPoint Z) (exists_extensionValuation_lt Z)
    (S.filter fun j => Z.Qb (g j) ≠ 0) f (fun j hj => hf1 j (Finset.mem_filter.1 hj).1)
    (fun j hj => by rw [← hf3 j (Finset.mem_filter.1 hj).1]; exact (Finset.mem_filter.1 hj).2)
  refine ⟨c, hc1, hc2, fun j hj ϑ hϑ => ?_⟩
  by_cases h0 : Z.Qb (g j) = 0
  · have hz : g j = 0 := Z.Qb.toRingHom.injective (h0.trans (map_zero _).symm)
    rw [hz, map_zero, map_zero]
  · rw [hf2 j hj j₀ c ϑ hϑ, hf3 j hj]
    exact hc j (Finset.mem_filter.2 ⟨hj, h0⟩)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
