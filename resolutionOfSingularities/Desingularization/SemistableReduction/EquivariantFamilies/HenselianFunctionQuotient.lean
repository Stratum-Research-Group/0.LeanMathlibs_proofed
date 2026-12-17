import Desingularization.SemistableReduction.EquivariantFamilies.GivenByHenselianFunction
import Desingularization.SemistableReduction.GoodOpenLoci.SpecializedParameter
import Desingularization.SemistableReduction.GoodOpenLoci.GaussVariables
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}
variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem mem_of_mem_firstChart_localRing (X : ChartTowerData p K a FF ℓA) : ∀ x ∈ X.C₁.R, x ∈ K := by
  intro x hx
  obtain ⟨B, hB', hR⟩ := X.C₁.aff
  have : x ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hx
  obtain ⟨g, hg, h', hh, -, rfl⟩ := this
  have hgK : g ∈ K := (hB'.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  have hhK : h' ∈ K := (hB'.2.2 h').2 ⟨h', hh, 1, one_mem _, (div_one h').symm⟩
  exact div_mem hgK hhK

theorem exists_eq_div_isGivenByHenselianFunction (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) (Z : LaterGaussExtension Y) (h : parameterGaussField Z) :
    ∃ y z : parameterGaussField Z, IsGivenByHenselianFunction Z y ∧ IsGivenByHenselianFunction Z z ∧ h = y / z := by
  classical
  set T : Set Ω := (X.C₁.R : Set Ω) ∪ Set.range (TowerExtensions.parameterAndGaussVariables Z) with hT
  have hTL : T ⊆ parameterGaussField Z := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact le_parameterGaussField Z (mem_of_mem_firstChart_localRing X x hx)
    · exact variables_mem_parameterGaussField Z i
  let E : IntermediateField k Ω := Subfield.toIntermediateField (Subfield.closure T)
    fun c => Subfield.subset_closure (Or.inl (X.C₁.R.algebraMap_mem c))
  have hcen : ∀ {B : Subalgebra k Ω}, (X.C₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) B → ∀ g ∈ B, g ∈ X.C₁.R :=
    fun {B} hR g hg => by
      rw [← SetLike.mem_coe, hR]; exact ⟨g, hg, 1, one_mem _, by simp, (div_one g).symm⟩
  have hLE : parameterGaussField Z ≤ E := by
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
      fin_cases i; simp [TowerExtensions.parameterAndGaussVariables]
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show _ ∈ Subfield.closure T
      exact Subfield.subset_closure (Or.inr ⟨i.succ, by simp [TowerExtensions.parameterAndGaussVariables]⟩)
  have hh : (h : Ω) ∈ Subfield.closure T := hLE h.2
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hh
  have key : ∀ x ∈ Subring.closure T, ∃ hx : x ∈ parameterGaussField Z, IsGivenByHenselianFunction Z ⟨x, hx⟩ := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i, rfl⟩
      · exact ⟨hTL (Or.inl hx), isGivenByHenselianFunction_of_firstChart hB Z ⟨⟨x, mem_of_mem_firstChart_localRing X x hx⟩, hx⟩ _ rfl⟩
      · exact ⟨variables_mem_parameterGaussField Z i, isGivenByHenselianFunction_variables hB Z i⟩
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

theorem exists_polynomial_norm_specializationMap_eq (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) (hBig : LargeField k Ω) (Z : LaterGaussExtension Y) (j₀ : Fin Z.m) (hj₀ : Z.r j₀ = Y.ru)
    {ι : Type*} (S : Finset ι) (g : ι → parameterGaussField Z) (hg : ∀ j ∈ S, IsGivenByHenselianFunction Z (g j)) :
    ∃ c : Fin X.e → Polynomial k, ∀ j ∈ S, ∀ ϑ, IsSpecializationMap Z j₀ c ϑ → ‖ϑ (g j)‖ = ‖Z.Qb (g j)‖ := by
  classical
  choose! f hf1 hf2 hf3 using hg
  obtain ⟨c, hc⟩ := exists_polynomial_point_norm_eq_of_isHenselianFunction (restrictedValuation Z) hB (norm_aeval_div_parameter_eq_one hBig.triv Z hj₀ (isGaussTuple_variables Z)) (identityPoint Z) (nnnorm_identityPoint Z) Y.s' (isGaussPoint_identityPoint Z) (exists_integer_ne_zero_restrictedValuation_lt Z)
    (S.filter fun j => Z.Qb (g j) ≠ 0) f (fun j hj => hf1 j (Finset.mem_filter.1 hj).1)
    (fun j hj => by rw [← hf3 j (Finset.mem_filter.1 hj).1]; exact (Finset.mem_filter.1 hj).2)
  refine ⟨c, fun j hj ϑ hϑ => ?_⟩
  by_cases h0 : Z.Qb (g j) = 0
  · have : g j = 0 := Z.Qb.toRingHom.injective (h0.trans (map_zero _).symm)
    rw [this, map_zero, map_zero]
  · rw [hf2 j hj j₀ c ϑ hϑ, hf3 j hj]
    exact hc j (Finset.mem_filter.2 ⟨hj, h0⟩)

end Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
