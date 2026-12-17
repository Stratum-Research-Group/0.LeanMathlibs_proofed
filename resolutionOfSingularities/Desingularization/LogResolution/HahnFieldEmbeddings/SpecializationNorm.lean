import Desingularization.LogResolution.HahnFieldEmbeddings.GivenByPresentedFunction
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
import Desingularization.LogResolution.AdjoinedVariables.GaussTupleVariables
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem mem_of_mem_firstChart_centerRing (X : ChartTower p K a FF ℓA) : ∀ x ∈ X.C₁.R, x ∈ K := by
  intro x hx
  obtain ⟨κ, B, hB', hR⟩ := X.C₁.aff
  have hxc : x ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hx
  obtain ⟨g, hg, h', hh, -, rfl⟩ := hxc
  have hgK : g ∈ K := (hB'.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  have hhK : h' ∈ K := (hB'.2.2 h').2 ⟨h', hh, 1, one_mem _, (div_one h').symm⟩
  exact div_mem hgK hhK

theorem exists_eq_div_isGivenByPresentedFunction (Z : GaussExtension Y) (h : extensionField Z) :
    ∃ y z : extensionField Z, IsGivenByPresentedFunction Z y ∧ IsGivenByPresentedFunction Z z ∧ h = y / z := by
  classical
  set T : Set Ω := (X.C₁.R : Set Ω) ∪ Set.range (ChartDynamics.allGaussVars Z) with hT
  have hTL : T ⊆ extensionField Z := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact le_extensionField Z (mem_of_mem_firstChart_centerRing X x hx)
    · exact variables_mem_extensionField Z i
  let E : IntermediateField k Ω := Subfield.toIntermediateField (Subfield.closure T)
    fun c => Subfield.subset_closure (Or.inl (X.C₁.R.algebraMap_mem c))
  have hcen : ∀ {B : Subalgebra k Ω}, (X.C₁.R : Set Ω) = centerLocalization (normValuation Ω) B → ∀ g ∈ B, g ∈ X.C₁.R :=
    fun {B} hR g hg => by
      rw [← SetLike.mem_coe, hR]; exact ⟨g, hg, 1, one_mem _, by simp, (div_one g).symm⟩
  have hLE : extensionField Z ≤ E := by
    have hK : K ≤ E := by
      intro x hx
      obtain ⟨κ, B, hB', hR⟩ := X.C₁.aff
      obtain ⟨g, hg, h', hh, rfl⟩ := (hB'.2.2 x).1 hx
      show g / h' ∈ Subfield.closure T
      exact div_mem (Subfield.subset_closure (Or.inl (hcen hR g hg)))
        (Subfield.subset_closure (Or.inl (hcen hR h' hh)))
    refine sup_le (sup_le hK ?_) ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show _ ∈ Subfield.closure T
      refine Subfield.subset_closure (Or.inr ⟨0, ?_⟩)
      fin_cases i; simp [ChartDynamics.allGaussVars]
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show _ ∈ Subfield.closure T
      exact Subfield.subset_closure (Or.inr ⟨i.succ, by simp [ChartDynamics.allGaussVars]⟩)
  have hh : (h : Ω) ∈ Subfield.closure T := hLE h.2
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hh
  have key : ∀ x ∈ Subring.closure T, ∃ hx : x ∈ extensionField Z, IsGivenByPresentedFunction Z ⟨x, hx⟩ := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i, rfl⟩
      · exact ⟨hTL (Or.inl hx), isGivenByPresentedFunction_of_eq_firstChart Z ⟨⟨x, mem_of_mem_firstChart_centerRing X x hx⟩, hx⟩ _ rfl⟩
      · exact ⟨variables_mem_extensionField Z i, isGivenByPresentedFunction_variables Z i⟩
    | zero => exact ⟨zero_mem _, isGivenByPresentedFunction_zero Z⟩
    | one => exact ⟨one_mem _, isGivenByPresentedFunction_one Z⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, g1⟩ := hx
      obtain ⟨h2, g2⟩ := hy
      exact ⟨add_mem h1 h2, isGivenByPresentedFunction_add Z g1 g2⟩
    | neg x _ hx =>
      obtain ⟨h1, g1⟩ := hx
      exact ⟨neg_mem h1, isGivenByPresentedFunction_neg Z g1⟩
    | mul x y _ _ hx hy =>
      obtain ⟨h1, g1⟩ := hx
      obtain ⟨h2, g2⟩ := hy
      exact ⟨mul_mem h1 h2, isGivenByPresentedFunction_mul Z g1 g2⟩
  obtain ⟨hyL, gy⟩ := key y hy
  obtain ⟨hzL, gz⟩ := key z hz
  refine ⟨⟨y, hyL⟩, ⟨z, hzL⟩, gy, gz, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div]
  exact hyz.symm

theorem exists_specialisation_norm_eq_of_isGivenByPresentedFunction (hBig : IsLargeHahnField k Ω) (Z : GaussExtension Y) (j₀ : Fin Z.m) (hj₀ : Z.r j₀ = Y.ru)
    {ι : Type*} (S : Finset ι) (g : ι → extensionField Z) (hg : ∀ j ∈ S, IsGivenByPresentedFunction Z (g j)) :
    ∃ c : Fin X.e → Polynomial k, ∀ j ∈ S, ∀ ϑ, IsSpecialisationAt Z j₀ c ϑ → ‖ϑ (g j)‖ = ‖Z.Qb (g j)‖ := by
  classical
  choose! f hf1 hf2 hf3 using hg
  obtain ⟨c, hc⟩ := exists_polynomial_point_norm_isPresentedFunction_eq (extensionValuation Z) (isGround_groundIn_extensionValuation Z) (norm_aeval_gaussVars_div_eq_one hBig.triv Z hj₀ (isGaussTuple_variables Z)) (algebraMap (extensionField Z) Ω)
    (fun r => (extensionValuation_apply Z r).symm) (integerInclusion Z) rfl Y.s' (isGaussPoint_integerInclusion_scaledParams Z)
    (S.filter fun j => Z.Qb (g j) ≠ 0) f (fun j hj => hf1 j (Finset.mem_filter.1 hj).1)
    (fun j hj => by rw [← hf3 j (Finset.mem_filter.1 hj).1]; exact (Finset.mem_filter.1 hj).2)
  refine ⟨c, fun j hj ϑ hϑ => ?_⟩
  by_cases h0 : Z.Qb (g j) = 0
  · have hz : g j = 0 := Z.Qb.toRingHom.injective (h0.trans (map_zero _).symm)
    rw [hz, map_zero, map_zero]
  · rw [hf2 j hj j₀ c ϑ hϑ, hf3 j hj]
    exact hc j (Finset.mem_filter.2 ⟨hj, h0⟩)

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
