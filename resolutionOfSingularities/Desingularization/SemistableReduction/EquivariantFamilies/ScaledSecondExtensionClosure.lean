import Desingularization.SemistableReduction.EquivariantFamilies.ScaledSecondExtensionMonomial
import Desingularization.SemistableReduction.GoodOpenLoci.SpecializedParameter
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem scaledSecondExtension_mem_closure [CompleteSpace Ω] (hL : HenselianValuesMemHenselization k Ω) (Y : PushedValuation X) (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1)
    (L : IntermediateField k Ω) (hKL : K ≤ L) (huL : Y.u ∈ L) (hwL : ∀ i, w i ∈ L) (b : chartSubring X.C₁) :
    SecondExtensionExpansion.scaledSecondExtension Y w b ∈ closure (L : Set Ω) := by
  have hf := (X.h₂ true).hf b (SecondExtensionExpansion.toSecondChart X b) rfl
  rw [PushedEmbedding.maximalIdealMvPolynomial_eq_map_smallNormIdeal] at hf
  obtain ⟨cc, hc1, hc2⟩ := henselianFunctionsAreRestrictedPowerSeries (chartSubring X.C₂) (PushedEmbedding.smallNormIdeal X.C₂) Ω X.e _ _ hf
  obtain ⟨-, -, hs⟩ := hc2 _ (PushedEmbedding.isAdmissible_restrictPoint X.C₂)
  have h := hs _ (norm_secondNormalizer_mul_div_parameter_le_one Y w hw)
  let S : Subfield Ω := L.toSubfield.topologicalClosure
  have hSc : IsClosed (S : Set Ω) := isClosed_closure
  have hcc : ∀ d, cc (restrictPoint K.val (chartSubring X.C₂)) d ∈ S := fun d => by
    have := (hL K X.C₂ (chartSubring X.C₂) (PushedEmbedding.smallNormIdeal X.C₂) (fun π => cc π d) _ (restrictPoint K.val (chartSubring X.C₂))
      (hc1 _) (fun z => PushedEmbedding.mem_localHenselization_of_mem_localRing X.C₂ (PushedEmbedding.coe_chartSubring_mem_localRing X.C₂ z)) (fun z hz => PushedEmbedding.norm_lt_one_of_mem_smallNormIdeal X.C₂ z hz)).1
    exact closure_mono (fun x hx => hKL hx) (PushedEmbedding.localHenselization_subset_closure X.C₂ this)
  have hσ : ∀ i, ((X.ν₂ : K) : Ω) * (w i / Y.u) ∈ L := fun i =>
    mul_mem (hKL (X.ν₂ : K).2) (div_mem (hwL i) huL)
  have hmem : ∀ s : Finset (Fin X.e →₀ ℕ), (∑ d ∈ s, cc (restrictPoint K.val (chartSubring X.C₂)) d *
      ∏ i, (((X.ν₂ : K) : Ω) * (w i / Y.u)) ^ d i) ∈ S := fun s =>
    Subfield.sum_mem _ fun d _ => Subfield.mul_mem _ (hcc d)
      (Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ (subset_closure (hσ i)) _)
  show SecondExtensionExpansion.scaledSecondExtension Y w b ∈ S
  exact hSc.mem_of_tendsto h (Eventually.of_forall hmem)

theorem algHom_mem_closure_of_eq_scaledSecondExtension [CompleteSpace Ω] (hL : HenselianValuesMemHenselization k Ω) (Y : PushedValuation X) (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1)
    (L : IntermediateField k Ω) (hKL : K ≤ L) (huL : Y.u ∈ L) (hwL : ∀ i, w i ∈ L) (θ₁ : K →ₐ[k] Ω)
    (hθ : ∀ b : chartSubring X.C₁, θ₁ (b : K) = SecondExtensionExpansion.scaledSecondExtension Y w b) (x : K) : θ₁ x ∈ closure (L : Set Ω) := by
  have := PushedEmbedding.isFractionRing_chartSubring X.C₁
  obtain ⟨g, h, -, rfl⟩ := IsFractionRing.div_surjective (A := chartSubring X.C₁) x
  let S : Subfield Ω := L.toSubfield.topologicalClosure
  show θ₁ (algebraMap _ K g / algebraMap _ K h) ∈ S
  rw [map_div₀]
  have h1 := scaledSecondExtension_mem_closure hL Y w hw L hKL huL hwL g
  rw [← hθ g] at h1
  have h2 := scaledSecondExtension_mem_closure hL Y w hw L hKL huL hwL h
  rw [← hθ h] at h2
  exact Subfield.div_mem _ h1 h2

theorem apply_mem_closure_of_isSpecializationMap [CompleteSpace Ω] (hL : HenselianValuesMemHenselization k Ω) (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (h : IsSpecializationMap Z j c ϑ) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) :
    ϑ f ∈ closure ((adjoinTuple (adjoinTuple K ![Y.u]) Z.b : IntermediateField k Ω) : Set Ω) := by
  have hKL : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans le_sup_left
  have huL : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (PushedEmbedding.mem_adjoinTuple K ![Y.u] 0)
  have hbL : Z.b j ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    (le_sup_right : adjoin k _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin k _ ⟨j, rfl⟩)
  have hwL : ∀ i, polynomialConstants Z j c i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun i =>
    Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation.aeval_mem (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubalgebra
      (show Z.b j / Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b from div_mem hbL huL) (c i)
  have hw : ∀ i, ‖polynomialConstants Z j c i‖ ≤ 1 := norm_polynomialConstants_le_one hk Z hj c
  let θ₁ : K →ₐ[k] Ω := ϑ.comp (IntermediateField.inclusion hKL)
  have hθ : ∀ b : chartSubring X.C₁, θ₁ (b : K) = SecondExtensionExpansion.scaledSecondExtension Y (polynomialConstants Z j c) b := fun b => apply_eq_scaledSecondExtension h b _ rfl
  let S : Subfield Ω := (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubfield.topologicalClosure
  have hkS : ∀ x : k, algebraMap k Ω x ∈ S := fun x =>
    subset_closure ((adjoinTuple (adjoinTuple K ![Y.u]) Z.b).algebraMap_mem x)
  let S' : IntermediateField k Ω := S.toIntermediateField hkS
  let T : IntermediateField k (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := S'.comap ϑ
  have hle : adjoinTuple (adjoinTuple K ![Y.u]) Z.b ≤ T.map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    refine sup_le (sup_le (fun x hx => ?_) ?_) ?_
    · refine ⟨⟨x, hKL hx⟩, ?_, rfl⟩
      show θ₁ ⟨x, hx⟩ ∈ S
      exact algHom_mem_closure_of_eq_scaledSecondExtension hL Y _ hw _ hKL huL hwL θ₁ hθ ⟨x, hx⟩
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      refine ⟨⟨Y.u, huL⟩, ?_, by simp⟩
      show ϑ ⟨Y.u, huL⟩ ∈ S
      rw [h.2 0 ⟨Y.u, huL⟩ (by simp [TowerExtensions.parameterAndGaussVariables])]
      exact subset_closure huL
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hb : Z.b i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
        (le_sup_right : adjoin k _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin k _ ⟨i, rfl⟩)
      refine ⟨⟨Z.b i, hb⟩, ?_, rfl⟩
      show ϑ ⟨Z.b i, hb⟩ ∈ S
      rw [h.2 i.succ ⟨Z.b i, hb⟩ (by simp [TowerExtensions.parameterAndGaussVariables])]
      exact subset_closure hb
  obtain ⟨z, hz, hzf⟩ := hle f.2
  have hzf' : z = f := Subtype.ext hzf
  subst hzf'
  exact hz

end Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
