import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.UnitTimesMonomial
import Desingularization.LogResolution.StableChartRefinement.SpecializationProperties
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def uInField (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    ((le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))⟩

theorem uInField_ne_zero (Z : GaussExtension Y) : uInField Z ≠ 0 := fun h => gaussVariable_ne_zero Y (congrArg Subtype.val h)

theorem apply_uInField_of_isSpecializationAt {Z : GaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    (hϑ : IsSpecialisationAt Z j c ϑ) : ϑ (uInField Z) = Y.u := hϑ.2 0 (uInField Z) rfl

def generatorInField (Z : GaussExtension Y) (j : Fin Z.m) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨Z.b j, (le_sup_right : IntermediateField.adjoin k (Set.range Z.b) ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)⟩

noncomputable def generatorDivU (Z : GaussExtension Y) (j : Fin Z.m) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := generatorInField Z j / uInField Z

theorem apply_generatorDivU_of_isSpecializationAt {Z : GaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    (hϑ : IsSpecialisationAt Z j c ϑ) : ϑ (generatorDivU Z j) = Z.b j / Y.u := by
  rw [generatorDivU, map_div₀, apply_uInField_of_isSpecializationAt hϑ, hϑ.2 j.succ (generatorInField Z j) rfl]; rfl

theorem extendedPoint_uInField (Z : GaussExtension Y) : Z.Qb (uInField Z) = Y.u :=
  Z.Qb_Q ⟨Y.u, (le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)⟩ (uInField Z) rfl |>.trans (Y.Q_u _ rfl)

theorem extendedPoint_generatorDivU_mem_centerRing (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) : Z.Qb (generatorDivU Z j) ∈ Z.R₁.R := by
  rw [generatorDivU, map_div₀, extendedPoint_uInField, Z.Qb_b j (generatorInField Z j) rfl]
  exact gaussVars_div_mem_centerRing Z hj Z.R₁ Z.mono.1 (Z.mono.2 j)

theorem thirdScale_ne_zero : ((X.ν₃ : K) : Ω) ≠ 0 := by
  obtain ⟨e, -, he1, α, hα⟩ := (X.h₃ true).mono
  rw [hα]
  refine mul_ne_zero (fun h => ?_) (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (X.C₃.valIndep.1 l))
  rw [h, map_zero] at he1; exact zero_ne_one he1

noncomputable def nuThreeDivU (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBaseField Z (X.ν₃ : K) / uInField Z
noncomputable def nuTwoDivU (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBaseField Z (X.ν₂ : K) / uInField Z

theorem mem_centerRing_of_isMultipleOfFullMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {ψ : Ω} (h : C.IsMultipleOfFullMonomial ψ) : ψ ∈ C.R := by
  have hne : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C.valIndep.1 i)
  have e : ψ = (ψ / ∏ i, C.x i) * ∏ i, C.x i := (div_mul_cancel₀ ψ hne).symm
  rw [e]; exact mul_mem h (prod_mem fun i _ => (C.x_mem i).1)

theorem extendedPoint_nuThreeDivU_mem_centerRing (Z : GaussExtension Y) : Z.Qb (nuThreeDivU Z) ∈ Z.R₁.R := mem_centerRing_of_isMultipleOfFullMonomial _ (Z.nu (nuThreeDivU Z) rfl)

theorem extendedPoint_nuTwoDivU_mem_centerRing (Z : GaussExtension Y) : Z.Qb (nuTwoDivU Z) ∈ Z.R₁.R := by
  have h3 : ofBaseField Z (X.ν₃ : K) ≠ 0 := fun h => thirdScale_ne_zero (X := X) (congrArg Subtype.val h)
  have e : nuTwoDivU Z = ofBaseField Z (X.ν₂ : K) / ofBaseField Z (X.ν₃ : K) * nuThreeDivU Z := by
    simp only [nuTwoDivU, nuThreeDivU]; field_simp
  rw [e, map_mul]
  refine mul_mem ?_ (extendedPoint_nuThreeDivU_mem_centerRing Z)
  exact (Z.above _ X.ratio.1).1

noncomputable def chartCoordInField (Z : GaussExtension Y) (i : Fin X.C₂.r) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBaseField Z ⟨X.C₂.x i, secondChart_monomialCoords_mem i⟩

theorem secondChart_monomialCoords_mem_thirdChart (i : Fin X.C₂.r) : X.C₂.x i ∈ X.C₃.R := (X.h₃ true).le.1.1 (X.C₂.x_mem i).1

theorem isMonomial_extendedPoint_chartCoordInField (Z : GaussExtension Y) (i : Fin X.C₂.r) : Z.R₁.IsMonomial (Z.Qb (chartCoordInField Z i)) :=
  (Z.above (chartCoordInField Z i) (secondChart_monomialCoords_mem_thirdChart i)).2.2 ((X.h₃ true).le.2 i)

theorem norm_specialization_secondChart_monomialCoords (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ) (i : Fin X.C₂.r) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = X.C₂.x i) : ‖ϑ f‖ = ‖X.C₂.x i‖ := by
  haveI := hc; haveI := hΩ
  let b3 : centerSubring X.C₃ := ⟨⟨X.C₂.x i, secondChart_monomialCoords_mem i⟩, secondChart_monomialCoords_mem_thirdChart i⟩
  let b' : centerSubring X.C₄ := ⟨b3, X.h₄.le.1.1 b3.2⟩
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b3 b' rfl ((X.h₃ true).le.2 i)
  have eth := apply_eq_fourthPointMap_of_isSpecialisationAt hB hc hΩ hk hj hϑ b3 f hf
  have h2 := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy (pointAtParameter Y (constantsAtRatio Z j c)) (isAdmissible_pointAtParameter (norm_constantsAtRatio_le_one hB Z hj c))
  rw [map_one] at h2
  have hy1 : ‖y (pointAtParameter Y (constantsAtRatio Z j c))‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one h2.1
  have e : pointAtParameter Y (constantsAtRatio Z j c) (MvPolynomial.C b') = X.C₂.x i := by
    simp only [pointAtParameter, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [eth, hT _ (isAdmissible_pointAtParameter (norm_constantsAtRatio_le_one hB Z hj c)), e, norm_mul, hy1, mul_one]

theorem eventuallySpecializationProperties (hTowerExtensionInverse : ThetaInverseExtensionComp (X := X)) (hV : IsValuedFunctionFieldOverGround κg K) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) :
    BallPoints.SecondChartExtension.EventuallySpecializationProperties (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hc, hΩ, hk, -, -, -, -, hG0⟩ := hC
  have hG : IsChartRingGenerator Z H₀ := hG0
  obtain ⟨H1, hH1⟩ := exists_preservesNormsOn_thirdChart_mem_centerRing hB hc hΩ hk hj hG
  obtain ⟨H2, hH2⟩ := exists_preservesNormsOn_isMonomial hG (chartCoordInField Z) (isMonomial_extendedPoint_chartCoordInField Z)
  obtain ⟨H3, hH3⟩ := exists_preservesNormsOn_family_mem_centerRing hG ![nuThreeDivU Z, nuTwoDivU Z, generatorDivU Z j] (fun l => by
    fin_cases l
    · exact extendedPoint_nuThreeDivU_mem_centerRing Z
    · exact extendedPoint_nuTwoDivU_mem_centerRing Z
    · exact extendedPoint_generatorDivU_mem_centerRing Z hj)
  refine ⟨H1 ∪ H2 ∪ H3, fun c ϑ C' S hGd hK => ?_⟩
  obtain ⟨hϑ, hR, hX, -, -, -, -, -⟩ := hGd
  have hK1 : PreservesNormsOn Z H1 ϑ := fun h hh => hK h (by simp [hh])
  have hK2 : PreservesNormsOn Z H2 ϑ := fun h hh => hK h (by simp [hh])
  have hPreservesNormsH3 : PreservesNormsOn Z H3 ϑ := fun h hh => hK h (by simp [hh])
  have hChartImageMem := hH1 c ϑ hϑ hK1 C' hR
  have h3u : ϑ (nuThreeDivU Z) ∈ C'.R := (hH3 ϑ hPreservesNormsH3 C' hR 0).1
  have h2u : ϑ (nuTwoDivU Z) ∈ C'.R := (hH3 ϑ hPreservesNormsH3 C' hR 1).1
  have hom : Z.b j / Y.u ∈ C'.R := by rw [← apply_generatorDivU_of_isSpecializationAt hϑ]; exact (hH3 ϑ hPreservesNormsH3 C' hR 2).1
  have hcA : ∀ i, constantsAtRatio Z j c i ∈ C'.R := fun i => Desingularization.LogResolution.AdditiveActions.GaussTupleNorms.aeval_mem C'.R hom (c i)
  obtain ⟨Sh, hSh, hRS, -, -⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C' hR.2.2.2
  have hSl : ∀ x, x ∈ Sh → x ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R := fun x hx => by rw [← hSh]; exact hx
  have hu : ϑ (uInField Z) = Y.u := apply_uInField_of_isSpecializationAt hϑ
  have e3 : ϑ (ofBaseField Z (X.ν₃ : K)) = ϑ (nuThreeDivU Z) * Y.u := by
    have hm : ofBaseField Z (X.ν₃ : K) = nuThreeDivU Z * uInField Z := by simp only [nuThreeDivU]; rw [div_mul_cancel₀ _ (uInField_ne_zero Z)]
    rw [hm, map_mul, hu]
  have e2 : ϑ (ofBaseField Z (X.ν₂ : K)) = ϑ (nuTwoDivU Z) * Y.u := by
    have hm : ofBaseField Z (X.ν₂ : K) = nuTwoDivU Z * uInField Z := by simp only [nuTwoDivU]; rw [div_mul_cancel₀ _ (uInField_ne_zero Z)]
    rw [hm, map_mul, hu]
  have hNu : ∀ i, ϑ (ofBaseField Z (X.ν₃ : K)) * parameterDivUnit Y (constantsAtRatio Z j c) i ∈ C'.R := fun i => by
    have e : ϑ (ofBaseField Z (X.ν₃ : K)) * parameterDivUnit Y (constantsAtRatio Z j c) i = ϑ (nuThreeDivU Z) * constantsAtRatio Z j c i := by
      rw [e3, parameterDivUnit]; field_simp [gaussVariable_ne_zero Y]
    rw [e]; exact mul_mem h3u (hcA i)
  have hT3 := secondChart_mem_localHenselization_of_isSpecializationAt hB hc hΩ hk hTowerExtensionInverse hV hGa hj hϑ hR.2.2.2 hChartImageMem hNu
  refine ⟨?_, fun f hf => ?_, fun i f hf => ?_⟩
  · obtain ⟨y, hy, -, hyv⟩ := hT3.2.1 X.ν₂ (X.h₂ true).mono
    have e : ((X.ν₂ : K) : Ω) / Y.u = ϑ (nuTwoDivU Z) * y := by
      rw [hyv, e2]; field_simp [gaussVariable_ne_zero Y]
    rw [e]
    have hy' : y ∈ Sh := by rw [← SetLike.mem_coe, hSh]; exact hy
    exact hSl _ (mul_mem (hRS h2u) hy')
  · let b3 : centerSubring X.C₃ := ⟨⟨f, mem_of_mem_centerRing X.C₂ hf⟩, (X.h₃ true).le.1.1 hf⟩
    refine ⟨hSl _ (hRS (hChartImageMem b3 f rfl)), ?_⟩
    rw [apply_eq_fourthPointMap_of_isSpecialisationAt hB hc hΩ hk hj hϑ b3 f rfl]
    exact (norm_fourthPointMap_constantsAtRatio_sub_lt_one (Y := Y) hB hc hΩ hj c b3).1
  · refine ⟨norm_specialization_secondChart_monomialCoords hB hc hΩ hk hj hϑ i f hf, ?_⟩
    obtain ⟨ε, e, hε, hε1, hεe⟩ := hH2 ϑ hK2 C' hR hX i
    have hf' : f = chartCoordInField Z i := Subtype.ext hf
    have hne : ∏ l, C'.x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (C'.valIndep.1 l))
    refine ⟨e, ?_, ?_⟩
    · rw [hf', hεe, mul_div_cancel_right₀ _ hne]; exact hSl _ (hRS hε)
    · rw [hf', hεe, mul_div_cancel_right₀ _ hne]; exact hε1

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
