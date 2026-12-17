import Desingularization.LogResolution.StableChartRefinement.NearnessOfNormBound
import Desingularization.LogResolution.StableChartRefinement.CenteredPointImage
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem hasGroupLaw_of_fixesParameterAndMatchesPoints [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω))
    (hEps : Desingularization.LogResolution.LocalUniformizationCharts.ExpNegEpsProperties k Ω (normValuation Ω)) (hCor : Desingularization.LogResolution.LocalUniformizationCharts.ExistsExtensionOfNearPoint k Ω (normValuation Ω))
    (hJ : PushedJacobianBoundAt p K a FF ℓA) (hBQ : PushedBallLemmaOfMemAt p K a FF ℓA)
    (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hE₁ : HasLocalMonomialization Y.pushedGround (normValuation Ω) Y.Q.fieldRange) (hF₁ : IsFull (normValuation Ω) Y.Q.fieldRange) (hcap : GroupLawCompatible X)
    (t : Fin n) (Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) (hC : FixesParameterAndMatchesPoints Y t Φ₁) : Φ₁.HasGroupLaw := by
  obtain ⟨c, a'₀, a''₀, P₁, P₂, P₃, C, j', j'', jm, ϖ, hcR, hgs, hC1C, hCC2, hiso, hfix, hj'', hja, hQ0, hgC1,
    hgC, -, hϖ, hϖθ, hlt, hcoord⟩ := hcap t
  refine ⟨Fin.append (fun i => imageInField Y (c i)) 0, fun i => ?_, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (norm_imageOnBase_of_mem_thirdChart Y hY (c i) (MonomialElements.firstChart_centerRing_le_thirdChart X (hcR i))).1
    | right i =>
      rw [Fin.append_right]; simp
  obtain ⟨S', Pt, hS', hPt, hPtK, hid⟩ := exists_isCentredPoint_matching_movesTo hP1 hLH hLF Y hY hga hg1 hC c a'₀ a''₀ P₁ P₂ P₃ C j' j'' jm
    hcR hgs (isCenterOfFiniteType_of_isDominatedBy X.G₁ hC1C) hCC2 hiso hfix hj'' hja hQ0 hgC1 hgC a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3
  obtain ⟨j₁, hj₁i, hj₁K, -, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂i, hj₂K, -, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃i, hj₃K, -, hQ₃⟩ := h3
  have hQ₁' : ∀ f, Q₁ f = j₁ (Φ₁.g f) := fun f => by rw [hQ₁ f]; simp
  have hQ₂' : ∀ f, Q₂ f = j₂ (Φ₁.g f) := fun f => by rw [hQ₂ f]; simp
  have hQ₃' : ∀ f, Q₃ f = j₃ (Φ₁.g f) := fun f => by rw [hQ₃ f]; simp
  have h₂ : ∀ z, ‖Q₂ z‖ = ‖(z : Ω)‖ := fun z => by rw [hQ₂', hj₂i, Φ₁.iso]
  have hu₂ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₂ z = Y.u := fun z hz => by
    rw [hQ₂', hz, hC.1, ← hz, hj₂K z, hQ₁', hz, hC.1, ← hz, hj₁K z]; rfl
  have hu₃ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₃ z = Y.u := fun z hz => by
    rw [hQ₃', hz, hC.1, ← hz, hj₃K z]; rfl
  have hlt' : ∃ θu : ℝ, θu < 1 ∧ ∀ x : K, (x : Ω) ∈ X.C₁.R → ‖Q₃ (imageInField Y x) - Q₂ (imageInField Y x)‖ ≤ θu := by
    obtain ⟨θ, hθ, hb⟩ := exists_norm_le_lt_one_of_isCentredPoint hLH hP1 X.C₂ X.secondChart_isCenterOfFiniteType X.full hgs S' hS' Pt hPt
    obtain ⟨θ₁, hθ₁, hlt⟩ := hlt
    refine ⟨θ, hθ, fun x hx => ?_⟩
    obtain ⟨y₂, y₃, hy₂, hy₃, e₂, e₃⟩ := hid x hx
    rw [e₂, e₃, norm_sub_rev, ← map_sub]
    refine hb _ ?_
    rw [Subalgebra.coe_sub, hy₂, hy₃]; exact (hlt x hx).trans_lt hθ₁
  have hco' : ∀ i (x ν : K), (x : Ω) = X.C₁.coords i → (ν : Ω) = X.C₁.logNormalizer i →
      ‖Q₃ (imageInField Y x) - Q₂ (imageInField Y x)‖ ≤ X.θ * ‖imageOnBase Y ν‖ := by
    intro i x ν hx hν
    have hxR : (x : Ω) ∈ X.C₁.R := by rw [hx]; exact coords_mem_centerRing X.C₁ i
    obtain ⟨y₂, y₃, hy₂, hy₃, e₂, e₃⟩ := hid x hxR
    have hD : ((y₂ - y₃ : S') : Ω) / (ϖ * X.C₁.logNormalizer i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ (Fin.append a'₀ a''₀)) := by
      rw [Subalgebra.coe_sub, hy₂, hy₃]; exact hcoord i x hx
    have hb := norm_isCentredPoint_apply_le_contractionBound_mul Y hY S' Pt hS' hPt hPtK ϖ hϖ hϖθ i ν hν (y₂ - y₃) hD
    rw [e₂, e₃, norm_sub_rev, ← map_sub]; exact hb
  exact isNear_of_norm_sub_le hw hEps hCor hJ hBQ Y hY hE₁ hF₁ Q₂ Q₃ h₂ hu₂ hu₃ hlt' hco'

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
