import Desingularization.LogResolution.StableChartRefinement.ScaledParameter
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem exists_hasSum_fourthPointMap_expansion (hT : PresentedFunctionTateExpansion.{u}) (X : ChartTower p K a FF ℓA) (b : centerSubring X.C₃) :
    ∃ c : (Fin X.e →₀ ℕ) → Ω, Tendsto c cofinite (𝓝 0) ∧ (∀ d, c d ∈ closure (K : Set Ω)) ∧
      c 0 = X.Θ.act K.val 0 (b : K) ∧ ∀ σ : Fin X.e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) b) := by
  have hf := X.h₄.hf b (PushedPoint.liftToFinerChart X b) rfl
  rw [PushedPoint.maximalIdealMvPolynomial_eq_map] at hf
  obtain ⟨c, hc1, hc2⟩ := hT (centerSubring X.C₄) (groundIn X.Θ.gr (centerSubring X.C₄)) (PushedPoint.maximalIdeal X.C₄) Ω X.e
    (fun π => X.T₄ π b) (MvPolynomial.C (PushedPoint.liftToFinerChart X b)) hf
  obtain ⟨-, ht, hs⟩ := hc2 _ (PushedPoint.isAdmissible_restrictPoint X.C₄)
  refine ⟨c (restrictPoint K.val (centerSubring X.C₄)), ht, fun d => ?_, ?_, fun σ hσ => hs σ hσ⟩
  · exact PushedFamilies.apply_mem_of_isClosed_subfield (hc1 d) K.toSubfield.topologicalClosure
      (Subfield.isClosed_topologicalClosure _) _ (PushedPoint.isAdmissible_restrictPoint X.C₄)
      (fun z => Subfield.le_topologicalClosure _ (z : K).2)
  · have h0 := hs 0 (fun i => by simp)
    have h1 := PushedPoint.hasSum_eval_zero (c (restrictPoint K.val (centerSubring X.C₄)))
    rw [h1.unique h0]
    exact RingHom.congr_fun (PushedPoint.fourthPointMap_evalPoint_zero X) b

noncomputable abbrev thetaAtZero (X : ChartTower p K a FF ℓA) : K →ₐ[k] Ω := X.Θ.act K.val 0

theorem thetaAtZero_mem_closure (hT : PresentedFunctionTateExpansion.{u}) (X : ChartTower p K a FF ℓA) (f : K) : thetaAtZero X f ∈ closure (K : Set Ω) := by
  obtain ⟨κ0, B, hB, hR⟩ := X.C₃.aff
  obtain ⟨g, hg, h, hh, hfgh⟩ := (hB.2.2 f).1 f.2
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hR]; exact ⟨z, hz, 1, B.one_mem, by simp, by simp⟩
  have hBK : ∀ z ∈ B, z ∈ K := fun z hz => (hB.2.2 z).2 ⟨z, hz, 1, B.one_mem, by simp⟩
  have key : ∀ z (hz : z ∈ B), thetaAtZero X ⟨z, hBK z hz⟩ ∈ closure (K : Set Ω) := by
    intro z hz
    obtain ⟨c, -, hc, hc0, -⟩ := exists_hasSum_fourthPointMap_expansion hT X ⟨⟨z, hBK z hz⟩, hBR z hz⟩
    rw [← hc0]; exact hc 0
  have e : f = (⟨g, hBK g hg⟩ : K) / ⟨h, hBK h hh⟩ := Subtype.ext hfgh
  rw [e, map_div₀]
  exact K.toSubfield.topologicalClosure.div_mem (key g hg) (key h hh)

theorem norm_embedding_eq_of_isMonomial {X : ChartTower p K a FF ℓA} (Y : PushedValuation X) (b : centerSubring X.C₃) (hb : X.C₃.IsMonomial ((b : K) : Ω))
    (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f‖ = ‖((b : K) : Ω)‖ := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  obtain ⟨y, hy, hTu⟩ := X.h₄.unit b ⟨b, hb4⟩ rfl hb
  have hadm := PushedPoint.isAdmissible_evalPoint X.C₄ (norm_scaledParameter_le_one Y)
  rw [Y.Q_eq b f hf, show (fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) = scaledParameter Y from rfl,
    hTu _ hadm, norm_mul]
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1
  rw [map_one] at h1
  have hy1 : ‖y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) (scaledParameter Y))‖ = 1 := by
    have h2 := PushedPoint.norm_eq_of_norm_sub_lt (a := y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) (scaledParameter Y))) (b := (1 : Ω))
      (by rwa [norm_one])
    rwa [norm_one] at h2
  rw [hy1, mul_one]
  simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end Desingularization.LogResolution.PushedBall.DerivationExtension
