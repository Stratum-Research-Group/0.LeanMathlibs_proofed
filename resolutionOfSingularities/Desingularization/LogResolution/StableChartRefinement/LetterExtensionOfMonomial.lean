import Desingularization.LogResolution.StableChartRefinement.ResidueOneScaling
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
open Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ChartAtlas k K v)

theorem isResidueOneScaling_of_act_eq (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} (hgr : IsGradedTrivial ℓ) (j : 𝒜.ι) (ν : 𝒜.R j) (g : K)
    (hg : g ≠ 0) (c : K) (hc : c ∈ 𝒜.R j) (f' : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F)
    (hf' : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f' 0)
    (hfe : ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) →
      ℓ.act P σ g = P g * (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * σ l))) :
    IsResidueOneScaling 𝒜 ℓ j ν g (fun π => π (C ⟨c, hc⟩) + f' π) := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have hy0 := (hR.2.1 _ _ _ _ (hR.1 (C ⟨c, hc⟩)) hf').1
  have hpt : ∀ (P : K →ₐ[k] F) (σ : Fin e → F),
      (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * σ l) (C ⟨c, hc⟩) = P c := by
    intro P σ; simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  refine ⟨hR.2.2.1 _ _ _ hy0 (Ideal.subset_span ⟨⟨c, hc⟩ - 1, ?_, by rw [map_sub, map_one, add_zero]⟩),
    fun P hP s hs => by beta_reduce; rw [hfe P hP s hs, hpt]⟩
  obtain ⟨P, hP, -, -⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  have hs0 : ∀ l, ‖(0 : Fin e → F) l‖ ≤ 1 := fun l => by simp
  have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) (fun l => P (ν : K) * (0 : Fin e → F) l)
    (fun l => by simp)
  have hn := (hR.2.2.2.2.1 _ _ hf' _ hadm).1
  rw [map_zero, sub_zero] at hn
  have hgr1 := hgr P 0 hP hs0 g hg
  rw [hfe P hP 0 hs0] at hgr1
  have hPg : 0 < ‖P g‖ := by
    have : ‖P g‖₊ ≠ 0 := by rw [hP g]; exact (v.ne_zero_iff).2 hg
    exact norm_pos_iff.2 (fun h => this (by rw [h, nnnorm_zero]))
  have h2 : ‖P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l) - 1‖ < 1 := by
    have : P g * (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l)) - P g =
        P g * (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l) - 1) := by ring
    rw [this, norm_mul] at hgr1
    by_contra h
    push Not at h
    nlinarith
  have h3 : ‖P c - 1‖ < 1 := by
    have : P c - 1 = (P c + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l) - 1) +
        -f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * (0 : Fin e → F) l) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 (by rw [norm_neg]; exact hn))
  have h4 : ‖P (c - 1)‖₊ < 1 := by rw [map_sub, map_one]; exact_mod_cast h3
  rw [hP] at h4
  simpa using h4

end Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends

namespace Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
open Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ChartAtlas k K v)

theorem exists_isLetterExtension_apply_eq_mul_of_monomial (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} (hgr : IsGradedTrivial ℓ) {i j : 𝒜.ι} (hij : 𝒜.le i j)
    {ν : 𝒜.R j} (hν : (ν : K) ≠ 0) {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)}
    (hT : IsLetterExtension 𝒜 ℓ i j ν T) (b : 𝒜.R i) {r : ℕ} (u : K) (x : Fin r → K) (a : Fin r → ℤ)
    (hb : (b : K) = u * ∏ l, x l ^ a l) (yu : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F)
    (hyu : IsResidueOneScaling 𝒜 ℓ j ν u yu) (y : Fin r → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F)
    (hy : ∀ l, IsResidueOneScaling 𝒜 ℓ j ν (x l) (y l)) :
    ∃ Y, IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) Y 1 ∧ ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π →
      T π b = π (C ⟨b, 𝒜.le_R i j hij b.2⟩) * Y π := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have hY : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => yu π * ∏ l, y l π ^ a l) 1 := by
    have h := (hR.2.1 _ _ _ _ hyu.1 (isPresentedFunctionWithResidue_one_prod Finset.univ (fun l π => y l π ^ a l)
      fun l _ => isPresentedFunctionWithResidue_one_zpow (hy l).1 (a l))).2.1
    rwa [mul_one] at h
  have hbY := (hR.2.1 _ _ _ _ (hR.1 (C ⟨b, 𝒜.le_R i j hij b.2⟩)) hY).2.1
  rw [mul_one] at hbY
  refine ⟨_, hY, fun π hπ => apply_eq_of_eq_at_gaussPoints 𝒜 hL j ν hν (isPresentedFunctionWithResidue_isLetterExtension_apply 𝒜 hL hgr hij hT b) hbY (fun P hP s hs => ?_) π hπ⟩
  rw [hT.2.2 P s hP hs.1]
  have h1 : restrictPoint (ℓ.act P s) (𝒜.R i) b = ℓ.act P s (b : K) := rfl
  have h2 : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) (C ⟨b, 𝒜.le_R i j hij b.2⟩) = P b := by
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  have hx := fun l => (hy l).2 P hP s hs.1
  rw [h1, h2, hb, map_mul, map_mul, map_prod, map_prod, hyu.2 P hP s hs.1]
  simp only [map_zpow₀, hx, mul_zpow, Finset.prod_mul_distrib]
  ring

end Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
