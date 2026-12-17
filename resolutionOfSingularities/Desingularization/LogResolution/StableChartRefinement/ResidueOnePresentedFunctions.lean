import Desingularization.LogResolution.StableChartRefinement.LetterExtensionUpTower
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
open Desingularization.LogResolution.PushedBall.PointExtension

section
variable {A : Type u} [CommRing A] {gA : Subring A} {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] {I : Ideal A}

theorem isPresentedFunctionWithResidue_one_pow {y : (A →+* F) → F} (hy : IsPresentedFunctionWithResidue gA I y 1) : ∀ n : ℕ, IsPresentedFunctionWithResidue gA I (fun π => y π ^ n) 1 := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 A F I
  intro n
  induction n with
  | zero => exact hR.2.2.2.1 _ _ _ (hR.1 1) fun π _ => by simp
  | succ n ih =>
    have h := (hR.2.1 _ _ _ _ ih hy).2.1
    rw [mul_one] at h
    exact hR.2.2.2.1 _ _ _ h fun π _ => by simp [pow_succ]

theorem isPresentedFunctionWithResidue_one_zpow {y : (A →+* F) → F} (hy : IsPresentedFunctionWithResidue gA I y 1) : ∀ n : ℤ, IsPresentedFunctionWithResidue gA I (fun π => y π ^ n) 1 := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 A F I
  intro n
  cases n with
  | ofNat n => exact hR.2.2.2.1 _ _ _ (isPresentedFunctionWithResidue_one_pow hy n) fun π _ => by simp
  | negSucc n =>
    have h := hR.2.2.2.2.2 _ _ 1 (isPresentedFunctionWithResidue_one_pow hy (n+1)) (by simp)
    exact hR.2.2.2.1 _ _ _ h fun π _ => by simp [zpow_negSucc]

theorem isPresentedFunctionWithResidue_one_prod {ι : Type*} (s : Finset ι) (f : ι → (A →+* F) → F) (hf : ∀ i ∈ s, IsPresentedFunctionWithResidue gA I (f i) 1) :
    IsPresentedFunctionWithResidue gA I (fun π => ∏ i ∈ s, f i π) 1 := by
  classical
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 A F I
  induction s using Finset.induction_on with
  | empty => exact hR.2.2.2.1 _ _ _ (hR.1 1) fun π _ => by simp
  | insert a s ha ih =>
    have h := (hR.2.1 _ _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).2.1
    rw [mul_one] at h
    exact hR.2.2.2.1 _ _ _ h fun π _ => by simp [Finset.prod_insert ha]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ChartAtlas k K v)

theorem apply_eq_of_eq_at_gaussPoints (hL : HasIsometricGaussPoints k v F) (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0)
    {f g : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {a b : MvPolynomial (Fin e) (𝒜.R j)}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f a) (hg : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) g b)
    (h0 : ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ s : Fin e → F, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s →
      f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) = g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l))
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) : f π = g π := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  exact eq_of_isPresentedFunction_of_eq_at_gaussPoint 𝒜 hP hs₀ j ν hν ⟨_, hf⟩ ⟨_, hg⟩ (h0 P hP s₀ hs₀) π hπ

end
end Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends
