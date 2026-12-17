import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LetterExtensionExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionIdentity
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsGradedTrivialExtension
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer

section
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] {I : Ideal A}

theorem isHenselianFunctionWithResidue_one_pow {y : (A →+* F) → F} (hy : IsHenselianFunctionWithResidue I y 1) : ∀ n : ℕ, IsHenselianFunctionWithResidue I (fun π => y π ^ n) 1 := by
  have hR := henselianFunction_properties.2.1 A F I
  intro n
  induction n with
  | zero => exact hR.2.2.2.1 _ _ _ (hR.1 1) fun π _ => by simp
  | succ n ih =>
    have h := (hR.2.1 _ _ _ _ ih hy).2.1
    rw [mul_one] at h
    exact hR.2.2.2.1 _ _ _ h fun π _ => by simp [pow_succ]

theorem isHenselianFunctionWithResidue_one_zpow {y : (A →+* F) → F} (hy : IsHenselianFunctionWithResidue I y 1) : ∀ n : ℤ, IsHenselianFunctionWithResidue I (fun π => y π ^ n) 1 := by
  have hR := henselianFunction_properties.2.1 A F I
  intro n
  cases n with
  | ofNat n => exact hR.2.2.2.1 _ _ _ (isHenselianFunctionWithResidue_one_pow hy n) fun π _ => by simp
  | negSucc n =>
    have h := hR.2.2.2.2.2 _ _ 1 (isHenselianFunctionWithResidue_one_pow hy (n+1)) (by simp)
    exact hR.2.2.2.1 _ _ _ h fun π _ => by simp [zpow_negSucc]

theorem isHenselianFunctionWithResidue_one_prod {ι : Type*} (s : Finset ι) (f : ι → (A →+* F) → F) (hf : ∀ i ∈ s, IsHenselianFunctionWithResidue I (f i) 1) :
    IsHenselianFunctionWithResidue I (fun π => ∏ i ∈ s, f i π) 1 := by
  classical
  have hR := henselianFunction_properties.2.1 A F I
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
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : ValuationAtlas k K v)

theorem apply_eq_of_eq_at_gaussPoints (hL : ContainsGaussPoints k v F) (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0)
    {f g : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {a b : MvPolynomial (Fin e) (𝒜.R j)}
    (hf : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) f a) (hg : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) g b)
    (h0 : ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ s : Fin e → F, IsGaussPoint (restrictPoint P v.integer) s →
      f (evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) = g (evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l))
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R j) e) π) : f π = g π := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_isGaussPoint (e := e) hL
  obtain ⟨hadm, hinj⟩ := isAdmissiblePoint_and_injective_evalPoint_mul 𝒜 hP hs₀ j ν hν
  have := 𝒜.normal j
  have hR := henselianFunction_properties.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (extendedMaximalIdeal v (𝒜.R j) e)
  have hI := henselianFunctionIdentity_forall_completeAlgClosed henselianFunction_properties (MvPolynomial (Fin e) (𝒜.R j)) F (extendedMaximalIdeal v (𝒜.R j) e)
  have hd : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) (fun π => f π + -g π) (a + -b) :=
    (hR.2.1 _ _ _ _ hf (hR.2.1 _ _ _ _ hg hg).2.2).1
  have h := hI inferInstance (isIntegrallyClosed_mvPolynomial_fin _ e) (extendedMaximalIdeal_isPrime v _ (𝒜.R_le j) e)
    (fun π => f π + -g π) ⟨_, hd⟩ _ hadm hinj (by simp [h0 P hP s₀ hs₀]) π hπ
  simpa [← sub_eq_add_neg, sub_eq_zero] using h

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsGradedTrivialExtension
