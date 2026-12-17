import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension

section
variable {A B : Type u} [CommRing A] {gA : Subring A} [CommRing B] {gB : Subring B} {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem isPresentedFunctionWithResidue_comp {I : Ideal A} {J : Ideal B} (φ : A →+* B) (hφ : ∀ x ∈ I, φ x ∈ J)
    (hg : IsGround gA → IsGround gB ∧ ∀ c ∈ gA, φ c ∈ gB)
    {f : (A →+* F) → F} {a₀ : A} (hf : IsPresentedFunctionWithResidue gA I f a₀) : IsPresentedFunctionWithResidue gB J (fun π => f (π.comp φ)) (φ a₀) :=
  IsPresentedFunction.comp_ringHom φ hφ hg hf

theorem isPresentedFunctionWithResidue_sub {I : Ideal A} {f g : (A →+* F) → F} {a b : A} (hf : IsPresentedFunctionWithResidue gA I f a) (hg : IsPresentedFunctionWithResidue gA I g b) :
    IsPresentedFunctionWithResidue gA I (fun π => f π + -g π) (a + -b) := by
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 A F I
  exact (hR.2.1 _ _ _ _ hf (hR.2.1 _ _ _ _ hg hg).2.2).1

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  (𝒜 : ChartAtlas k K v)

theorem eq_of_eq_at_isGaussPoint {e : ℕ} (j : 𝒜.ι) (μ : 𝒜.R j) (hμ : (μ : K) ≠ 0) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P)
    {s₀ : Fin e → F} (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s₀)
    {f g : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {a b : MvPolynomial (Fin e) (𝒜.R j)}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f a) (hg : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) g b)
    (h0 : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (μ : K) * s₀ l) = g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (μ : K) * s₀ l))
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) : f π = g π :=
  eq_of_isPresentedFunction_of_eq_at_gaussPoint 𝒜 hP hs₀ j μ hμ ⟨_, hf⟩ ⟨_, hg⟩ h0 π hπ

theorem eq_of_eq_at_restrictPoint (j : 𝒜.ι) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P)
    {f g : (𝒜.R j →+* F) → F} {a b : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundIn 𝒜.gr (𝒜.R j)) (valuationLtOneIdeal v (𝒜.R j) (𝒜.R_le j)) f a) (hg : IsPresentedFunctionWithResidue (groundIn 𝒜.gr (𝒜.R j)) (valuationLtOneIdeal v (𝒜.R j) (𝒜.R_le j)) g b)
    (h0 : f (restrictPoint P (𝒜.R j)) = g (restrictPoint P (𝒜.R j)))
    (π : 𝒜.R j →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (valuationLtOneIdeal v (𝒜.R j) (𝒜.R_le j)) π) : f π = g π := by
  obtain ⟨p, hp, hc, hT⟩ := exists_prime_isThickPBasisRing_chartRing 𝒜
  haveI : Fact p.Prime := ⟨hp⟩
  have h := (presentedFunction_identityPrinciple p K F v (𝒜.R j) (groundIn 𝒜.gr (𝒜.R j)) _ _ (hT j) (P : K →+* F) hP).1
    (valuationLtOneIdeal v (𝒜.R j) (𝒜.R_le j)) (fun r => Iff.rfl) (fun π => f π + -g π) ⟨_, isPresentedFunctionWithResidue_sub hf hg⟩
    (by change f (restrictPoint P (𝒜.R j)) + -g (restrictPoint P (𝒜.R j)) = 0; simp [h0]) π hπ
  simpa [← sub_eq_add_neg, sub_eq_zero] using h

omit [NormedField F] [Algebra k F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem isGround_groundIn_of_map {A : Type u} [CommRing A] {g : Subring A} (j : 𝒜.ι) (φ : A →+* 𝒜.R j)
    (h : ∀ c ∈ g, ((φ c : 𝒜.R j) : K) ∈ 𝒜.gr) : IsGround g → IsGround (groundIn 𝒜.gr (𝒜.R j)) ∧ ∀ c ∈ g, φ c ∈ groundIn 𝒜.gr (𝒜.R j) :=
  fun _ => ⟨(IsPresentedFunction.isGround_groundIn_iff (groundField_le_chartRing 𝒜 j)).2 𝒜.gr_fgr, h⟩

omit [NormedField F] [Algebra k F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem isGround_groundPolynomial_of_map {A : Type u} [CommRing A] {g : Subring A} (j : 𝒜.ι) {e : ℕ} (φ : A →+* MvPolynomial (Fin e) (𝒜.R j))
    (h : ∀ c ∈ g, ∃ r : 𝒜.R j, (r : K) ∈ 𝒜.gr ∧ C r = φ c) :
    IsGround g → IsGround (groundPolynomial 𝒜.gr (𝒜.R j) e) ∧ ∀ c ∈ g, φ c ∈ groundPolynomial 𝒜.gr (𝒜.R j) e :=
  fun _ => ⟨(IsPresentedFunction.isGround_groundPolynomial_iff (groundField_le_chartRing 𝒜 j) e).2 𝒜.gr_fgr, h⟩

end
end Desingularization.LogResolution.PushedBall.ChartPointTower
