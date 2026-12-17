import Desingularization.SemistableReduction.WeightedGaussCompletion.FiniteOrbitApproximation
import Desingularization.SemistableReduction.WeightedGaussCompletion.AdjoinResidueBasis
open Polynomial
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalFlagResidues
open Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

def FlagResiduesAlgebraicOverAdjoinResidues : Prop :=
  ∀ {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (S : SimpleRootSetup K) (F : OrthogonalFrame S)
    (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) {N : ℕ} (W : OrthonormalFlagBasis S N) {i : ℕ} (τ : Fin i → K),
    (∀ y ∈ S.L, IsAlgebraic (S.baseClosure ⊔ Subfield.closure (Set.range τ) : Subfield K) y) →
    ∀ (K' : Subfield K), S.baseClosureAdjoinRoot ≤ K' → ∀ (ybar : Fin i → Desingularization.NonarchimedeanAnalysis.NormResidueField K), AlgebraicIndependent (residueSubfield K') ybar →
    (∀ l, ybar l ∈ Algebra.adjoin (residueSubfield K') (Set.range fun a => residue (F.frameVector a))) → ∀ (i0 : Fin N),
    IsAlgebraic (IntermediateField.adjoin (S.intermediateResidueField hPK1) (Set.range F.residueFrameVector)) (W.residueBasis i0)

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem exists_orthonormalFlagBasis_of_forall_mem_span (hB : ExistsBestApproximation.{u}) (S : SimpleRootSetup K) (hP : Desingularization.AbsorbingWords.SphericallyComplete S.P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r) {ι : Type} [Fintype ι] (v : ι → K)
    (hv : ∀ k, v k ∈ Submodule.span S.P (S.L : Set K)) :
    ∃ (N : ℕ) (W : OrthonormalFlagBasis S N), ∀ k, v k ∈ Submodule.span S.P (Set.range W.w) := by
  classical
  obtain ⟨N, W, hW⟩ := exists_orthonormalFlagBasis_span hB S hP honto (v ∘ (Fintype.equivFin ι).symm) (fun k => hv _)
  refine ⟨N, W, fun k => ?_⟩
  have := hW (Fintype.equivFin ι k)
  simpa using this

theorem exists_orthonormalFlagBasis_residueFrameVector_mem_adjoin (hB : ExistsBestApproximation.{u}) (S : SimpleRootSetup K) (F : OrthogonalFrame S) (hPK1 : S.P ≤ S.baseClosureAdjoinRoot)
    (hP : Desingularization.AbsorbingWords.SphericallyComplete S.P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r) {y : K}
    (hy : y ∈ Submodule.span S.P (S.L : Set K)) :
    ∃ (N : ℕ) (W : OrthonormalFlagBasis S N), y ∈ Submodule.span S.P (Set.range W.w) ∧
      ∀ a, F.residueFrameVector a ∈ IntermediateField.adjoin (S.intermediateResidueField hPK1) (Set.range W.residueBasis) := by
  classical
  choose D n d hnd hx using fun a => residue_frameVector_eq_sum S F honto a
  let v : Unit ⊕ (Σ a : Fin F.m, Fin (D a) ⊕ Fin (D a)) → K := fun k =>
    match k with
    | Sum.inl _ => y
    | Sum.inr ⟨a, Sum.inl j⟩ => n a j
    | Sum.inr ⟨a, Sum.inr j⟩ => d a j
  obtain ⟨N, W, hW⟩ := exists_orthonormalFlagBasis_of_forall_mem_span hB S hP honto v (fun k => by
    rcases k with _ | ⟨a, j | j⟩
    · exact hy
    · exact (hnd a j).1
    · exact (hnd a j).2.1)
  refine ⟨N, W, hW (Sum.inl ()), fun a => ?_⟩
  exact W.residueFrameVector_mem_adjoin_residueBasis hPK1 F a (n a) (d a) (fun j => hW (Sum.inr ⟨a, Sum.inl j⟩))
    (fun j => hW (Sum.inr ⟨a, Sum.inr j⟩)) (fun j => (hnd a j).2.2.1) (fun j => (hnd a j).2.2.2) (hx a)

theorem exists_finset_orbit_dist_lt_one {p : ℕ} [Fact p.Prime] [CharP K p] (hFiniteOrbitsOfWoundStab : FiniteOrbitsOfWoundStabilizer.{u} p) (hB : ExistsBestApproximation.{u})
    (hH : FlagResiduesAlgebraicOverAdjoinResidues.{u}) (S : SimpleRootSetup K) (F : OrthogonalFrame S) (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) (hPac : IsAlgClosed S.P)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete S.P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r)
    {j : ℕ} (u : Fin j → S.intermediateResidueField hPK1) (hu : IsPBasis p u) (J : Set (MvPolynomial (Fin F.m) (S.intermediateResidueField hPK1)))
    (hJb : BoundedTotalDegree J) (hJw : IsWound J)
    (hJs : ∀ σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot, IsImageFixingIsometry S σ → ∀ (A : Matrix (Fin F.m) (Fin F.m) K)
      (hAK1 : ∀ a b, A a b ∈ S.baseClosureAdjoinRoot) (hA1 : ∀ a b, ‖A a b‖ ≤ 1), (∀ a b, a < b → A a b = 0) →
      (∀ a, ‖A a a - 1‖ < 1) → (∀ a l, (A * F.M) a l = (σ ⟨F.M a l, F.coeffMatrix_mem a l⟩ : K)) →
      StabilizesSpan (RingHom.id _) J (F.residueMatrix hPK1 A hAK1 hA1))
    {i : ℕ} (τ : Fin i → K)
    (halgL : ∀ y ∈ S.L, IsAlgebraic (S.baseClosure ⊔ Subfield.closure (Set.range τ) : Subfield K) y)
    (K' : Subfield K) (hK1K' : S.baseClosureAdjoinRoot ≤ K') (ybar : Fin i → Desingularization.NonarchimedeanAnalysis.NormResidueField K) (hV : AlgebraicIndependent (residueSubfield K') ybar)
    (hVmem : ∀ l, ybar l ∈ Algebra.adjoin (residueSubfield K') (Set.range fun a => residue (F.frameVector a)))
    (Γ : Subgroup (S.compositum ≃+* S.compositum)) (hgood : ∀ γ ∈ Γ, IsResiduallyTrivialIsometry S γ)
    (hL : ∀ γ ∈ Γ, ∀ y : S.compositum, (y : K) ∈ S.L → γ y = y)
    (hP : ∀ γ ∈ Γ, ∀ y : S.compositum, (y : K) ∈ S.P → (γ y : K) ∈ S.P ∧ (y ≠ 0 → ‖(γ y : K) - y‖ < ‖(y : K)‖))
    (y : S.compositum) (hy1 : ‖(y : K)‖ ≤ 1) (hys : (y : K) ∈ Submodule.span S.P (S.L : Set K)) :
    ∃ T : Finset K, ∀ γ ∈ Γ, ∃ t ∈ T, ‖(γ y : K) - t‖ < 1 := by
  obtain ⟨N, W, hyW, hxw⟩ := exists_orthonormalFlagBasis_residueFrameVector_mem_adjoin hB S F hPK1 hsph honto hys
  have hfin := residue_orbit_finite_of_isWound hFiniteOrbitsOfWoundStab S F hPK1 hPac W j u hu J hJb hJw hJs hxw
    (fun i0 => hH S F hPK1 W τ halgL K' hK1K' ybar hV hVmem i0)
  exact exists_finset_norm_sub_lt_one_orbit S Γ hgood hL hP y hy1 (W.finite_residue_image_of_mem_span hfin hyW hy1)

end Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalFlagResidues
