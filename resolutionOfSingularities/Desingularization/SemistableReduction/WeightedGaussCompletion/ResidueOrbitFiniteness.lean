import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueBasis
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace OrthogonalFrame
variable {S : SimpleRootSetup K} (F : OrthogonalFrame S)

noncomputable def residueFrameVector (a : Fin F.m) : S.residueIntermediateField := S.residueOf (F.frameVector a) (F.frameVector_mem a) (F.norm_frameVector_le_one a)

noncomputable def residueMatrix (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) (A : Matrix (Fin F.m) (Fin F.m) K) (hAK1 : ∀ a b, A a b ∈ S.baseClosureAdjoinRoot)
    (hA1 : ∀ a b, ‖A a b‖ ≤ 1) : Matrix (Fin F.m) (Fin F.m) (S.intermediateResidueField hPK1) :=
  fun a b => ⟨S.residueOf (A a b) (S.baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot (hAK1 a b)) (hA1 a b),
    (S.mem_intermediateResidueField hPK1 _).2 (residue_mem_residueSubfield (hAK1 a b) (hA1 a b))⟩

theorem residueAlgEquiv_residueFrameVector_eq_sum (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) {σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot} (hσ : IsImageFixingIsometry S σ) (A : Matrix (Fin F.m) (Fin F.m) K)
    (hAK1 : ∀ a b, A a b ∈ S.baseClosureAdjoinRoot) (hA1 : ∀ a b, ‖A a b‖ ≤ 1)
    (hx : ∀ a, (σ ⟨F.frameVector a, F.frameVector_mem a⟩ : K) = ∑ b, A a b * F.frameVector b) (a : Fin F.m) :
    S.residueAlgEquiv σ hσ (F.residueFrameVector a) = ∑ l, F.residueMatrix hPK1 A hAK1 hA1 a l • F.residueFrameVector l := by
  apply Subtype.ext
  unfold residueFrameVector
  rw [SimpleRootSetup.residueAlgEquiv_residueOf, hx a, SimpleRootSetup.coe_sum_residueIntermediateField,
    residue_sum _ _ fun b _ => by rw [norm_mul]; exact mul_le_one₀ (hA1 a b) (norm_nonneg _) (F.norm_frameVector_le_one b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [SimpleRootSetup.coe_smul_intermediateResidueField, residue_mul (hA1 a b) (F.norm_frameVector_le_one b)]; rfl

end OrthogonalFrame

theorem residue_orbit_finite_of_isWound {p : ℕ} [Fact p.Prime] [CharP K p] (hFiniteOrbitsWoundStabilizer : FiniteOrbitsOfWoundStabilizer.{u} p) (S : SimpleRootSetup K)
    (F : OrthogonalFrame S) (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) (hPac : IsAlgClosed S.P) {N : ℕ} (W : OrthonormalFlagBasis S N) (j : ℕ)
    (u : Fin j → S.intermediateResidueField hPK1) (hu : IsPBasis p u) (J : Set (MvPolynomial (Fin F.m) (S.intermediateResidueField hPK1)))
    (hJb : BoundedTotalDegree J) (hJw : IsWound J)
    (hJs : ∀ σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot, IsImageFixingIsometry S σ → ∀ (A : Matrix (Fin F.m) (Fin F.m) K)
      (hAK1 : ∀ a b, A a b ∈ S.baseClosureAdjoinRoot) (hA1 : ∀ a b, ‖A a b‖ ≤ 1), (∀ a b, a < b → A a b = 0) →
      (∀ a, ‖A a a - 1‖ < 1) → (∀ a l, (A * F.M) a l = (σ ⟨F.M a l, F.coeffMatrix_mem a l⟩ : K)) →
      StabilizesSpan (RingHom.id _) J (F.residueMatrix hPK1 A hAK1 hA1))
    (hxw : ∀ a, F.residueFrameVector a ∈ IntermediateField.adjoin (S.intermediateResidueField hPK1) (Set.range W.residueBasis))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin (S.intermediateResidueField hPK1) (Set.range F.residueFrameVector)) (W.residueBasis i)) :
    ∀ i, {y : Desingularization.NonarchimedeanAnalysis.NormResidueField K | ∃ σ ∈ imageFixingIsometrySubgroup S, y = residue (σ ⟨W.w i, W.basis_mem i⟩ : K)}.Finite := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField K) p := Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis.charP_residueField p
  haveI : IsAlgClosed S.perfectResidueField := isAlgClosed_residueSubfield _ hPac
  set Γ := S.residueAlgEquivHom.range
  have hcond : ∀ g ∈ Γ, (∀ y ∈ S.intermediateResidueField hPK1, g y = y) ∧
      (∀ i, g (W.residueBasis i) - W.residueBasis i ∈ Submodule.span S.perfectResidueField (W.residueBasis '' {i' | i' < i})) ∧
      ∃ A : Matrix (Fin F.m) (Fin F.m) (S.intermediateResidueField hPK1), StabilizesSpan (RingHom.id (S.intermediateResidueField hPK1)) J A ∧
        ∀ a, g (F.residueFrameVector a) = ∑ l, A a l • F.residueFrameVector l := by
    rintro g ⟨⟨σ, hσ⟩, rfl⟩
    have hσ' : IsImageFixingIsometry S σ := hσ
    refine ⟨fun y hy => ?_, fun i => W.residueAlgEquiv_residueBasis_sub_mem_span_lower hσ' i, ?_⟩
    · obtain ⟨z, hzK, hz1, hzy⟩ := (S.mem_intermediateResidueField hPK1 y).1 hy
      have hzH : z ∈ S.compositumClosureAdjoinRoot := S.baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot hzK
      have hyz : y = S.residueOf z hzH hz1 := Subtype.ext hzy.symm
      apply Subtype.ext
      change (S.residueAlgEquiv σ (S.isImageFixingIsometry_coe ⟨σ, hσ⟩) y : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = y
      rw [hyz, SimpleRootSetup.residueAlgEquiv_residueOf, SimpleRootSetup.coe_residueOf]
      exact (residue_eq_residue_iff (by rw [hσ'.iso]; exact hz1) hz1).2 (hσ'.kres ⟨z, hzH⟩ hzK hz1)
    · obtain ⟨A, hAK1, hA1, hAl, hAd, hx, hAM⟩ := F.exists_lowerTriangular_matrix hσ
      exact ⟨F.residueMatrix hPK1 A hAK1 hA1, hJs σ hσ' A hAK1 hA1 hAl hAd hAM, F.residueAlgEquiv_residueFrameVector_eq_sum hPK1 hσ' A hAK1 hA1 hx⟩
  have key := hFiniteOrbitsWoundStabilizer S.perfectResidueField S.residueIntermediateField (S.intermediateResidueField hPK1) N F.m j u W.residueBasis F.residueFrameVector J Γ hu hJb hJw
    (S.linearIndependent_residueOf_of_orthogonal W.w W.basis_mem W.norm_basis_le_one W.orth) (S.linearIndependent_residueOf_frameVector hPK1 F) hxw halg hcond
  intro i
  refine ((key i).image (fun y : S.residueIntermediateField => (y : Desingularization.NonarchimedeanAnalysis.NormResidueField K))).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨S.residueAlgEquivHom ⟨σ, hσ⟩ (W.residueBasis i), ⟨_, ⟨⟨σ, hσ⟩, rfl⟩, rfl⟩, ?_⟩
  change (S.residueAlgEquiv σ (S.isImageFixingIsometry_coe ⟨σ, hσ⟩) (W.residueBasis i) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = _
  unfold OrthonormalFlagBasis.residueBasis; rw [SimpleRootSetup.residueAlgEquiv_residueOf]

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
