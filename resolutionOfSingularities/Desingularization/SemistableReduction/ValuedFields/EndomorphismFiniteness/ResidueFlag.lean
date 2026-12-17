import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.Transformation
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ResidueBasis
open Polynomial
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismFiniteness
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

def restrictionOfResidue : Prop :=
  ∀ {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (S : IntermediateFieldData K) (F : ReductionData S)
    (hPK1 : S.P ≤ S.invariantField) {N : ℕ} (W : Flag S N) {i : ℕ} (τ : Fin i → K),
    (∀ y ∈ S.L, IsAlgebraic (S.compositum ⊔ Subfield.closure (Set.range τ) : Subfield K) y) →
    ∀ (K' : Subfield K), S.invariantField ≤ K' → ∀ (ybar : Fin i → residue K), AlgebraicIndependent (residueSet K') ybar →
    (∀ l, ybar l ∈ Algebra.adjoin (residueSet K') (Set.range fun a => Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.point a))) → ∀ (i0 : Fin N),
    IsAlgebraic (IntermediateField.adjoin (S.residueField hPK1) (Set.range F.residuePoint)) (W.weightBound i0)

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem flag_family (hB : BestApproximation.{u}) (S : IntermediateFieldData K) (hP : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete S.P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r) {ι : Type} [Fintype ι] (v : ι → K)
    (hv : ∀ k, v k ∈ Submodule.span S.P (S.L : Set K)) :
    ∃ (N : ℕ) (W : Flag S N), ∀ k, v k ∈ Submodule.span S.P (Set.range W.w) := by
  classical
  obtain ⟨N, W, hW⟩ := exists_flag hB S hP honto (v ∘ (Fintype.equivFin ι).symm) (fun k => hv _)
  refine ⟨N, W, fun k => ?_⟩
  have h := hW (Fintype.equivFin ι k)
  simpa using h

theorem flag_forall (hB : BestApproximation.{u}) (S : IntermediateFieldData K) (F : ReductionData S) (hPK1 : S.P ≤ S.invariantField)
    (hP : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete S.P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r) {y : K}
    (hy : y ∈ Submodule.span S.P (S.L : Set K)) :
    ∃ (N : ℕ) (W : Flag S N), y ∈ Submodule.span S.P (Set.range W.w) ∧
      ∀ a, F.residuePoint a ∈ IntermediateField.adjoin (S.residueField hPK1) (Set.range W.weightBound) := by
  classical
  choose D n d hnd hx using fun a => exists_generator_repr S F honto a
  let v : Unit ⊕ (Σ a : Fin F.m, Fin (D a) ⊕ Fin (D a)) → K := fun k =>
    match k with
    | Sum.inl _ => y
    | Sum.inr ⟨a, Sum.inl j⟩ => n a j
    | Sum.inr ⟨a, Sum.inr j⟩ => d a j
  obtain ⟨N, W, hW⟩ := flag_family hB S hP honto v (fun k => by
    rcases k with _ | ⟨a, j | j⟩
    · exact hy
    · exact (hnd a j).1
    · exact (hnd a j).2.1)
  refine ⟨N, W, hW (Sum.inl ()), fun a => ?_⟩
  exact W.mem_of_le hPK1 F a (n a) (d a) (fun j => hW (Sum.inr ⟨a, Sum.inl j⟩))
    (fun j => hW (Sum.inr ⟨a, Sum.inr j⟩)) (fun j => (hnd a j).2.2.1) (fun j => (hnd a j).2.2.2) (hx a)

theorem endomorphism_finite {p : ℕ} [Fact p.Prime] [CharP K p] (hEndomorphismAlgebra : endomorphismAlgebra.{u} p) (hB : BestApproximation.{u})
    (hH : restrictionOfResidue.{u}) (S : IntermediateFieldData K) (F : ReductionData S) (hPK1 : S.P ≤ S.invariantField) (hPac : IsAlgClosed S.P)
    (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete S.P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S.P, ‖x‖ = r)
    {j : ℕ} (u : Fin j → S.residueField hPK1) (hu : IsPullback p u) (J : Set (MvPolynomial (Fin F.m) (S.residueField hPK1)))
    (hJb : BoundedDegree J) (hJw : IsWound J)
    (hJs : ∀ σ : S.subgroup ≃+* S.subgroup, GaloisData S σ → ∀ (A : Matrix (Fin F.m) (Fin F.m) K)
      (hAK1 : ∀ a b, A a b ∈ S.invariantField) (hA1 : ∀ a b, ‖A a b‖ ≤ 1), (∀ a b, a < b → A a b = 0) →
      (∀ a, ‖A a a - 1‖ < 1) → (∀ a l, (A * F.M) a l = (σ ⟨F.M a l, F.maximalIdeal_mem a l⟩ : K)) →
      Stabilizer (RingHom.id _) J (F.residueMatrix hPK1 A hAK1 hA1))
    {i : ℕ} (τ : Fin i → K)
    (halgL : ∀ y ∈ S.L, IsAlgebraic (S.compositum ⊔ Subfield.closure (Set.range τ) : Subfield K) y)
    (K' : Subfield K) (hK1K' : S.invariantField ≤ K') (ybar : Fin i → residue K) (hV : AlgebraicIndependent (residueSet K') ybar)
    (hVmem : ∀ l, ybar l ∈ Algebra.adjoin (residueSet K') (Set.range fun a => Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.point a)))
    (Γ : Subgroup (S.fieldEquiv ≃+* S.fieldEquiv)) (hgood : ∀ γ ∈ Γ, AdmissibleGroup S γ)
    (hL : ∀ γ ∈ Γ, ∀ y : S.fieldEquiv, (y : K) ∈ S.L → γ y = y)
    (hP : ∀ γ ∈ Γ, ∀ y : S.fieldEquiv, (y : K) ∈ S.P → (γ y : K) ∈ S.P ∧ (y ≠ 0 → ‖(γ y : K) - y‖ < ‖(y : K)‖))
    (y : S.fieldEquiv) (hy1 : ‖(y : K)‖ ≤ 1) (hys : (y : K) ∈ Submodule.span S.P (S.L : Set K)) :
    ∃ T : Finset K, ∀ γ ∈ Γ, ∃ t ∈ T, ‖(γ y : K) - t‖ < 1 := by
  obtain ⟨N, W, hyW, hxw⟩ := flag_forall hB S F hPK1 hsph honto hys
  have hfin := finite_orbit_residue hEndomorphismAlgebra S F hPK1 hPac W j u hu J hJb hJw hJs hxw
    (fun i0 => hH S F hPK1 W τ halgL K' hK1K' ybar hV hVmem i0)
  exact transformation_spec S Γ hgood hL hP y hy1 (W.residue_finite hfin hyW hy1)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismFiniteness
