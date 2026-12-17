import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FlagWeightBound
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace ReductionData
variable {S : IntermediateFieldData K} (F : ReductionData S)

noncomputable def residuePoint (a : Fin F.m) : S.fieldIdeal := S.residueBasis (F.point a) (F.x_mem a) (F.x_one a)

noncomputable def residueMatrix (hPK1 : S.P ≤ S.invariantField) (A : Matrix (Fin F.m) (Fin F.m) K) (hAK1 : ∀ a b, A a b ∈ S.invariantField)
    (hA1 : ∀ a b, ‖A a b‖ ≤ 1) : Matrix (Fin F.m) (Fin F.m) (S.residueField hPK1) :=
  fun a b => ⟨S.residueBasis (A a b) (S.intermediate_le_ambient (hAK1 a b)) (hA1 a b),
    (S.mem_residueField hPK1 _).2 (residue_mem_subring (hAK1 a b) (hA1 a b))⟩

theorem x_eq (hPK1 : S.P ≤ S.invariantField) {σ : S.subgroup ≃+* S.subgroup} (hσ : GaloisData S σ) (A : Matrix (Fin F.m) (Fin F.m) K)
    (hAK1 : ∀ a b, A a b ∈ S.invariantField) (hA1 : ∀ a b, ‖A a b‖ ≤ 1)
    (hx : ∀ a, (σ ⟨F.point a, F.x_mem a⟩ : K) = ∑ b, A a b * F.point b) (a : Fin F.m) :
    S.residueAlgebra σ hσ (F.residuePoint a) = ∑ l, F.residueMatrix hPK1 A hAK1 hA1 a l • F.residuePoint l := by
  apply Subtype.ext
  unfold residuePoint
  rw [IntermediateFieldData.residue_basis, hx a, IntermediateFieldData.coe_sum_of_linearIndependent,
    residue_sum _ _ fun b _ => by rw [norm_mul]; exact mul_le_one₀ (hA1 a b) (norm_nonneg _) (F.x_one b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [IntermediateFieldData.coe_smul_residueField, residue_mul (hA1 a b) (F.x_one b)]
  rfl

end ReductionData

theorem finite_orbit_residue {p : ℕ} [Fact p.Prime] [CharP K p] (hEndomorphismAlgebra : endomorphismAlgebra.{u} p) (S : IntermediateFieldData K)
    (F : ReductionData S) (hPK1 : S.P ≤ S.invariantField) (hPac : IsAlgClosed S.P) {N : ℕ} (W : Flag S N) (j : ℕ)
    (u : Fin j → S.residueField hPK1) (hu : IsPullback p u) (J : Set (MvPolynomial (Fin F.m) (S.residueField hPK1)))
    (hJb : BoundedDegree J) (hJw : IsWound J)
    (hJs : ∀ σ : S.subgroup ≃+* S.subgroup, GaloisData S σ → ∀ (A : Matrix (Fin F.m) (Fin F.m) K)
      (hAK1 : ∀ a b, A a b ∈ S.invariantField) (hA1 : ∀ a b, ‖A a b‖ ≤ 1), (∀ a b, a < b → A a b = 0) →
      (∀ a, ‖A a a - 1‖ < 1) → (∀ a l, (A * F.M) a l = (σ ⟨F.M a l, F.maximalIdeal_mem a l⟩ : K)) →
      Stabilizer (RingHom.id _) J (F.residueMatrix hPK1 A hAK1 hA1))
    (hxw : ∀ a, F.residuePoint a ∈ IntermediateField.adjoin (S.residueField hPK1) (Set.range W.weightBound))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin (S.residueField hPK1) (Set.range F.residuePoint)) (W.weightBound i)) :
    ∀ i, {y : residue K | ∃ σ ∈ galoisSubgroup S, y = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (σ ⟨W.w i, W.w_mem i⟩ : K)}.Finite := by
  haveI : CharP (residue K) p := Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension.charP_residueField p
  haveI : IsAlgClosed S.residueMap := residueField_isAlgClosed _ hPac
  set Γ := S.residueAlgebraHom.range
  have hcond : ∀ g ∈ Γ, (∀ y ∈ S.residueField hPK1, g y = y) ∧
      (∀ i, g (W.weightBound i) - W.weightBound i ∈ Submodule.span S.residueMap (W.weightBound '' {i' | i' < i})) ∧
      ∃ A : Matrix (Fin F.m) (Fin F.m) (S.residueField hPK1), Stabilizer (RingHom.id (S.residueField hPK1)) J A ∧
        ∀ a, g (F.residuePoint a) = ∑ l, A a l • F.residuePoint l := by
    rintro g ⟨⟨σ, hσ⟩, rfl⟩
    have hσ' : GaloisData S σ := hσ
    refine ⟨fun y hy => ?_, fun i => W.w_condition_residue hσ' i, ?_⟩
    · obtain ⟨z, hzK, hz1, hzy⟩ := (S.mem_residueField hPK1 y).1 hy
      have hzH : z ∈ S.subgroup := S.intermediate_le_ambient hzK
      have hyz : y = S.residueBasis z hzH hz1 := Subtype.ext hzy.symm
      apply Subtype.ext
      change (S.residueAlgebra σ (S.gt_of_mem ⟨σ, hσ⟩) y : residue K) = y
      rw [hyz, IntermediateFieldData.residue_basis, IntermediateFieldData.coe_basis]
      exact (residue_eq_residue_iff (by rw [hσ'.iso]; exact hz1) hz1).2 (hσ'.kres ⟨z, hzH⟩ hzK hz1)
    · obtain ⟨A, hAK1, hA1, hAl, hAd, hx, hAM⟩ := F.exists_subring hσ
      exact ⟨F.residueMatrix hPK1 A hAK1 hA1, hJs σ hσ' A hAK1 hA1 hAl hAd hAM, F.x_eq hPK1 hσ' A hAK1 hA1 hx⟩
  have key := hEndomorphismAlgebra S.residueMap S.fieldIdeal (S.residueField hPK1) N F.m j u W.weightBound F.residuePoint J Γ hu hJb hJw
    (S.linearIndependent_w W.w W.w_mem W.w_one W.orth) (S.linearIndependent_x hPK1 F) hxw halg hcond
  intro i
  refine ((key i).image (fun y : S.fieldIdeal => (y : residue K))).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨S.residueAlgebraHom ⟨σ, hσ⟩ (W.weightBound i), ⟨_, ⟨⟨σ, hσ⟩, rfl⟩, rfl⟩, ?_⟩
  change (S.residueAlgebra σ (S.gt_of_mem ⟨σ, hσ⟩) (W.weightBound i) : residue K) = _
  unfold Flag.weightBound
  rw [IntermediateFieldData.residue_basis]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
