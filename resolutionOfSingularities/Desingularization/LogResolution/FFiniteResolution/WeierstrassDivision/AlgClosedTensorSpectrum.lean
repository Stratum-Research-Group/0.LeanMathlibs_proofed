import Desingularization.LogResolution.UniformizationStates.DiagonalClopenNeighborhood
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.RestrictedSystems
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.TensorSpectrumConnected
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SeparableDiagonalLift
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.PBasisDegree.ClopenDiagonalNeighborhood
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen Desingularization.NonarchimedeanAnalysis.LinearDisjointness

def IsConnectedTensorSpectrumAlgClosedNontrivial (p : ℕ) : Prop :=
  ∀ (K M : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K p]
    [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [NormedAlgebra K M],
    (∃ c : K, 1 < ‖c‖) → IsConnected (tensorSpectrum K M M)

def ClopenNbhdDiagonalFiniteNontrivialBase (p : ℕ) : Prop :=
  ∀ (C N : Type u) [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [NormedAlgebra C N] [CharP C p]
    (U : Set (N ⊗[C] N → ℝ)), (∃ c : C, 1 < ‖c‖) →
    IsClopen ((↑) ⁻¹' U : Set (tensorSpectrum C N N)) →
    (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ U →
    ∃ s : Finset N, (∀ a ∈ s, IsSeparable C a) ∧
      ∀ x ∈ tensorSpectrum C N N, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U

theorem completeSpace_isAlgClosed_charP_topologicalClosure {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
    [NormedField Nh] [IsUltrametricDist Nh] [CompleteSpace Nh] [IsAlgClosed Nh]
    (p : ℕ) [Fact p.Prime] [CharP C p] (j : N →+* Nh) (hj : ∀ x, ‖j x‖ = ‖x‖) (hnt : ∃ c : C, 1 < ‖c‖) :
    CompleteSpace (topologicalClosureAlgebraicClosure (C := C) j) ∧ IsAlgClosed (topologicalClosureAlgebraicClosure (C := C) j) ∧ CharP (topologicalClosureAlgebraicClosure (C := C) j) p ∧
      ∃ c : topologicalClosureAlgebraicClosure (C := C) j, 1 < ‖c‖ := by
  let _ := algebraOfEmbedding (C := C) j
  have hCN : CharP Nh p := charP_of_injective_algebraMap (algebraMap C Nh).injective p
  have hnorm : ∀ c : C, ‖j (algebraMap C N c)‖ = ‖c‖ := fun c => by rw [hj, norm_algebraMap']
  have hcl : IsClosed ((topologicalClosureAlgebraicClosure (C := C) j : Subfield Nh) : Set Nh) :=
    Subfield.isClosed_topologicalClosure _
  have hcpl : CompleteSpace (topologicalClosureAlgebraicClosure (C := C) j) := hcl.completeSpace_coe
  obtain ⟨c, hc⟩ := hnt
  let t : topologicalClosureAlgebraicClosure (C := C) j := ⟨_, algebraMap_mem_topologicalClosureAlgebraicClosure j c⟩
  have ht : 1 < ‖t‖ := by
    show 1 < ‖j (algebraMap C N c)‖
    rw [hnorm]; exact hc
  refine ⟨hcpl, ?_, inferInstance, t, ht⟩
  letI : NontriviallyNormedField (topologicalClosureAlgebraicClosure (C := C) j) :=
    NontriviallyNormedField.ofNormNeOne ⟨t, by rintro h; rw [h, norm_zero] at ht; linarith, ht.ne'⟩
  letI : Algebra (relativeAlgebraicClosure (C := C) j) (topologicalClosureAlgebraicClosure (C := C) j) :=
    (Subfield.inclusion (relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure (C := C) j)).toAlgebra
  have hL0 : IsAlgClosed (relativeAlgebraicClosure (C := C) j) :=
    (inferInstance : IsAlgClosure C (algebraicClosure C Nh)).isAlgClosed
  have hdense : DenseRange (algebraMap (relativeAlgebraicClosure (C := C) j) (topologicalClosureAlgebraicClosure (C := C) j)) := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    rw [Set.mem_preimage]
    have hy : (y : Nh) ∈ closure (relativeAlgebraicClosure (C := C) j : Set Nh) := y.2
    convert hy using 2
    · ext z
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.2
      · intro hz
        exact ⟨⟨z, relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure j hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  exact Desingularization.NonarchimedeanAnalysis.LinearDisjointness.isAlgClosed_of_denseRange p hdense

theorem clopenNbhdDiagonalFiniteNontrivialBase_of_amalgamationProperty {p : ℕ} [Fact p.Prime] (hCA : IsConnectedTensorSpectrumAlgClosedNontrivial.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) : ClopenNbhdDiagonalFiniteNontrivialBase.{u} p := by
  intro C N _ _ _ _ _ _ _ _ U hnt hU hx0
  obtain ⟨Nh, _, _, _, _, j, hj⟩ := hAmb N
  obtain ⟨hcpl, hac, hchr, hntC⟩ := completeSpace_isAlgClosed_charP_topologicalClosure (C := C) p j hj hnt
  have hconn : IsConnected (tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh) := hCA (topologicalClosureAlgebraicClosure (C := C) j) Nh hntC
  have himg : separableDiagonalLocus C N = (fun y z => y (tensorProductMap j z)) '' tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := SeparableDiagonalLift.exists_tensorSpectrum_lift_of_mem_separableDiagonalLocus p hAmb hAm hnt j hj x hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact comp_tensorProductMap_mem_separableDiagonalLocus j hj y hy
  have hpc : IsPreconnected (separableDiagonalLocus C N) := by
    rw [himg]
    exact (hconn.image _ (continuous_comp_tensorProductMap j).continuousOn).isPreconnected
  have hx0M : (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ separableDiagonalLocus C N :=
    ⟨TensorSpectrumConnected.norm_lmul_mem_tensorSpectrum, fun a _ => by simp⟩
  exact exists_finset_isSeparable_of_isClopen U hU _ hx0M hx0 hpc

theorem clopenNbhdDiagonalFiniteNontrivialBase_of_isConnected {p : ℕ} [Fact p.Prime] (hCA : IsConnectedTensorSpectrumAlgClosedNontrivial.{u} p) : ClopenNbhdDiagonalFiniteNontrivialBase.{u} p :=
  clopenNbhdDiagonalFiniteNontrivialBase_of_amalgamationProperty hCA existsIsometricCompleteAlgClosed amalgamationProperty

end Desingularization.LogResolution.PBasisDegree.ClopenDiagonalNeighborhood
