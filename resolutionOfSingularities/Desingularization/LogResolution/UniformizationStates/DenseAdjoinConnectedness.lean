import Desingularization.LogResolution.UniformizationStates.TranscendentalConnectedness
import Desingularization.LogResolution.UniformizationStates.DenseSubfieldConnectedness
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

theorem tensorSpectrum_nonempty_of_amalgamationProperty (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) : (tensorSpectrum C N N').Nonempty := by
  obtain ⟨S, _, _, _, _, f₁, f₂, h₁, h₂, hc⟩ := hAm C N N' (algebraMap C N) (algebraMap C N')
    (fun c => ⟨norm_algebraMap' N c, norm_algebraMap' N' c⟩)
  refine ⟨_, mem_tensorSpectrum_of_ringHom (tensorProductLift f₁ f₂ hc) ?_⟩
  intro a b
  rw [tensorProductLift_tmul, norm_mul, h₁, h₂]

noncomputable instance instNormedAlgebraIntermediateField (F : IntermediateField C N) : NormedAlgebra C F :=
  { (inferInstance : Algebra C F) with
    norm_smul_le := fun c x => by
      show ‖((c • x : F) : N)‖ ≤ ‖c‖ * ‖(x : N)‖
      rw [IntermediateField.coe_smul, norm_smul] }

theorem isConnected_tensorSpectrum_of_dense_adjoin [IsAlgClosed C] (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (a : N) (ha : Transcendental C a)
    (hd : ∀ n : N, ∀ ε : ℝ, 0 < ε → ∃ m ∈ IntermediateField.adjoin C {a}, ‖n - m‖ < ε) :
    IsConnected (tensorSpectrum C N N') := by
  set F := IntermediateField.adjoin C {a}
  let a₀ : F := IntermediateField.AdjoinSimple.gen C a
  have hval : ∀ P : C[X], ((aeval a₀ P : F) : N) = aeval a P := fun P =>
    (Polynomial.aeval_algHom_apply F.val a₀ P).symm
  have ha₀ : Transcendental C a₀ := by
    intro h
    apply ha
    obtain ⟨P, hP, e⟩ := h
    exact ⟨P, hP, by rw [← hval, e]; rfl⟩
  have hN : ∀ n : F, ∃ P Q : C[X], n = aeval a₀ P / aeval a₀ Q := by
    intro n
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_simple_iff C (n : N)).mp n.2
    refine ⟨P, Q, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, hval, hval]
    exact e
  have h0 := isConnected_tensorSpectrum_of_transcendental (N' := N') ha₀ hN (tensorSpectrum_nonempty_of_amalgamationProperty hAm)
  refine isConnected_tensorSpectrum_of_dense hAm F.val (fun x => rfl) ?_ h0
  intro l ε hε
  obtain ⟨m, hm, h⟩ := hd l ε hε
  exact ⟨⟨m, hm⟩, h⟩

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
