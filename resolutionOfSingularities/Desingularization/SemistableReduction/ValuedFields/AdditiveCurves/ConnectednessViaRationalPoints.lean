import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BaseConnectedness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ConnectednessViaDenseRange
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

theorem primeSpectrum_nonempty_of_amalgamation (hAm : amalgamation.{u}) : (specPair C N N').Nonempty := by
  obtain ⟨S, _, _, _, _, f₁, f₂, h₁, h₂, hc⟩ := hAm C N N' (algebraMap C N) (algebraMap C N')
    (fun c => ⟨norm_algebraMap' N c, norm_algebraMap' N' c⟩)
  exact ⟨_, mem_of_ringHom (liftRingHom f₁ f₂ hc) fun a b => by
    rw [liftRingHom_tmul, norm_mul, h₁, h₂]⟩

noncomputable instance instNormedAlgebraIntermediateField (F : IntermediateField C N) : NormedAlgebra C F :=
  { (inferInstance : Algebra C F) with
    norm_smul_le := fun c x => by
      show ‖((c • x : F) : N)‖ ≤ ‖c‖ * ‖(x : N)‖
      rw [IntermediateField.coe_smul, norm_smul] }

theorem isConnected_of_rational_dense [IsAlgClosed C] (hAm : amalgamation.{u}) (a : N) (ha : Transcendental C a)
    (hd : ∀ n : N, ∀ ε : ℝ, 0 < ε → ∃ m ∈ IntermediateField.adjoin C {a}, ‖n - m‖ < ε) :
    _root_.IsConnected (specPair C N N') := by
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
    rw [IntermediateField.coe_div, hval, hval]; exact e
  have h0 := isConnected_base (N' := N') ha₀ hN (primeSpectrum_nonempty_of_amalgamation hAm)
  exact isConnected_of_dense hAm F.val (fun x => rfl) (fun l ε hε => by
    obtain ⟨m, hm, h⟩ := hd l ε hε
    exact ⟨⟨m, hm⟩, h⟩) h0

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
