import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockAction
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ZeroSeparation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev integralClosureSubalgebra (E : Subfield P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r) :
    NontriviallyNormedField E :=
  { (inferInstance : NormedField E) with
    non_trivial := by
      obtain ⟨x, hx, hx2⟩ := honto 2 (by norm_num)
      exact ⟨⟨x, hx⟩, by show 1 < ‖x‖; rw [hx2]; norm_num⟩ }

noncomputable abbrev normalClosureSubalgebra (E : Subfield P) : NormedAlgebra E P :=
  { (inferInstance : Algebra E P) with
    norm_smul_le := fun c x => by
      show ‖(c : P) * x‖ ≤ ‖(c : P)‖ * ‖x‖
      rw [norm_mul] }

open Cardinal in
lemma card_lt_of_finiteDimensional (E : Subfield P) (hE : #E < #(residue P)) (h0 : ℵ₀ < #(residue P))
    (L : IntermediateField E P) [FiniteDimensional E L] : #L < #(residue P) := by
  letI : Module.Free E L := Module.Free.of_divisionRing (K := E) (V := L)
  set b := Module.finBasis E L
  have hinj : Function.Injective fun x : L => List.ofFn (b.equivFun x) := by
    intro x y hxy
    exact b.equivFun.injective (List.ofFn_injective hxy)
  calc #L ≤ #(List E) := Cardinal.mk_le_of_injective hinj
    _ ≤ max ℵ₀ #E := Cardinal.mk_list_le_max _
    _ < #(residue P) := max_lt h0 hE

open Cardinal in
theorem ext_of_equiv [CompleteSpace P] (hUE : HullDynamics.universalExtension.{u}) (hmax : HullDynamics.IsMaximallyComplete P) (E : Subfield P)
    (hEc : IsClosed (E : Set P)) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r)
    (hsmall : #E < #(residue P)) (h0 : ℵ₀ < #(residue P)) (L : IntermediateField E P)
    [FiniteDimensional E L] (g : P ≃ₐ[E] P) :
    ∃ g' : P ≃+* P, (∀ x, ‖g' x‖ = ‖x‖) ∧ ∀ x ∈ L, g' x = g x := by
  have : CompleteSpace E := hEc.completeSpace_coe
  let _ := integralClosureSubalgebra E honto
  let _ := normalClosureSubalgebra E
  have hint : ∀ x ∈ L, _root_.IsIntegral E x := fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := E) (⟨x, hx⟩ : L)).map L.val
  let σ : L.toSubfield →+* P := (g : P →+* P).comp L.toSubfield.subtype
  have hσ : ∀ x : L.toSubfield, ‖σ x‖ = ‖(x : P)‖ := fun x => norm_algHom_apply g (hint x x.2)
  obtain ⟨g', hg', hext⟩ := hUE P hmax L.toSubfield σ hσ (Or.inl ⟨h0, card_lt_of_finiteDimensional E hsmall h0 L⟩)
  exact ⟨g', hg', fun x hx => hext ⟨x, hx⟩⟩

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
