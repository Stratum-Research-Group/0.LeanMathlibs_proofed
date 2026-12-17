import Desingularization.SemistableReduction.LevelSubgroups.FiberNormGaloisInvariance
import Desingularization.SemistableReduction.LevelSubgroups.SeparabilityOfFiberValues
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev nontriviallyNormedFieldSubfield (E : Subfield P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r) :
    NontriviallyNormedField E :=
  { (inferInstance : NormedField E) with
    non_trivial := by
      obtain ⟨x, hx, hx2⟩ := honto 2 (by norm_num)
      exact ⟨⟨x, hx⟩, by show 1 < ‖x‖; rw [hx2]; norm_num⟩ }

noncomputable abbrev normedAlgebraSubfield (E : Subfield P) : NormedAlgebra E P :=
  { (inferInstance : Algebra E P) with
    norm_smul_le := fun c x => by
      show ‖(c : P) * x‖ ≤ ‖(c : P)‖ * ‖x‖
      rw [norm_mul] }

open Cardinal in
lemma cardinal_mk_lt_residueField_of_finiteDimensional (E : Subfield P) (hE : #E < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (L : IntermediateField E P) [FiniteDimensional E L] : #L < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
  letI : Algebra E L := L.algebra
  letI : Module.Free E L := Module.Free.of_divisionRing (K := E) (V := L)
  set b := Module.finBasis E L
  have hinj : Function.Injective fun x : L => List.ofFn (b.equivFun x) := by
    intro x y hxy
    exact b.equivFun.injective (List.ofFn_injective hxy)
  calc #L ≤ #(List E) := Cardinal.mk_le_of_injective hinj
    _ ≤ max ℵ₀ #E := Cardinal.mk_list_le_max _
    _ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := max_lt h0 hE

open Cardinal in
theorem exists_isometry_extending_algEquiv [CompleteSpace P] (hUE : UniversalPolydiscs.IsometryExtends.{u}) (hmax : UniversalPolydiscs.IsMaximalValuedField P) (E : Subfield P)
    (hEc : IsClosed (E : Set P)) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ E, ‖x‖ = r)
    (hsmall : #E < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (L : IntermediateField E P)
    [FiniteDimensional E L] (g : P ≃ₐ[E] P) :
    ∃ g' : P ≃+* P, (∀ x, ‖g' x‖ = ‖x‖) ∧ ∀ x ∈ L, g' x = g x := by
  have : CompleteSpace E := hEc.completeSpace_coe
  let _ := nontriviallyNormedFieldSubfield E honto
  let _ := normedAlgebraSubfield E
  have hint : ∀ x ∈ L, IsIntegral E x := fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := E) (⟨x, hx⟩ : L)).map L.val
  let σ : L.toSubfield →+* P := (g : P →+* P).comp L.toSubfield.subtype
  have hσ : ∀ x : L.toSubfield, ‖σ x‖ = ‖(x : P)‖ := fun x => norm_algEquiv_apply_of_isIntegral g (hint x x.2)
  obtain ⟨g', hg', hext⟩ := hUE P hmax L.toSubfield σ hσ (Or.inl ⟨h0, cardinal_mk_lt_residueField_of_finiteDimensional E hsmall h0 L⟩)
  exact ⟨g', hg', fun x hx => hext ⟨x, hx⟩⟩

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
