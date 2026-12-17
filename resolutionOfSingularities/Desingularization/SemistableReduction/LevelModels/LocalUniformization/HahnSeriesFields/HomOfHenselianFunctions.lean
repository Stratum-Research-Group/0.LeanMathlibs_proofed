import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselizationElementsAsHenselianFunctions
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

namespace HenselianRepresentable
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def henselianRepresentableSubalgebra (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω) (g : Ω ≃ₐ[k] Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω where
  carrier := {x | ∃ F, ValuationAtlases.IsHenselianFunction (ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g x}
  mul_mem' := by
    rintro x y ⟨F, ⟨a, hF⟩, hFx⟩ ⟨F', ⟨b, hF'⟩, hFy⟩
    exact ⟨_, ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_mul hF hF'⟩, by simp only [map_mul, hFx, hFy]⟩
  add_mem' := by
    rintro x y ⟨F, ⟨a, hF⟩, hFx⟩ ⟨F', ⟨b, hF'⟩, hFy⟩
    exact ⟨_, ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_add hF hF'⟩, by simp only [map_add, hFx, hFy]⟩
  algebraMap_mem' c := ⟨fun π => π (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) A c), ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩, by
    show ((algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) A c : A) : Ω) = g (algebraMap k Ω c.1)
    rw [AlgEquiv.commutes]; rfl⟩

theorem apply_eq_of_isHenselianFunction_of_eq_val [CompleteSpace Ω] [IsAlgClosed Ω] (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω) (hA : ∀ f ∈ A, ‖f‖ ≤ 1)
    (hIC : IsIntegrallyClosed A) (χ : A →+* Ω) (hχ : IsAdmissiblePoint (ShiftedParameters.normLtOneIdeal A) χ) {F F' : (A →+* Ω) → Ω}
    (hF : ValuationAtlases.IsHenselianFunction (ShiftedParameters.normLtOneIdeal A) F) (hF' : ValuationAtlases.IsHenselianFunction (ShiftedParameters.normLtOneIdeal A) F')
    (h : F (A.val : A →+* Ω) = F' (A.val : A →+* Ω)) : F χ = F' χ := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hF'
  have hD := IsHenselianFunction.isHenselianFunctionWithResidue_add ha (IsHenselianFunction.isHenselianFunctionWithResidue_neg hb)
  have := henselianFunctionIdentity_forall_completeAlgClosed henselianFunction_properties A Ω (ShiftedParameters.normLtOneIdeal A) inferInstance hIC (LocalHenselianPoints.normLtOneIdeal_isPrime hA) _ ⟨_, hD⟩
    (A.val : A →+* Ω) (LocalHenselianPoints.isAdmissiblePoint_val hA) Subtype.val_injective (by simp only [h, add_neg_cancel]) χ hχ
  simpa only [← sub_eq_add_neg, sub_eq_zero] using this

end HenselianRepresentable
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianRepresentable

theorem existsHomOfHenselianFunctions {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] : ShiftedParameters.ExistsHomOfHenselianFunctions.{u} k Ω := by
  classical
  intro A hA hIC g Hs hHs χ hχ
  have hle : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Hs ≤ henselianRepresentableSubalgebra A g :=
    Algebra.adjoin_le fun h hh => hHs h hh
  have hrep : ∀ h : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Hs,
      ∃ F, ValuationAtlases.IsHenselianFunction (ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h :=
    fun h => hle h.2
  let Γf : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Hs → Ω :=
    fun h => Classical.choose (hrep h) (χ : A →+* Ω)
  have hHF : ∀ h, ValuationAtlases.IsHenselianFunction (ShiftedParameters.normLtOneIdeal A) (Classical.choose (hrep h)) :=
    fun h => (Classical.choose_spec (hrep h)).1
  have hval : ∀ h, Classical.choose (hrep h) (A.val : A →+* Ω) = g h :=
    fun h => (Classical.choose_spec (hrep h)).2
  have hΓ : ∀ (h : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Hs) (F : (A →+* Ω) → Ω),
      ValuationAtlases.IsHenselianFunction (ShiftedParameters.normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h → F (χ : A →+* Ω) = Γf h :=
    fun h F hF hFh => apply_eq_of_isHenselianFunction_of_eq_val A hA hIC _ hχ hF (hHF h) (hFh.trans (hval h).symm)
  have hconst : ∀ c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω),
      Γf (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) _ c) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω c := by
    intro c
    refine (hΓ _ (fun π => π (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) A c)) ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩ ?_).symm.trans ?_
    · show ((algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) A c : A) : Ω) = g (algebraMap k Ω c.1)
      rw [AlgEquiv.commutes]; rfl
    · show (χ : A →+* Ω) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) A c) = _
      exact χ.commutes c
  let Γ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)] Ω :=
    { toFun := Γf
      map_one' := by simpa using hconst 1
      map_mul' := fun x y => by
        obtain ⟨a, ha⟩ := hHF x
        obtain ⟨b, hb⟩ := hHF y
        refine (hΓ (x * y) _ ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_mul ha hb⟩ ?_).symm
        simp only [Subalgebra.coe_mul, map_mul, hval]
      map_zero' := by simpa using hconst 0
      map_add' := fun x y => by
        obtain ⟨a, ha⟩ := hHF x
        obtain ⟨b, hb⟩ := hHF y
        refine (hΓ (x + y) _ ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_add ha hb⟩ ?_).symm
        simp only [Subalgebra.coe_add, map_add, hval]
      commutes' := hconst }
  exact ⟨Γ, fun h => ⟨hrep h, fun F hF hFh => hΓ h F hF hFh⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
