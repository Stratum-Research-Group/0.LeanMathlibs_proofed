import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.Domination.PrincipalModelRegularOffIdeal
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace StalkSpecialization
open Domination
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_principal_model_regular_iff_off_ideal [Desingularization.PerfectBaseField k] (hRO : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k) (hRI : Desingularization.SemistableReduction.SchemeModels.StalkRegularIntegrallyClosedIff k) (hRN : Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular k) (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k)
    (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hIO : Desingularization.SemistableReduction.SchemeModels.NotMemSupportOfOneMemIdeal k)
    (hPS : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k) (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hIM : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k) {X₀ : Scheme.{u}} [IsIntegral X₀]
    (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) :
    ∃ (U : X₀.Opens) (S : Scheme.{u}) (_ : IsIntegral S) (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (f : S ⟶ X₀) (I' : S.IdealSheafData),
      (U : Set X₀).Nonempty ∧ (∀ x : X₀, x ∈ U ↔ IsRegularLocalRing (X₀.presheaf.stalk x)) ∧
      IsProper f ∧ IsIso (f ∣_ U) ∧ (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks (M.idealOfIdealSheaf I') ∧
      (∀ x, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (M.idealOfIdealSheaf I') (M.stalkSubalgebra x)) ∧ (∀ x, (1 : K) ∈ M.idealOfIdealSheaf I' (M.stalkSubalgebra x) → IsRegularLocalRing (M.stalkSubalgebra x)) ∧
      (∀ x, f.base x ∈ U ↔ (1 : K) ∈ M.idealOfIdealSheaf I' (M.stalkSubalgebra x)) := by
  obtain ⟨U, -, -, -, -, -, hUne, hUreg, -⟩ :=
    exists_principal_model_regular_off_ideal hRO hRI hRN hBM hNM hCC hPL hDU hIO hPS hVM hIM M₀
  obtain ⟨I, hsupp⟩ : ∃ I : X₀.IdealSheafData, ∀ x : X₀, x ∈ I.support ↔ x ∉ U :=
    ⟨Scheme.IdealSheafData.vanishingIdeal ⟨(U : Set X₀)ᶜ, U.isOpen.isClosed_compl⟩, fun _ => Iff.rfl⟩
  have hI : I ≠ ⊥ := by
    rintro rfl
    obtain ⟨x, hx⟩ := hUne
    have hx' : x ∈ (⊥ : X₀.IdealSheafData).support := by
      rw [Scheme.IdealSheafData.support_bot]; trivial
    exact (hsupp x).1 hx' hx
  have hV : ∀ x ∈ U, (1 : K) ∈ M₀.idealOfIdealSheaf I (M₀.stalkSubalgebra x) ∧
      IsIntegrallyClosed (M₀.stalkSubalgebra x) := fun x hx =>
    ⟨one_mem_idealOfIdealSheaf_of_not_mem_support M₀ (fun h => (hsupp x).1 h hx),
      hRN K X₀ M₀ x ((hRI K X₀ M₀ x).1.1 ((hUreg x).1 hx))⟩
  obtain ⟨S, hS, M, f, hfp, hfc, hfU, -, hdom, hic, hpr, hagree⟩ :=
    exists_normalizedBlowup_model hBM hNM hCC hPL hDU M₀ I hI U hV
  obtain ⟨I', hI'ne, hI'⟩ := hPS K X₀ S M₀ M f I hI hfc
  have back : ∀ x, (1 : K) ∈ M.idealOfIdealSheaf I' (M.stalkSubalgebra x) → f.base x ∈ U := by
    intro x h
    rw [hI'] at h
    have h1 := one_mem_idealOfIdealSheaf_of_one_mem_pullback M₀ hDU hPL M I (hdom x) h
    by_contra hx
    exact hIO K X₀ M₀ I _ h1 ((hsupp _).2 hx)
  have fwd : ∀ x, f.base x ∈ U → (1 : K) ∈ M.idealOfIdealSheaf I' (M.stalkSubalgebra x) := by
    intro x hx
    rw [hI']
    exact one_mem_pullback_of_one_mem M₀ M (M₀.idealOfIdealSheaf I) (hdom x) (hV _ hx).1
  refine ⟨U, S, hS, M, f, I', hUne, hUreg, hfp, hfU, hic, hIM K S M I' hI'ne (hVM K S M hic), ?_, ?_,
    fun x => ⟨fwd x, back x⟩⟩
  · intro x
    obtain ⟨g, hg⟩ := hpr x
    exact ⟨g, (hI' x).trans hg⟩
  · intro x h
    have hx := back x h
    rw [hagree x (hV _ hx).1 (hV _ hx).2]
    exact (hRI K X₀ M₀ (f.base x)).1.1 ((hUreg _).1 hx)

end StalkSpecialization
end Desingularization.SemistableReduction.SchemeModels
