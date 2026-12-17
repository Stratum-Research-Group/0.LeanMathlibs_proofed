import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.Domination.NormalizedBlowupModels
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
namespace Domination
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_principal_model_regular_off_ideal [Desingularization.PerfectBaseField k] (hRO : Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen k) (hRI : Desingularization.SemistableReduction.SchemeModels.StalkRegularIntegrallyClosedIff k) (hRN : Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular k) (hBM : Desingularization.SemistableReduction.SchemeModels.ExistsBlowupModelIsoOffCenter k)
    (hNM : Desingularization.SemistableReduction.SchemeModels.ExistsNormalizationModelIsoOverNormalLocus k) (hCC : Desingularization.SemistableReduction.SchemeModels.CompatibilityClosedUnderComp k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hIO : Desingularization.SemistableReduction.SchemeModels.NotMemSupportOfOneMemIdeal k)
    (hPS : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k) (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hIM : Desingularization.SemistableReduction.SchemeModels.IdealOfIdealSheafCoherent k) {X₀ : Scheme.{u}} [IsIntegral X₀]
    (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) :
    ∃ (U : X₀.Opens) (S : Scheme.{u}) (_ : IsIntegral S) (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (f : S ⟶ X₀) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
      (U : Set X₀).Nonempty ∧ (∀ x : X₀, x ∈ U ↔ IsRegularLocalRing (X₀.presheaf.stalk x)) ∧
      IsProper f ∧ IsIso (f ∣_ U) ∧ (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks π ∧
      (∀ x, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt π (M.stalkSubalgebra x)) ∧ (∀ x, (1 : K) ∈ π (M.stalkSubalgebra x) → IsRegularLocalRing (M.stalkSubalgebra x)) ∧
      (∀ x, f.base x ∈ U → (1 : K) ∈ π (M.stalkSubalgebra x)) := by
  classical
  
  let U : X₀.Opens := ⟨{x : X₀ | IsRegularLocalRing (X₀.presheaf.stalk x)}, hRO K X₀ M₀⟩
  have hmemU : ∀ x : X₀, x ∈ U ↔ IsRegularLocalRing (X₀.presheaf.stalk x) := fun x => Iff.rfl
  
  let Z : Closeds X₀ := ⟨(U : Set X₀)ᶜ, U.isOpen.isClosed_compl⟩
  let I : X₀.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hsupp : ∀ x : X₀, x ∈ I.support ↔ x ∉ U := by
    intro x
    change x ∈ (I.support : Set X₀) ↔ _
    simp [I, Z]
  
  have hgen : genericPoint X₀ ∈ U := by
    change IsRegularLocalRing (X₀.functionField)
    infer_instance
  have hUne : (U : Set X₀).Nonempty := ⟨_, hgen⟩
  have hI : I ≠ ⊥ := by
    intro h
    have : genericPoint X₀ ∈ I.support := by
      rw [h, Scheme.IdealSheafData.support_bot]; trivial
    exact ((hsupp _).1 this) hgen
  
  have hreg_ic : ∀ x : X₀, x ∈ U → IsIntegrallyClosed (M₀.stalkSubalgebra x) := by
    intro x hx
    have hr : IsRegularLocalRing (X₀.presheaf.stalk x) := hx
    exact hRN K X₀ M₀ x (((hRI K X₀ M₀ x).1).1 hr)
  have hone : ∀ x : X₀, x ∈ U → (1 : K) ∈ M₀.idealOfIdealSheaf I (M₀.stalkSubalgebra x) := by
    intro x hx
    exact one_mem_idealOfIdealSheaf_of_not_mem_support M₀ (fun h => (hsupp x).1 h hx)
  obtain ⟨S, hS, M, f, hprop, hcomp, hiso, -, hdom, hic, hprin, heq⟩ :=
    exists_normalizedBlowup_model hBM hNM hCC hPL hDU M₀ I hI U (fun x hx => ⟨hone x hx, hreg_ic x hx⟩)
  
  obtain ⟨I', hI'ne, hI'eq⟩ := hPS K X₀ S M₀ M f I hI hcomp
  have hnorm : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks :=
    hVM K S M hic
  refine ⟨U, S, hS, M, f, M.idealOfIdealSheaf I', hUne, hmemU, hprop, hiso, hic,
    hIM K S M I' hI'ne hnorm, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨g, hg⟩ := hprin x
    exact ⟨g, (hI'eq x).trans hg⟩
  · intro x hx
    rw [hI'eq x] at hx
    have h1 : (1 : K) ∈ M₀.idealOfIdealSheaf I (M₀.stalkSubalgebra (f.base x)) :=
      one_mem_idealOfIdealSheaf_of_one_mem_pullback M₀ hDU hPL M I (hdom x) hx
    have hfx : f.base x ∈ U := by
      by_contra hn
      exact hIO K X₀ M₀ I (f.base x) h1 ((hsupp _).2 hn)
    have hst : M.stalkSubalgebra x = M₀.stalkSubalgebra (f.base x) := heq x h1 (hreg_ic _ hfx)
    have hr : IsRegularLocalRing (X₀.presheaf.stalk (f.base x)) := hfx
    rw [hst]
    exact ((hRI K X₀ M₀ (f.base x)).1).1 hr
  · intro x hx
    rw [hI'eq x]
    exact one_mem_pullback_of_one_mem M₀ M _ (hdom x) (hone _ hx)

end Domination
end Desingularization.SemistableReduction.SchemeModels
