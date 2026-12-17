import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.ExtensionTowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PartialExtension.PartialExtensions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.PullbackIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.ExtendedSequences
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.exists_mem_support_of_ne_top {Y : Scheme.{u}} (J : Y.IdealSheafData) (h : J ≠ ⊤) :
    ∃ x : Y, x ∈ J.support := by
  by_contra hc
  push Not at hc
  apply h
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext y
  simpa using hc y

variable {G Q : Scheme.{u}} (g : G ⟶ Q) [IsOpenImmersion g] [QuasiCompact g] (σ : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups G)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.isPullbackSeq_extendedSeq (hne : ∀ i < σ.length, σ.center i ≠ ⊤) : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence g σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ) := by
  refine ⟨id, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso g σ, fun i hi => hi, fun i j _ h => h, rfl, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.pullbackIso_hom_fst g σ, ?_, ?_⟩
  · intro i hi
    refine ⟨fun _ => ⟨i, hi, rfl⟩, fun _ => ?_⟩
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.exists_mem_support_of_ne_top _ ?_
    intro htop
    apply hne i hi
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.center_eq_comap g σ i hi, Scheme.IdealSheafData.comap_comp]
    erw [htop]
    exact Scheme.IdealSheafData.comap_top _
  · intro i hi hr
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.blowupMap_comp_pullbackIso g σ i hi hr
  · intro i hi
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.center_eq_comap g σ i hi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.range_snd_subset_of_eq {Y : Scheme.{u}} {f f' : Y ⟶ Q} (h : f = f') :
    Set.range (pullback.snd g f).base ⊆ Set.range (pullback.snd g f').base := by
  subst h
  exact le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.support_subset_range [IsClosedImmersion g] (i : ℕ) (hi : i < (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).length) :
    (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).center i).support : Set ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).schemeAt i)) ⊆
      Set.range (pullback.snd g ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i)).base := by
  have hi' : i < σ.length := hi
  have hsub : Set.range (pullback.snd g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).toBase).base ⊆
      Set.range (pullback.snd g ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i)).base :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.range_snd_subset_of_eq g (f := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).toBase) (f' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ).projectionToBase i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq_structMap g σ i).symm
  have hcl : IsClosed (Set.range (pullback.snd g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).toBase).base) :=
    (pullback.snd g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).toBase).isClosedEmbedding.isClosed_range
  show (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center).support : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).carrier) ⊆ _
  rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.partialExtension g σ i).center_eq hi', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.map_eq_ker, Scheme.Hom.support_ker]
  refine (closure_minimal ?_ hcl).trans hsub
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.extends_along_closed_immersion : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.BlowupSeqExtendsFromClosedOpen.{u} := by
  intro G Q g _ hcl σ hne
  have : IsClosedImmersion g := IsClosedImmersion.of_isPreimmersion g hcl
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.extendedSeq g σ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.isPullbackSeq_extendedSeq g σ hne, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.support_subset_range g σ⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.ExtensionAlongClosedImmersion.ExtendedSequences
