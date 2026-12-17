import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace StrictTransformClosure

theorem mem_closure_preimage_of_notMem_center {X X' : Scheme.{u}} {f : X' ⟶ X} {C : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C) (S : Set X) (w : X')
    (hw : f.base w ∉ C.support) (hS : f.base w ∈ closure S) : w ∈ closure (f.base ⁻¹' S) := by
  let V : X.Opens := C.support.compl
  have : IsIso (f ∣_ V) := Desingularization.Blowup.blowupIsIsoOffCenter X X' f C h
  let g := (f ⁻¹ᵁ V).ι
  have hcomp : g ≫ f = (f ∣_ V) ≫ V.ι := (morphismRestrict_ι f V).symm
  have hoi : IsOpenImmersion (g ≫ f) := by rw [hcomp]; infer_instance
  let u : (f ⁻¹ᵁ V).toScheme := ⟨w, hw⟩
  rw [mem_closure_iff] at hS ⊢
  intro N hN hwN
  have hopen : IsOpen ((g ≫ f).base '' (g.base ⁻¹' N)) :=
    (g ≫ f).isOpenEmbedding.isOpenMap _ (hN.preimage g.continuous)
  obtain ⟨x, ⟨y, hy, rfl⟩, hxS⟩ := hS _ hopen ⟨u, hwN, rfl⟩
  exact ⟨g.base y, hy, hxS⟩

theorem mem_closure_preimage_of_isReachable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : BlowupSequenceState X ι) (h : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t) (S : Set X) :
    ∀ w : t.W, t.π.base w ∉ Z → t.π.base w ∈ closure S → w ∈ closure (t.π.base ⁻¹' S) := by
  induction h with
  | refl => exact fun w _ hS => hS
  | @tail s t _ hst ih =>
    obtain ⟨C, f, hf, -, hC, hπ, -, -⟩ := hst
    intro w hw hS
    rw [hπ] at hw hS ⊢
    have hw' : s.π.base (f.base w) ∉ Z := hw
    have hfw : f.base w ∉ C.support := fun hc => hw' (hC hc)
    exact mem_closure_preimage_of_notMem_center hf (s.π.base ⁻¹' S) w hfw (ih (f.base w) hw' hS)

end StrictTransformClosure

theorem strictTransformComp : StrictTransformComp.{u} := by
  intro k _ X W p π Z Z' _ hZ' ι M Ex t h P
  unfold strictTransformReduced
  congr 1
  apply TopologicalSpace.Closeds.ext
  show closure ((t.π ≫ π).base ⁻¹' ((P.support : Set X) \ Z)) =
    closure (t.π.base ⁻¹' (((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure (π.base ⁻¹' ((P.support : Set X) \ Z)), isClosed_closure⟩).support : Set W) \ Z'))
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  show closure ((t.π ≫ π).base ⁻¹' ((P.support : Set X) \ Z)) =
    closure (t.π.base ⁻¹' (closure (π.base ⁻¹' ((P.support : Set X) \ Z)) \ Z'))
  apply subset_antisymm
  · apply closure_mono
    intro w hw
    have hw' : π.base (t.π.base w) ∈ (P.support : Set X) \ Z := hw
    exact ⟨subset_closure hw', fun hc => hw'.2 (hZ' hc)⟩
  · apply closure_minimal _ isClosed_closure
    intro w hw
    exact StrictTransformClosure.mem_closure_preimage_of_isReachable (π ≫ p) Z' M Ex t h _ w hw.2 hw.1

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
