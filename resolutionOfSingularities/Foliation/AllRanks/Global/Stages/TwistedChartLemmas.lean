import Foliation.AllRanks.Global.Stages.EtaleChartTransferOfFibreProduct
import Foliation.AllRanks.Global.Stages.RootChartEtaleBaseChangeProof
import Foliation.AllRanks.Global.Stages.NormalizationInside
import Foliation.AllRanks.Global.Stages.NormalizationRootChartBasics
import Foliation.AllRanks.Global.Stages.BasicOpenPieces
import Foliation.AllRanks.Global.Stages.UnitIdealLocusEtaleChart
import Foliation.AllRanks.Global.Stages.InitialSystemZigzag
import Foliation.AllRanks.Global.Stages.IdealDescentAutomorphisms
import Foliation.AllRanks.Global.Stages.ChartIdealDescentProperties
import Foliation.AllRanks.Global.Stages.FibreEtaleNextStage
import Foliation.AllRanks.Global.Stages.NormalizationFiniteTypeProof
import Foliation.AllRanks.Global.Stages.ZigzagNextAssembly
import Foliation.AllRanks.Global.FieldCriterion.ConjugateChartsUnderAutomorphism

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages

universe u

def EtaleDescendsAlongEtale : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E] (A C D : Subalgebra k E), A.FG → C.FG → A ≤ C →
    IsEtaleOver C D → ∀ (P : Ideal C) (PP : Ideal D), P.IsPrime → PP.IsPrime →
    idealSet PP ∩ (C : Set E) = idealSet P → IsEtaleOverAt A D (idealSet PP) → IsEtaleOverAt A C (idealSet P)

def TensorPrimeLiesOnTwistComponent : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E], IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (B N C : Subalgebra k E), (∀ a : K, (a : E) ∈ fracE B) → B ≤ N → IsEtaleOver B C →
  ∀ (P : Ideal N) (Q : Ideal C), P.IsPrime → Q.IsPrime → idealSet P ∩ (B : Set E) = idealSet Q ∩ (B : Set E) →
  ∃ ρ : E ≃ₐ[K] E, (∀ b ∈ B, ρ b = b) ∧
    ∃ PP : Ideal (normE (Algebra.adjoin k ((N : Set E) ∪ autImage K ρ C))), PP.IsPrime ∧
      idealSet PP ∩ (N : Set E) = idealSet P ∧ idealSet PP ∩ (autImage K ρ C : Set E) = ρ '' idealSet Q

section Help

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem mem_autImage_iff_symm_mem (α : E ≃ₐ[K] E) (C : Subalgebra k E) (x : E) : x ∈ autImage K α C ↔ α.symm x ∈ C := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show α.symm (α y) ∈ C
    rw [α.symm_apply_apply]; exact hy
  · intro hx
    exact ⟨α.symm x, hx, α.apply_symm_apply x⟩

theorem autImage_eq_self_of_forall_apply_eq (α : E ≃ₐ[K] E) {B : Subalgebra k E} (h : ∀ b ∈ B, α b = b) : autImage K α B = B := by
  ext x
  rw [mem_autImage_iff_symm_mem]
  constructor
  · intro hx
    have := h _ hx
    rw [α.apply_symm_apply] at this
    rw [this]; exact hx
  · intro hx
    have e := h x hx
    have : α.symm x = x := by
      rw [AlgEquiv.symm_apply_eq]; exact e.symm
    rw [this]; exact hx

theorem isIntegral_autImage (α : E ≃ₐ[K] E) {C : Subalgebra k E} {y : E} (h : IsIntegral C y) :
    IsIntegral (autImage K α C) (α y) :=
  IsIntegral.map_of_comp_eq (FieldCriterion.autImageHom K α C).toRingHom (α : E ≃+* E).toRingHom (by ext x; rfl) h

theorem autImage_symm_autImage (α : E ≃ₐ[K] E) (C : Subalgebra k E) : autImage K α.symm (autImage K α C) = C := by
  ext x
  rw [mem_autImage_iff_symm_mem, mem_autImage_iff_symm_mem, AlgEquiv.symm_symm, α.symm_apply_apply]

theorem autImage_normE (α : E ≃ₐ[K] E) (C : Subalgebra k E) : autImage K α (normE C) = normE (autImage K α C) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyi, hya⟩, rfl⟩
    refine ⟨isIntegral_autImage K α hyi, ?_⟩
    show α y ∈ IntermediateField.adjoin k ((autImage K α C : Subalgebra k E) : Set E)
    rw [FieldCriterion.mem_adjoin_autImage_iff]
    show α.symm (α y) ∈ _
    rw [α.symm_apply_apply]; exact hya
  · rintro ⟨hxi, hxa⟩
    rw [mem_autImage_iff_symm_mem]
    have h1 := isIntegral_autImage K α.symm hxi
    rw [autImage_symm_autImage] at h1
    exact ⟨h1, (FieldCriterion.mem_adjoin_autImage_iff K α C x).1 hxa⟩

theorem autImage_adjoin_union (α : E ≃ₐ[K] E) (X Y : Subalgebra k E) :
    autImage K α (Algebra.adjoin k ((X : Set E) ∪ Y)) = Algebra.adjoin k ((autImage K α X : Set E) ∪ autImage K α Y) := by
  unfold autImage
  rw [AlgHom.map_adjoin, Set.image_union, Subalgebra.coe_map, Subalgebra.coe_map]

theorem mem_normE_of_isIntegral (C : Subalgebra k E) {x : E} (hx : x ∈ IntermediateField.adjoin k (C : Set E))
    (hi : IsIntegral (normE C) x) : x ∈ normE C :=
  ⟨EtaleBaseChange.isIntegral_trans_of_subalgebra (R := C) (normE C) (fun _ ht => ht.1) hi, hx⟩

end Help

end Foliation.AllRanks.Global.Stages
