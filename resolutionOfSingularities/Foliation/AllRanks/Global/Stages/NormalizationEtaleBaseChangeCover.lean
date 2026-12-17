import Mathlib
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions
import Foliation.AllRanks.Global.Stages.EtaleInclusionSubalgebras

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleBaseChange

open TensorProduct

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 900000 in
theorem isEtaleInclusion_normalizationIn_etaleBaseChange (A A' : Subalgebra k E) (L : IntermediateField k E) (hAL : InvariantIdeals.fractionFieldIn A ≤ L)
    (hAA : A ≤ A') (hEt : IsEtaleInclusion hAA) :
    ∃ h : InvariantIdeals.normalizationIn A L ≤ InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn (InvariantIdeals.normalizationIn A L)), IsEtaleInclusion h := by
  set C := InvariantIdeals.normalizationIn A L with hCdef
  set C' := InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn C) with hC'def
  have f1 : ∀ a ∈ A, a ∈ L := fun a ha => hAL (IntermediateField.subset_adjoin k _ ha)
  have f2 : ∀ c ∈ C, c ∈ L := fun c hc => hc.2
  have f3 : A ≤ C := fun a ha => ⟨isIntegral_algebraMap (x := (⟨a, ha⟩ : A)), f1 a ha⟩
  letI iAA' : Algebra A A' := (Subalgebra.inclusion hAA).toRingHom.toAlgebra
  haveI : Algebra.Etale A A' := hEt
  let iAL : A →+* L :=
    { toFun := fun a => ⟨a.1, f1 a.1 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra A L := iAL.toAlgebra
  haveI : IsScalarTower A A' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra A C := (Subalgebra.inclusion f3).toRingHom.toAlgebra
  let j : C →ₐ[A] L :=
    { toFun := fun c => ⟨c.1, f2 c.1 c.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hj : Function.Injective j := fun a b h => Subtype.ext (congrArg (fun x : L => (x : E)) h)
  have hLinj : Function.Injective (IsScalarTower.toAlgHom A L E) := (algebraMap L E).injective
  have hjint : ∀ c, IsIntegral A (j c) := fun c =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A L E) hLinj).1 c.2.1
  have hjr : ∀ l : L, IsIntegral A l → ∃ c, j c = l := fun l hl =>
    ⟨⟨l.1, ⟨hl.map (IsScalarTower.toAlgHom A L E), l.2⟩⟩, rfl⟩

  have hmuA' : ∀ a ∈ A', a ∈ (tensorMul A A' L E).range := fun a ha =>
    (AlgHom.mem_range _).2 ⟨(⟨a, ha⟩ : A') ⊗ₜ (1 : L), by rw [tensorMul_tmul, _root_.map_one, mul_one]; rfl⟩
  have hmuL : ∀ l : L, (l : E) ∈ (tensorMul A A' L E).range := fun l =>
    (AlgHom.mem_range _).2 ⟨(1 : A') ⊗ₜ l, by rw [tensorMul_tmul, _root_.map_one, one_mul]; rfl⟩
  have hL' : ∀ x ∈ InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn C, x ∈ (tensorMul A A' L E).range := by
    intro x hx
    unfold InvariantIdeals.fractionFieldIn at hx
    rw [← IntermediateField.adjoin_union] at hx
    refine mem_subring_of_mem_adjoin_of_inv_mem (tensorMul A A' L E).range.toSubring (fun c => hmuA' _ (A'.algebraMap_mem c))
      (fun y hy => inv_mem_range_tensorMul A A' L E y hy) _ ?_ x hx
    rintro y (hy | hy)
    · exact hmuA' y hy
    · exact hmuL ⟨y, f2 y hy⟩

  have hsig_tmul : ∀ (c : C) (a : A'), tensorMulOfEmbedding A A' L E C j (c ⊗ₜ a) = (c : E) * (a : E) := fun c a => by
    rw [tensorMulOfEmbedding_tmul]; rfl
  have hCC' : ∀ c ∈ C, c ∈ C' := fun c hc => by
    refine ⟨?_, ?_⟩
    · have : IsIntegral A c := hc.1
      exact this.tower_top
    · exact (le_sup_right : InvariantIdeals.fractionFieldIn C ≤ _) (IntermediateField.subset_adjoin k _ hc)
  have hA'C' : ∀ a ∈ A', a ∈ C' := fun a ha =>
    ⟨isIntegral_algebraMap (x := (⟨a, ha⟩ : A')),
      (le_sup_left : InvariantIdeals.fractionFieldIn A' ≤ _) (IntermediateField.subset_adjoin k _ ha)⟩
  have hD : ∀ x, x ∈ C' ↔ ∃ t, (tensorMulOfEmbedding A A' L E C j).toRingHom t = x := by
    intro x
    constructor
    · rintro ⟨hxi, hxL⟩
      have := mem_range_tensorMulOfEmbedding_of_isIntegral A A' L E C j hj hjint hjr x (hL' x hxL) hxi
      exact (AlgHom.mem_range _).1 this
    · rintro ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simpa using C'.zero_mem
      | tmul c a =>
        show tensorMulOfEmbedding A A' L E C j (c ⊗ₜ a) ∈ C'
        rw [hsig_tmul]
        exact C'.mul_mem (hCC' c c.2) (hA'C' a a.2)
      | add x y hx hy =>
        rw [RingHom.map_add]; exact C'.add_mem hx hy
  have hle : C ≤ C' := hCC'
  obtain ⟨f, hf, hf0, hk⟩ := exists_idempotent_ker_tensorMulOfEmbedding A A' L E C j hj hjint hjr
  refine ⟨hle, isEtaleInclusion_of_surjective_idempotent hle (C ⊗[A] A') (tensorMulOfEmbedding A A' L E C j).toRingHom ?_ hD f hf hf0 hk⟩
  intro c
  show tensorMulOfEmbedding A A' L E C j (algebraMap C (C ⊗[A] A') c) = (c : E)
  rw [Algebra.TensorProduct.algebraMap_apply, hsig_tmul]
  simp

theorem isEtaleOver_normalizationIn_etaleBaseChange_of_isAdmissibleCover (A A' C : Subalgebra k E) (P : Set E) (hPA : P ⊆ A)
    (hC : InvariantIdeals.IsAdmissibleCover A C P) (hAA' : InvariantIdeals.IsEtaleOver A A') :
    InvariantIdeals.IsEtaleOver C (InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn C)) ∧
    InvariantIdeals.IsEtaleAwayFrom A' (InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn C)) P := by
  obtain ⟨_, L, hAL, _, hCeq, hoff⟩ := hC
  obtain ⟨hAA, hEt⟩ := hAA'
  subst hCeq
  obtain ⟨hCC, hEtC⟩ := isEtaleInclusion_normalizationIn_etaleBaseChange A A' L hAL hAA hEt
  have hA'C' : A' ≤ InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn (InvariantIdeals.normalizationIn A L)) := fun a ha =>
    ⟨isIntegral_algebraMap (x := (⟨a, ha⟩ : A')),
      (le_sup_left : InvariantIdeals.fractionFieldIn A' ≤ _) (IntermediateField.subset_adjoin k _ ha)⟩
  have f3 : A ≤ InvariantIdeals.normalizationIn A L := fun a ha =>
    ⟨isIntegral_algebraMap (x := (⟨a, ha⟩ : A)), hAL (IntermediateField.subset_adjoin k _ ha)⟩
  refine ⟨⟨hCC, hEtC⟩, ?_⟩
  intro f hf hf0
  have hfA : f ∈ A := hPA hf
  obtain ⟨hXZ, hEtXZ⟩ := hoff f hf hf0
  have hZW : IsEtaleInclusion (subalgebraAway_mono hCC f) := isEtaleInclusion_subalgebraAway_mono hCC f (f3 hfA) hf0 hEtC
  have hXW : IsEtaleInclusion (hXZ.trans (subalgebraAway_mono hCC f)) := isEtaleInclusion_trans hXZ (subalgebraAway_mono hCC f) hEtXZ hZW
  have hXY : IsEtaleInclusion (subalgebraAway_mono hAA f) := isEtaleInclusion_subalgebraAway_mono hAA f hfA hf0 hEt
  exact ⟨subalgebraAway_mono hA'C' f, isEtaleInclusion_cancel (subalgebraAway_mono hAA f) (subalgebraAway_mono hA'C' f) hXY hXW⟩

end Foliation.AllRanks.Global.Stages.EtaleBaseChange
