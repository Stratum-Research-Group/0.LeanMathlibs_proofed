import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
import Desingularization.HahnEmbedding.LinearIndepWithCoeffsIn

open Algebra Set Pointwise

namespace Desingularization.AbsorbingWords.AlgebraicClosureMatroid

universe u v
variable {κ₀ : Type u} {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]

noncomputable def closureField (κ₀ : Type u) {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]
    (A : Set κ) : IntermediateField κ₀ κ :=
  (closureSubalgebra κ₀ A).toIntermediateField fun x hx => by
    rw [← SetLike.mem_coe, coe_closureSubalgebra, mem_closure_iff_isAlgebraic_adjoin] at hx ⊢
    exact hx.inv

theorem coe_closureField (A : Set κ) : (closureField κ₀ A : Set κ) = (algebraicMatroid κ₀ κ).closure A := coe_closureSubalgebra A

theorem range_algebraMap_closureField (A : Set κ) : range (algebraMap (closureField κ₀ A) κ) = (algebraicMatroid κ₀ κ).closure A :=
  Subtype.range_coe.trans (coe_closureField A)

theorem closure_closureField (A s : Set κ) :
    (algebraicMatroid (closureField κ₀ A) κ).closure s = (algebraicMatroid κ₀ κ).closure (A ∪ s) := by
  rw [closure_eq_closure_union_range_algebraMap (K := κ₀), range_algebraMap_closureField, Matroid.closure_union_closure_left_eq]

theorem eRk_union_eq_add_eRk_closureField (A s : Set κ) :
    (algebraicMatroid κ₀ κ).eRk (A ∪ s) = (algebraicMatroid κ₀ κ).eRk A + (algebraicMatroid (closureField κ₀ A) κ).eRk s :=
  eRk_union_eq_eRk_add_of_closure_eq _ _ rfl rfl A (closure_closureField A) s

instance instIsAlgClosedClosureField [IsAlgClosed κ] (A : Set κ) : IsAlgClosed (closureField κ₀ A) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero κ p
    (Polynomial.degree_pos_of_irreducible hp).ne'
  have h1 : IsAlgebraic (closureField κ₀ A) x := ⟨p, hp.ne_zero, hx⟩
  have h2 : x ∈ (algebraicMatroid (closureField κ₀ A) κ).closure ∅ :=
    mem_closure_iff_isAlgebraic_adjoin.mpr (h1.extendScalars (algebraMap (closureField κ₀ A) _).injective)
  rw [closure_closureField, union_empty, ← coe_closureField] at h2
  refine ⟨⟨x, h2⟩, (algebraMap (closureField κ₀ A) κ).injective ?_⟩
  rw [map_zero, ← hx, ← Polynomial.coe_aeval_eq_eval, ← Polynomial.aeval_algebraMap_apply]
  rfl

theorem isRkFinite_closureField_iff {A s : Set κ} (hA : (algebraicMatroid κ₀ κ).IsRkFinite A) :
    (algebraicMatroid (closureField κ₀ A) κ).IsRkFinite s ↔ (algebraicMatroid κ₀ κ).IsRkFinite (A ∪ s) := by
  rw [← Matroid.eRk_ne_top_iff] at hA ⊢
  rw [← Matroid.eRk_ne_top_iff, eRk_union_eq_add_eRk_closureField]
  simp [hA]

theorem indepOver_iff_eRk_closureField {A B C : Set κ} (hA : (algebraicMatroid κ₀ κ).IsRkFinite A) :
    IndepOver (algebraicMatroid κ₀ κ) C A B ↔ (algebraicMatroid (closureField κ₀ A) κ).eRk (C ∪ B) =
      (algebraicMatroid (closureField κ₀ A) κ).eRk C + (algebraicMatroid (closureField κ₀ A) κ).eRk B := by
  rw [← Matroid.eRk_ne_top_iff] at hA
  rw [IndepOver, union_comm C A, union_assoc, eRk_union_eq_add_eRk_closureField A, eRk_union_eq_add_eRk_closureField A, eRk_union_eq_add_eRk_closureField A]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hA
  rw [← ha]
  generalize (algebraicMatroid (closureField κ₀ A) κ).eRk (C ∪ B) = x
  generalize (algebraicMatroid (closureField κ₀ A) κ).eRk C = y
  generalize (algebraicMatroid (closureField κ₀ A) κ).eRk B = z
  have e1 : (a : ℕ∞) + x + a = (a + a : ℕ) + x := by push_cast; ring
  have e2 : (a : ℕ∞) + y + (a + z) = (a + a : ℕ) + (y + z) := by push_cast; ring
  rw [e1, e2]
  exact (ENat.add_right_injective_of_ne_top (ENat.coe_ne_top _)).eq_iff

theorem indepOver_inter_of_isFiniteRankFlat [IsAlgClosed κ] (A B D C : Set κ) (hA : IsFiniteRankFlat (algebraicMatroid κ₀ κ) A) (hB : IsFiniteRankFlat (algebraicMatroid κ₀ κ) B)
    (hAD : A ⊆ D) (hBD : B ⊆ D) (hDRkFinite : (algebraicMatroid κ₀ κ).IsRkFinite D) (fC : (algebraicMatroid κ₀ κ).IsRkFinite C)
    (iA : IndepOver (algebraicMatroid κ₀ κ) C A D) (iB : IndepOver (algebraicMatroid κ₀ κ) C B D) : IndepOver (algebraicMatroid κ₀ κ) C (A ∩ B) D := by
  have fE : (algebraicMatroid κ₀ κ).IsRkFinite (A ∩ B) := hA.2.subset inter_subset_left
  have hE : (algebraicMatroid κ₀ κ).closure (A ∩ B) = A ∩ B := subset_antisymm
    (subset_inter (((algebraicMatroid κ₀ κ).closure_subset_closure inter_subset_left).trans hA.1.closure.le)
      (((algebraicMatroid κ₀ κ).closure_subset_closure inter_subset_right).trans hB.1.closure.le))
    ((algebraicMatroid κ₀ κ).subset_closure _)
  obtain ⟨w, hw⟩ := (algebraicMatroid (closureField κ₀ (A ∩ B)) κ).exists_isBasis C
  have dom : ∀ A : Set κ, IsFiniteRankFlat (algebraicMatroid κ₀ κ) A → A ⊆ D → IndepOver (algebraicMatroid κ₀ κ) C A D → ∀ J,
      LinearIndepWithCoeffsIn (closureField κ₀ A) (fun s : w →₀ ℕ => s.prod fun i n => (i : κ) ^ n) J →
      LinearIndepWithCoeffsIn (closureField κ₀ D) (fun s : w →₀ ℕ => s.prod fun i n => (i : κ) ^ n) J := by
    intro A hA hAD iA J hJ
    rw [indepOver_iff_eRk_closureField hA.2, union_comm, add_comm] at iA
    have hc : (algebraicMatroid (closureField κ₀ A) κ).closure (closureField κ₀ D) = (algebraicMatroid (closureField κ₀ A) κ).closure D := by
      rw [closure_closureField, closure_closureField, coe_closureField, Matroid.closure_union_closure_right_eq]
    refine linearIndepWithCoeffsIn_of_eRk_union_eq_add (K := closureField κ₀ A) ((isRkFinite_closureField_iff hA.2).mpr (hA.2.union fC))
      (isRkFinite_of_closure_eq _ hc ((isRkFinite_closureField_iff hA.2).mpr (hA.2.union hDRkFinite))) (eRk_union_eq_add_of_closure_eq _ hc rfl iA) _
      (fun s => ?_) J (by rwa [range_algebraMap_closureField, ← coe_closureField])
    exact prod_mem fun i _ => pow_mem (subset_adjoin (hw.subset i.2)) _
  have h1 := (algebraicIndependent_iff_linearIndepWithCoeffsIn _).mp (AlgebraicIndependent.matroid_indep_iff.mp hw.indep)
  rw [range_algebraMap_closureField, hE] at h1
  have le : ∀ A : Set κ, A ⊆ D → (closureField κ₀ A).toSubfield ≤ (closureField κ₀ D).toSubfield := by
    intro A h x hx
    have : x ∈ (closureField κ₀ A : Set κ) := hx
    change x ∈ (closureField κ₀ D : Set κ)
    rw [coe_closureField] at this ⊢
    exact (algebraicMatroid κ₀ κ).closure_subset_closure h this
  have h2 := linearIndepWithCoeffsIn_of_inter (le A hAD) (le B hBD) _ (dom A hA hAD iA) (dom B hB hBD iB) (by
    change LinearIndepWithCoeffsIn ((closureField κ₀ A : Set κ) ∩ (closureField κ₀ B : Set κ)) _ _
    rw [coe_closureField, coe_closureField, hA.1.closure, hB.1.closure]
    exact h1)
  have h3 : (algebraicMatroid (closureField κ₀ D) κ).Indep w := by
    refine AlgebraicIndependent.matroid_indep_iff.mpr ((algebraicIndependent_iff_linearIndepWithCoeffsIn _).mpr ?_)
    rw [range_algebraMap_closureField, ← coe_closureField]
    exact h2
  have hED : A ∩ B ⊆ D := inter_subset_left.trans hAD
  have h4 : (algebraicMatroid (closureField κ₀ D) κ).IsBasis w C := by
    refine h3.isBasis_of_subset_of_subset_closure hw.subset (hw.subset_closure.trans ?_)
    rw [closure_closureField, closure_closureField]
    exact (algebraicMatroid κ₀ κ).closure_subset_closure (union_subset_union_left _ hED)
  rw [IndepOver, union_assoc, union_eq_self_of_subset_left hED, union_comm C, union_comm C, eRk_union_eq_add_eRk_closureField,
    eRk_union_eq_add_eRk_closureField, ← h4.encard_eq_eRk, ← hw.encard_eq_eRk]
  ring

end Desingularization.AbsorbingWords.AlgebraicClosureMatroid

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

theorem algebraicMatroidGeometry : AlgebraicMatroidGeometry.{u, v} := by
  intro κ₀ κ _ _ _ _ hinf
  refine ⟨rfl, fun σ S => eRk_image_of_injective σ.toAlgHom σ.injective S, fun σ S => closure_image_algEquiv σ S,
    fun A B C fA fB fC => ?_, fun A B C σ hA fB fC hσ i1 i2 => ?_, indepOver_inter_of_isFiniteRankFlat⟩
  · obtain ⟨σ, hσ⟩ := exists_algEquiv_eRk_image_union_eq_add (K := closureField κ₀ A) (κ := κ)
      (fun h => hinf (((isRkFinite_closureField_iff fA).mp h).subset subset_union_right))
      ((isRkFinite_closureField_iff fA).mpr (fA.union fB)) ((isRkFinite_closureField_iff fA).mpr (fA.union fC))
    refine ⟨σ.restrictScalars κ₀, (mem_fixingSubgroup_iff _).mpr fun y hy => ?_,
      (indepOver_iff_eRk_closureField fA).mpr hσ⟩
    have : y ∈ (closureField κ₀ A : Set κ) := by
      rw [coe_closureField]; exact (algebraicMatroid κ₀ κ).subset_closure _ (subset_univ _) hy
    exact σ.commutes ⟨y, this⟩
  · have hA' : (closureField κ₀ A : Set κ) = A := (coe_closureField A).trans hA.1.closure
    let σ' : κ ≃ₐ[closureField κ₀ A] κ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x =>
      (mem_fixingSubgroup_iff _).mp hσ x (hA'.le x.2)
    rw [indepOver_iff_eRk_closureField hA.2, union_comm, add_comm] at i1 i2
    obtain ⟨τ, h1, h2⟩ := exists_algEquiv_eqOn_of_eRk_union_eq_add σ' ((isRkFinite_closureField_iff hA.2).mpr (hA.2.union fB))
      ((isRkFinite_closureField_iff hA.2).mpr (hA.2.union fC)) i1 i2
    refine ⟨τ.restrictScalars κ₀, (mem_fixingSubgroup_iff _).mpr ?_, h2⟩
    rintro y (hy | hy)
    · exact τ.commutes ⟨y, show y ∈ (closureField κ₀ A : Set κ) from hA'.symm ▸ hy⟩
    · exact h1 y hy

end Desingularization.AbsorbingWords
