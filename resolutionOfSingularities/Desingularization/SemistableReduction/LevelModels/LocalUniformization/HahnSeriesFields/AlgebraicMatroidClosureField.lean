import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HomogeneousMatroidAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LinearIndependenceWithCoeffs

open Algebra Set Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

universe u v
variable {κ₀ : Type u} {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]

noncomputable def matroidClosureField (κ₀ : Type u) {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]
    (A : Set κ) : IntermediateField κ₀ κ :=
  (matroidClosureSubalgebra κ₀ A).toIntermediateField fun x hx => by
    rw [← SetLike.mem_coe, coe_matroidClosureSubalgebra, mem_closure_iff_isAlgebraic_adjoin] at hx ⊢
    exact hx.inv

theorem coe_matroidClosureField (A : Set κ) : (matroidClosureField κ₀ A : Set κ) = (algebraicMatroid κ₀ κ).closure A := coe_matroidClosureSubalgebra A

theorem range_algebraMap_matroidClosureField (A : Set κ) : range (algebraMap (matroidClosureField κ₀ A) κ) = (algebraicMatroid κ₀ κ).closure A :=
  Subtype.range_coe.trans (coe_matroidClosureField A)

theorem closure_matroidClosureField (A s : Set κ) :
    (algebraicMatroid (matroidClosureField κ₀ A) κ).closure s = (algebraicMatroid κ₀ κ).closure (A ∪ s) := by
  rw [closure_eq_closure_union_range_algebraMap (K := κ₀), range_algebraMap_matroidClosureField, Matroid.closure_union_closure_left_eq]

theorem eRk_union_eq_eRk_add_eRk_matroidClosureField (A s : Set κ) :
    (algebraicMatroid κ₀ κ).eRk (A ∪ s) = (algebraicMatroid κ₀ κ).eRk A + (algebraicMatroid (matroidClosureField κ₀ A) κ).eRk s :=
  eRk_union_eq_add_of_closure_eq_closure_union _ _ rfl rfl A (closure_matroidClosureField A) s

instance instIsAlgClosedMatroidClosureField [IsAlgClosed κ] (A : Set κ) : IsAlgClosed (matroidClosureField κ₀ A) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero κ p
    (Polynomial.degree_pos_of_irreducible hp).ne'
  have h1 : IsAlgebraic (matroidClosureField κ₀ A) x := ⟨p, hp.ne_zero, hx⟩
  have h2 : x ∈ (algebraicMatroid (matroidClosureField κ₀ A) κ).closure ∅ :=
    mem_closure_iff_isAlgebraic_adjoin.mpr (h1.extendScalars (algebraMap (matroidClosureField κ₀ A) _).injective)
  rw [closure_matroidClosureField, union_empty, ← coe_matroidClosureField] at h2
  refine ⟨⟨x, h2⟩, (algebraMap (matroidClosureField κ₀ A) κ).injective ?_⟩
  rw [map_zero, ← hx, ← Polynomial.coe_aeval_eq_eval, ← Polynomial.aeval_algebraMap_apply]
  rfl

theorem isRkFinite_matroidClosureField_iff {A s : Set κ} (hA : (algebraicMatroid κ₀ κ).IsRkFinite A) :
    (algebraicMatroid (matroidClosureField κ₀ A) κ).IsRkFinite s ↔ (algebraicMatroid κ₀ κ).IsRkFinite (A ∪ s) := by
  rw [← Matroid.eRk_ne_top_iff] at hA ⊢
  rw [← Matroid.eRk_ne_top_iff, eRk_union_eq_eRk_add_eRk_matroidClosureField]
  simp [hA]

theorem isIndepOver_iff_eRk_union_eq_add {A B C : Set κ} (hA : (algebraicMatroid κ₀ κ).IsRkFinite A) :
    IsIndepOver (algebraicMatroid κ₀ κ) C A B ↔ (algebraicMatroid (matroidClosureField κ₀ A) κ).eRk (C ∪ B) =
      (algebraicMatroid (matroidClosureField κ₀ A) κ).eRk C + (algebraicMatroid (matroidClosureField κ₀ A) κ).eRk B := by
  rw [← Matroid.eRk_ne_top_iff] at hA
  rw [IsIndepOver, union_comm C A, union_assoc, eRk_union_eq_eRk_add_eRk_matroidClosureField A, eRk_union_eq_eRk_add_eRk_matroidClosureField A, eRk_union_eq_eRk_add_eRk_matroidClosureField A]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hA
  rw [← ha]
  generalize (algebraicMatroid (matroidClosureField κ₀ A) κ).eRk (C ∪ B) = x
  generalize (algebraicMatroid (matroidClosureField κ₀ A) κ).eRk C = y
  generalize (algebraicMatroid (matroidClosureField κ₀ A) κ).eRk B = z
  have e1 : (a : ℕ∞) + x + a = (a + a : ℕ) + x := by push_cast; ring
  have e2 : (a : ℕ∞) + y + (a + z) = (a + a : ℕ) + (y + z) := by push_cast; ring
  rw [e1, e2]
  exact (ENat.add_right_injective_of_ne_top (ENat.coe_ne_top _)).eq_iff

theorem isIndepOver_inter_of_isFiniteRankFlat [IsAlgClosed κ] (A B D C : Set κ) (hA : IsFiniteRankFlat (algebraicMatroid κ₀ κ) A) (hB : IsFiniteRankFlat (algebraicMatroid κ₀ κ) B)
    (hAD : A ⊆ D) (hBD : B ⊆ D) (hDRkFinite : (algebraicMatroid κ₀ κ).IsRkFinite D) (fC : (algebraicMatroid κ₀ κ).IsRkFinite C)
    (iA : IsIndepOver (algebraicMatroid κ₀ κ) C A D) (iB : IsIndepOver (algebraicMatroid κ₀ κ) C B D) : IsIndepOver (algebraicMatroid κ₀ κ) C (A ∩ B) D := by
  have fE : (algebraicMatroid κ₀ κ).IsRkFinite (A ∩ B) := hA.2.subset inter_subset_left
  have hE : (algebraicMatroid κ₀ κ).closure (A ∩ B) = A ∩ B := subset_antisymm
    (subset_inter (((algebraicMatroid κ₀ κ).closure_subset_closure inter_subset_left).trans hA.1.closure.le)
      (((algebraicMatroid κ₀ κ).closure_subset_closure inter_subset_right).trans hB.1.closure.le))
    ((algebraicMatroid κ₀ κ).subset_closure _)
  obtain ⟨w, hw⟩ := (algebraicMatroid (matroidClosureField κ₀ (A ∩ B)) κ).exists_isBasis C
  have dom : ∀ A : Set κ, IsFiniteRankFlat (algebraicMatroid κ₀ κ) A → A ⊆ D → IsIndepOver (algebraicMatroid κ₀ κ) C A D → ∀ J,
      LinearIndependentWithCoeffsIn (matroidClosureField κ₀ A) (fun s : w →₀ ℕ => s.prod fun i n => (i : κ) ^ n) J →
      LinearIndependentWithCoeffsIn (matroidClosureField κ₀ D) (fun s : w →₀ ℕ => s.prod fun i n => (i : κ) ^ n) J := by
    intro A hA hAD iA J hJ
    rw [isIndepOver_iff_eRk_union_eq_add hA.2, union_comm, add_comm] at iA
    have hc : (algebraicMatroid (matroidClosureField κ₀ A) κ).closure (matroidClosureField κ₀ D) = (algebraicMatroid (matroidClosureField κ₀ A) κ).closure D := by
      rw [closure_matroidClosureField, closure_matroidClosureField, coe_matroidClosureField, Matroid.closure_union_closure_right_eq]
    refine linearIndependentWithCoeffsIn_of_eRk_union_eq_add (K := matroidClosureField κ₀ A) ((isRkFinite_matroidClosureField_iff hA.2).mpr (hA.2.union fC))
      (isRkFinite_of_closure_eq _ hc ((isRkFinite_matroidClosureField_iff hA.2).mpr (hA.2.union hDRkFinite))) (eRk_union_eq_add_of_closure_eq _ hc rfl iA) _
      (fun s => ?_) J (by rwa [range_algebraMap_matroidClosureField, ← coe_matroidClosureField])
    exact prod_mem fun i _ => pow_mem (subset_adjoin (hw.subset i.2)) _
  have h1 := (algebraicIndependent_iff_linearIndependentWithCoeffsIn _).mp (AlgebraicIndependent.matroid_indep_iff.mp hw.indep)
  rw [range_algebraMap_matroidClosureField, hE] at h1
  have le : ∀ A : Set κ, A ⊆ D → (matroidClosureField κ₀ A).toSubfield ≤ (matroidClosureField κ₀ D).toSubfield := by
    intro A h x hx
    have : x ∈ (matroidClosureField κ₀ A : Set κ) := hx
    change x ∈ (matroidClosureField κ₀ D : Set κ)
    rw [coe_matroidClosureField] at this ⊢
    exact (algebraicMatroid κ₀ κ).closure_subset_closure h this
  have h2 := linearIndependentWithCoeffsIn_of_inter (le A hAD) (le B hBD) _ (dom A hA hAD iA) (dom B hB hBD iB) (by
    change LinearIndependentWithCoeffsIn ((matroidClosureField κ₀ A : Set κ) ∩ (matroidClosureField κ₀ B : Set κ)) _ _
    rw [coe_matroidClosureField, coe_matroidClosureField, hA.1.closure, hB.1.closure]
    exact h1)
  have h3 : (algebraicMatroid (matroidClosureField κ₀ D) κ).Indep w := by
    refine AlgebraicIndependent.matroid_indep_iff.mpr ((algebraicIndependent_iff_linearIndependentWithCoeffsIn _).mpr ?_)
    rw [range_algebraMap_matroidClosureField, ← coe_matroidClosureField]
    exact h2
  have hED : A ∩ B ⊆ D := inter_subset_left.trans hAD
  have h4 : (algebraicMatroid (matroidClosureField κ₀ D) κ).IsBasis w C := by
    refine h3.isBasis_of_subset_of_subset_closure hw.subset (hw.subset_closure.trans ?_)
    rw [closure_matroidClosureField, closure_matroidClosureField]
    exact (algebraicMatroid κ₀ κ).closure_subset_closure (union_subset_union_left _ hED)
  rw [IsIndepOver, union_assoc, union_eq_self_of_subset_left hED, union_comm C, union_comm C, eRk_union_eq_eRk_add_eRk_matroidClosureField,
    eRk_union_eq_eRk_add_eRk_matroidClosureField, ← h4.encard_eq_eRk, ← hw.encard_eq_eRk]
  ring

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u v

theorem algebraicMatroidIsHomogeneous : AlgebraicMatroidIsHomogeneous.{u, v} := by
  intro κ₀ κ _ _ _ _ hinf
  refine ⟨rfl, fun σ S => eRk_image_of_injective σ.toAlgHom σ.injective S, fun σ S => closure_image_algEquiv σ S,
    fun A B C fA fB fC => ?_, fun A B C σ hA fB fC hσ i1 i2 => ?_, isIndepOver_inter_of_isFiniteRankFlat⟩
  · obtain ⟨σ, hσ⟩ := exists_algEquiv_eRk_image_union_eq_add (K := matroidClosureField κ₀ A) (κ := κ)
      (fun h => hinf (((isRkFinite_matroidClosureField_iff fA).mp h).subset subset_union_right))
      ((isRkFinite_matroidClosureField_iff fA).mpr (fA.union fB)) ((isRkFinite_matroidClosureField_iff fA).mpr (fA.union fC))
    refine ⟨σ.restrictScalars κ₀, (mem_fixingSubgroup_iff _).mpr fun y hy => ?_,
      (isIndepOver_iff_eRk_union_eq_add fA).mpr hσ⟩
    have : y ∈ (matroidClosureField κ₀ A : Set κ) := by
      rw [coe_matroidClosureField]; exact (algebraicMatroid κ₀ κ).subset_closure _ (subset_univ _) hy
    exact σ.commutes ⟨y, this⟩
  · have hA' : (matroidClosureField κ₀ A : Set κ) = A := (coe_matroidClosureField A).trans hA.1.closure
    let σ' : κ ≃ₐ[matroidClosureField κ₀ A] κ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x =>
      (mem_fixingSubgroup_iff _).mp hσ x (hA'.le x.2)
    rw [isIndepOver_iff_eRk_union_eq_add hA.2, union_comm, add_comm] at i1 i2
    obtain ⟨τ, h1, h2⟩ := exists_algEquiv_eqOn_of_eRk_union_eq_add σ' ((isRkFinite_matroidClosureField_iff hA.2).mpr (hA.2.union fB))
      ((isRkFinite_matroidClosureField_iff hA.2).mpr (hA.2.union fC)) i1 i2
    refine ⟨τ.restrictScalars κ₀, (mem_fixingSubgroup_iff _).mpr ?_, h2⟩
    rintro y (hy | hy)
    · exact τ.commutes ⟨y, show y ∈ (matroidClosureField κ₀ A : Set κ) from hA'.symm ▸ hy⟩
    · exact h1 y hy

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
