import Foliation.AllRanks.Global.LocalGoodness.ListedPieceStatements

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isFrameList_empty (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V) :
    IsFrameList ff V (DivisorList.empty : DivisorList k K) :=
  ⟨hV, fun a => a.elim0⟩

theorem isTrivializedAffine_empty {V : Model k K} {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) :
    IsTrivializedAffine V (DivisorList.empty : DivisorList k K) A Fin.elim0 :=
  ⟨hA, hAV, fun a => a.elim0⟩

theorem isCartierOn_principalDivisor {V W : Model k K} (hV : IsOpenSubspace V W) {g : K} (hg : g ≠ 0) :
    IsCartierOn V (principalDivisor g) := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R hR
  exact ⟨A, hA, hRA, hAV, g, hg, fun R' _ => rfl⟩

theorem leOn_refl (V : Model k K) (La : DivisorList k K) : DivisorList.LeOn V La La :=
  fun a => ⟨a, fun _ _ => rfl, dvd_refl _⟩

theorem leOn_concat (V : Model k K) (La La' : DivisorList k K) : DivisorList.LeOn V La (La.concat La') := by
  intro a
  refine ⟨Fin.castAdd La'.length a, fun R _ => ?_, ?_⟩
  · simp [DivisorList.concat]
  · simp [DivisorList.concat]

theorem kummerField_empty_eq (m : ℕ) :
    KummerCharts.kummerField K (toEFamily (Fin.elim0 : Fin 0 → K)) m (toEFamily (Fin.elim0 : Fin 0 → K)) Fin.elim0 = K := by
  rw [KummerCharts.kummerField_eq_sup_adjoin]
  have : KummerCharts.kummerRoots (toEFamily (Fin.elim0 : Fin 0 → K)) m (toEFamily (Fin.elim0 : Fin 0 → K))
      (Fin.elim0 : Fin 0 → ℕ) = ∅ := by
    ext x
    simp [KummerCharts.kummerRoots]
  rw [this, IntermediateField.adjoin_empty, sup_bot_eq]

end Foliation.AllRanks.Global.LocalGoodness
