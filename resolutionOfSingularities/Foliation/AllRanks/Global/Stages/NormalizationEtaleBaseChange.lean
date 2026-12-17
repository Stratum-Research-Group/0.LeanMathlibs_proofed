import Mathlib
import Foliation.AllRanks.Global.Stages.NormalizationEtaleBaseChangeCover

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleBaseChange

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem finiteDimensional_extendScalars_sup (K0 K1 L M : IntermediateField k E) (hK : K0 ≤ K1) (hAL : K0 ≤ L)
    [hfin : FiniteDimensional K0 (IntermediateField.extendScalars hAL)] (hML : M ≤ L) :
    FiniteDimensional K1 (IntermediateField.extendScalars (le_sup_left : K1 ≤ K1 ⊔ M)) := by
  haveI : Module.Free K0 (IntermediateField.extendScalars hAL) := Module.Free.of_divisionRing K0 (IntermediateField.extendScalars hAL)
  let b := Module.finBasis K0 (IntermediateField.extendScalars hAL)
  let T : Set E := Set.range (fun i => ((b i : IntermediateField.extendScalars hAL) : E))
  haveI : Finite T := Set.finite_range _ |>.to_subtype
  letI : Algebra K0 K1 := (IntermediateField.inclusion hK).toAlgebra
  haveI : IsScalarTower K0 K1 E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hTi : ∀ x ∈ T, IsIntegral K1 x := by
    rintro _ ⟨i, rfl⟩
    have h1 : IsIntegral K0 (b i) := IsIntegral.of_finite K0 (b i)
    have h2 : IsIntegral K0 ((b i : IntermediateField.extendScalars hAL) : E) :=
      h1.map (IsScalarTower.toAlgHom K0 (IntermediateField.extendScalars hAL) E)
    exact h2.tower_top
  haveI : FiniteDimensional K1 (IntermediateField.adjoin K1 T) :=
    IntermediateField.finiteDimensional_adjoin hTi
  have hLT : ∀ l ∈ L, l ∈ IntermediateField.adjoin K1 T := by
    intro l hl
    let v : IntermediateField.extendScalars hAL := ⟨l, hl⟩
    have hv := congrArg (fun w : IntermediateField.extendScalars hAL => (w : E)) (b.sum_repr v)
    simp only [IntermediateField.coe_sum] at hv
    change _ = l at hv
    rw [← hv]
    refine Subalgebra.sum_mem (IntermediateField.adjoin K1 T).toSubalgebra fun i _ => ?_
    rw [IntermediateField.coe_smul, Algebra.smul_def]
    refine (IntermediateField.adjoin K1 T).mul_mem ?_ (IntermediateField.subset_adjoin K1 T ⟨i, rfl⟩)
    have hq : ((b.repr v i : K0) : E) ∈ K1 := hK (b.repr v i).2
    exact (IntermediateField.adjoin K1 T).algebraMap_mem ⟨_, hq⟩
  have hle : IntermediateField.extendScalars (le_sup_left : K1 ≤ K1 ⊔ M) ≤ IntermediateField.adjoin K1 T := by
    intro x hx
    rw [IntermediateField.mem_extendScalars] at hx
    have : K1 ⊔ M ≤ (IntermediateField.adjoin K1 T).restrictScalars k := by
      refine sup_le ?_ ?_
      · intro y hy; exact (IntermediateField.adjoin K1 T).algebraMap_mem ⟨y, hy⟩
      · intro y hy; exact hLT y (hML hy)
    exact this hx
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

theorem normEtBCSt : CharZero k → ∀ (A A' C : Subalgebra k E) (P : Set E), A.FG → P ⊆ A →
    InvariantIdeals.IsAdmissibleCover A C P → InvariantIdeals.IsEtaleOver A A' → IsIntegrallyClosed A' →
    InvariantIdeals.IsEtaleOver C (InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn C)) ∧
    InvariantIdeals.IsAdmissibleCover A' (InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn C)) P := by
  intro _ A A' C P _ hPA hC hAA' hA'
  obtain ⟨h1, h2⟩ := isEtaleOver_normalizationIn_etaleBaseChange_of_isAdmissibleCover A A' C P hPA hC hAA'
  refine ⟨h1, hA', _, le_sup_left, ?_, rfl, h2⟩
  obtain ⟨_, L, hAL, hfin, hCeq, _⟩ := hC
  obtain ⟨hAA, _⟩ := hAA'
  have hK : InvariantIdeals.fractionFieldIn A ≤ InvariantIdeals.fractionFieldIn A' :=
    IntermediateField.adjoin.mono k _ _ (fun x hx => hAA hx)
  have hML : InvariantIdeals.fractionFieldIn C ≤ L := by
    rw [hCeq]; unfold InvariantIdeals.fractionFieldIn
    rw [IntermediateField.adjoin_le_iff]
    intro x hx; exact hx.2
  exact finiteDimensional_extendScalars_sup _ _ L _ hK hAL hML

end Foliation.AllRanks.Global.Stages.EtaleBaseChange
