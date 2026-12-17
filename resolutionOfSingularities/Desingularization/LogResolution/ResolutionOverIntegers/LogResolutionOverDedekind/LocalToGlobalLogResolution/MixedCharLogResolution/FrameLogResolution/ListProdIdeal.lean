import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelTubeNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SeparatingElement
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isOpenSubspace_self {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := hW
  refine ⟨le_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  exact ⟨A, hch A hA, hRA, by rw [hX]; exact Set.subset_biUnion_of_mem hA⟩

theorem isOpenSubspace_trans {N V W : PointSpace k K} (hN : IsOpenSubspace N V) (hV : IsOpenSubspace V W) : IsOpenSubspace N W :=
  ⟨hN.1.trans hV.1, hN.2⟩

theorem isOpenSubspace_union {V₁ V₂ W : PointSpace k K} (h1 : IsOpenSubspace V₁ W) (h2 : IsOpenSubspace V₂ W) :
    IsOpenSubspace (V₁ ∪ V₂) W := by
  refine ⟨Set.union_subset h1.1 h2.1, fun R hR => ?_⟩
  rcases hR with hR | hR
  · obtain ⟨A, hA, hRA, hs⟩ := h1.2 R hR
    exact ⟨A, hA, hRA, hs.trans Set.subset_union_left⟩
  · obtain ⟨A, hA, hRA, hs⟩ := h2.2 R hR
    exact ⟨A, hA, hRA, hs.trans Set.subset_union_right⟩

theorem isOpenSubspace_self_of_isOpenSubspace {V W : PointSpace k K} (hV : IsOpenSubspace V W) : IsOpenSubspace V V :=
  ⟨le_rfl, hV.2⟩

theorem isCoherentIdeal_congr {W : PointSpace k K} {I J : IdealSheaf k K} (hI : IsCoherentIdeal W I) (h : ∀ R ∈ W, I R = J R) :
    IsCoherentIdeal W J := by
  intro A hA hAW
  obtain ⟨S, hSf, hSA, hne, hS⟩ := hI A hA hAW
  exact ⟨S, hSf, hSA, hne, fun R hR => (h R (hAW hR)).symm.trans (hS R hR)⟩

theorem isCoherentIdeal_of_subset {V W : PointSpace k K} {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) (h : V ⊆ W) : IsCoherentIdeal V I :=
  fun A hA hAV => hI A hA (hAV.trans h)

theorem spanIn_self (R : Subalgebra k K) : spanIn R (R : Set K) = (R : Set K) := by
  have hone : Submodule.span R (R : Set K) = 1 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (fun x hx => Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩)
    · rw [Submodule.one_eq_span]; exact Submodule.span_mono (by simp)
  show ((Submodule.span R (R : Set K) : Submodule R K) : Set K) = _
  rw [hone]
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem idealMul_eq_of_left_eq_unit {I J : IdealSheaf k K} {R : Subalgebra k K} (hI : I R = (R : Set K))
    (hJ : spanIn R (J R) = J R) : idealMul I J R = J R := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [← hJ]
    unfold idealMul spanIn at hx
    refine Submodule.span_le.2 ?_ hx
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [hI] at ha
    have : a * b = (⟨a, ha⟩ : R) • b := by simp [Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hb)
  · intro x hx
    exact Submodule.subset_span ⟨1, by rw [hI]; exact R.one_mem, x, hx, (one_mul x).symm⟩

theorem idealMul_eq_of_right_eq_unit {I J : IdealSheaf k K} {R : Subalgebra k K} (hJ : J R = (R : Set K))
    (hI : spanIn R (I R) = I R) : idealMul I J R = I R := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [← hI]
    unfold idealMul spanIn at hx
    refine Submodule.span_le.2 ?_ hx
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [hJ] at hb
    have : a * b = (⟨b, hb⟩ : R) • a := by simp [Subalgebra.smul_def, mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
  · intro x hx
    exact Submodule.subset_span ⟨x, hx, 1, by rw [hJ]; exact R.one_mem, (mul_one x).symm⟩

def listProdIdeal (I : Subalgebra k K → IdealSheaf k K) : List (Subalgebra k K) → IdealSheaf k K
  | [] => unitIdeal
  | O :: l => idealMul (I O) (listProdIdeal I l)

theorem spanIn_listProdIdeal (I : Subalgebra k K → IdealSheaf k K) (R : Subalgebra k K) :
    ∀ l, spanIn R (listProdIdeal I l R) = listProdIdeal I l R
  | [] => spanIn_self R
  | O :: l => by
    show spanIn R (spanIn R _) = spanIn R _
    unfold spanIn; rw [Submodule.span_eq]

theorem listProdIdeal_eq_inter_of_separated (I : Subalgebra k K → IdealSheaf k K) (R : Subalgebra k K)
    (ha : ∀ O, ¬ R ≤ O → I O R = (R : Set K)) (hb : ∀ O, spanIn R (I O R) = I O R ∧ I O R ⊆ R) :
    ∀ l : List (Subalgebra k K), l.Nodup → (∀ O ∈ l, ∀ O' ∈ l, O ≠ O' → ¬ (R ≤ O ∧ R ≤ O')) →
      listProdIdeal I l R = {x | x ∈ R ∧ ∀ O ∈ l, x ∈ I O R}
  | [], _, _ => by ext x; simp [listProdIdeal, unitIdeal]
  | O :: l, hnd, hsep => by
    have hnd' := (List.nodup_cons.1 hnd)
    have ih := listProdIdeal_eq_inter_of_separated I R ha hb l hnd'.2
      (fun O₁ h₁ O₂ h₂ hne =>
        hsep O₁ (List.mem_cons_of_mem _ h₁) O₂ (List.mem_cons_of_mem _ h₂) hne)
    show idealMul (I O) (listProdIdeal I l) R = _
    by_cases hRO : R ≤ O
    · have hrest : ∀ O' ∈ l, I O' R = (R : Set K) := fun O' hO' =>
        ha O' (fun h => hsep O List.mem_cons_self O' (List.mem_cons_of_mem _ hO')
          (fun e => hnd'.1 (e ▸ hO')) ⟨hRO, h⟩)
      have hP : listProdIdeal I l R = (R : Set K) := by
        rw [ih]; ext x
        exact ⟨fun h => h.1, fun h => ⟨h, fun O' hO' => by rw [hrest O' hO']; exact h⟩⟩
      rw [idealMul_eq_of_right_eq_unit hP (hb O).1]
      ext x
      refine ⟨fun hx => ⟨(hb O).2 hx, fun O' hO' => ?_⟩, fun hx => hx.2 O List.mem_cons_self⟩
      rcases List.mem_cons.1 hO' with rfl | hO'
      · exact hx
      · rw [hrest O' hO']; exact (hb O).2 hx
    · rw [idealMul_eq_of_left_eq_unit (ha O hRO) (spanIn_listProdIdeal I R l), ih]
      ext x
      refine ⟨fun hx => ⟨hx.1, fun O' hO' => ?_⟩,
        fun hx => ⟨hx.1, fun O' hO' => hx.2 O' (List.mem_cons_of_mem _ hO')⟩⟩
      rcases List.mem_cons.1 hO' with rfl | hO'
      · rw [ha _ hRO]; exact hx.1
      · exact hx.2 O' hO'

theorem isCoherentIdeal_listProdIdeal (hI : IdealSheafProperties k) [FaithfulSMul k K] {W : PointSpace k K} (I : Subalgebra k K → IdealSheaf k K)
    (hone : IsCoherentIdeal W unitIdeal) :
    ∀ l : List (Subalgebra k K), (∀ O ∈ l, IsCoherentIdeal W (I O)) → IsCoherentIdeal W (listProdIdeal I l)
  | [], _ => hone
  | O :: l, h => (hI.ops (h O List.mem_cons_self)
      (isCoherentIdeal_listProdIdeal hI I hone l (fun O' hO' => h O' (List.mem_cons_of_mem _ hO')))).1

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface
