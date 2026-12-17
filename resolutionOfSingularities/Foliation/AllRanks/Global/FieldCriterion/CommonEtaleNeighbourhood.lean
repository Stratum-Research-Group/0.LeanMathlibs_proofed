import Foliation.AllRanks.Global.FieldCriterion.CoverBridgeFromBase
import Foliation.AllRanks.Global.FieldCriterion.ValuationRingsContainingNormalisations
import Foliation.Curves.GaloisCharts.AdjoinRootAndUnityEtale
import Foliation.Compat.Regularity.CenterOfTrivialGrading

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def valuationSubalgebra (V : ValuationSubring E) (hk : ∀ c : k, algebraMap k E c ∈ V) : Subalgebra k E :=
  { V.toSubring with algebraMap_mem' := hk }

theorem isFrameLocalization_valuationSubalgebra (V : ValuationSubring E) (hk : ∀ c : k, algebraMap k E c ∈ V) : IsLocalSubalgebra (valuationSubalgebra V hk) := by
  intro y hy
  have hyV : y ∈ V := hy
  have hle : V.valuation y ≤ 1 := (V.valuation_le_one_iff y).2 hyV
  rcases lt_or_eq_of_le hle with hlt | heq1
  · right
    have h1 : V.valuation (1 - y) = 1 := Valuation.map_one_sub_of_lt V.valuation hlt
    have hm : (1 - y) ∈ V := V.sub_mem V.one_mem hyV
    have hU : IsUnit (⟨1 - y, hm⟩ : V) := (V.valuation_eq_one_iff ⟨1 - y, hm⟩).2 h1
    obtain ⟨h0, hi⟩ := (isUnit_subring_iff_inv_mem (S := V.toSubring) hm).1 hU
    exact ⟨hm, h0, hi⟩
  · left
    have hU : IsUnit (⟨y, hyV⟩ : V) := (V.valuation_eq_one_iff ⟨y, hyV⟩).2 heq1
    obtain ⟨h0, hi⟩ := (isUnit_subring_iff_inv_mem (S := V.toSubring) hyV).1 hU
    exact ⟨hyV, h0, hi⟩

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem inv_mem_of_toE_le_of_isUnitIn {x : Subalgebra k K} {O : Subalgebra k E} (hxO : Statement.mapToExtension K x ≤ O) {f : K}
    (hf : IsUnitIn x f) : ((f : K) : E)⁻¹ ∈ O := by
  have := hxO (Subalgebra.mem_map.2 ⟨f⁻¹, hf.2.2, rfl⟩)
  simpa using this

theorem commonEtaleRefinement : CommonEtaleRefinement K F X π := by
  intro h0 Y hY N N₁ x O hOl hNO hN₁O hxO hN hN₁
  haveI : IsAlgClosed k := h0.1
  haveI : CharZero k := h0.2.1
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  obtain ⟨hxNB, -⟩ := hN
  obtain ⟨hxN₁B, -⟩ := hN₁
  obtain ⟨f, hfB, f₁, hf₁B, hfx, hf₁x, heq⟩ := (ChartProperties.subalgebraSpectrumProperties k).refine N.isChart_piece N₁.isChart_piece hxNB hxN₁B
  have hfO : ((f : K) : E)⁻¹ ∈ O := inv_mem_of_toE_le_of_isUnitIn K hxO.1 hfx
  have hf₁O : ((f₁ : K) : E)⁻¹ ∈ O := inv_mem_of_toE_le_of_isUnitIn K hxO.1 hf₁x
  have hfE0 : ((f : K) : E) ≠ 0 := fun h => hfx.2.1 (Subtype.val_injective (by simpa using h))
  have hf₁E0 : ((f₁ : K) : E) ≠ 0 := fun h => hf₁x.2.1 (Subtype.val_injective (by simpa using h))
  have hNAfg : N.etaleRing.FG := InvariantIdeals.fg_of_isEtaleOver (N.isChart_piece.1.map _) ⟨N.piece_le_etaleRing, N.etale⟩
  have hNAn : Stages.IsNormalDomE N.etaleRing := isNormalDomE_of_isIntegrallyClosed_of_fg N.etaleRing hNAfg N.isIntegrallyClosed
  have hfNA : ((f : K) : E) ∈ N.etaleRing := N.piece_le_etaleRing (mem_toE hfB)
  have hCn : Stages.IsNormalDomE (InvariantIdeals.awayIn N.etaleRing (f : E)) := isNormalDomE_awayE_of_ne_zero hNAn hfNA hfE0
  have hBC : Statement.mapToExtension K (away N.piece f) ≤ InvariantIdeals.awayIn N.etaleRing (f : E) := by
    rw [toE_away]; exact awayIn_mono_left N.piece_le_etaleRing _
  have hBD : Statement.mapToExtension K (away N.piece f) ≤ InvariantIdeals.awayIn N₁.etaleRing (f₁ : E) := by
    rw [heq, toE_away]; exact awayIn_mono_left N₁.piece_le_etaleRing _
  have hEtD : Stages.EtaleBaseChange.IsEtaleInclusion hBD := by
    have hE1 : InvariantIdeals.IsEtaleOver (Statement.mapToExtension K N₁.piece) N₁.etaleRing := ⟨N₁.piece_le_etaleRing, N₁.etale⟩
    have h := isEtaleOver_awayIn hE1 (mem_toE hf₁B) hf₁E0
    rw [← toE_away, ← heq] at h
    obtain ⟨hh, het⟩ := h
    exact het
  obtain ⟨hle2, hEt2⟩ := isEtaleInclusion_normE_compositum hCn hBC hBD hEtD
  have hE12 : InvariantIdeals.IsEtaleOver N.etaleRing (InvariantIdeals.awayIn N.etaleRing (f : E)) := isEtaleOver_awayIn_self N.etaleRing hfNA hfE0
  have hE23 : InvariantIdeals.IsEtaleOver (InvariantIdeals.awayIn N.etaleRing (f : E))
      (Stages.normE (Algebra.adjoin k ((InvariantIdeals.awayIn N.etaleRing (f : E) : Set E) ∪ InvariantIdeals.awayIn N₁.etaleRing (f₁ : E)))) :=
    ⟨hle2, hEt2⟩
  have hE13 := isEtaleOver_trans hE12 hE23
  have hE03 := isEtaleOver_trans (⟨N.piece_le_etaleRing, N.etale⟩ : InvariantIdeals.IsEtaleOver (Statement.mapToExtension K N.piece) N.etaleRing) hE13
  obtain ⟨hle03, het03⟩ := hE03
  have hA₂n : IsIntegrallyClosed
      (Stages.normE (Algebra.adjoin k ((InvariantIdeals.awayIn N.etaleRing (f : E) : Set E) ∪ InvariantIdeals.awayIn N₁.etaleRing (f₁ : E)))) := by
    letI : Algebra (InvariantIdeals.awayIn N.etaleRing (f : E))
        (Stages.normE (Algebra.adjoin k ((InvariantIdeals.awayIn N.etaleRing (f : E) : Set E) ∪ InvariantIdeals.awayIn N₁.etaleRing (f₁ : E)))) :=
      (Subalgebra.inclusion hle2).toRingHom.toAlgebra
    haveI : Algebra.Etale (InvariantIdeals.awayIn N.etaleRing (f : E))
        (Stages.normE (Algebra.adjoin k ((InvariantIdeals.awayIn N.etaleRing (f : E) : Set E) ∪ InvariantIdeals.awayIn N₁.etaleRing (f₁ : E)))) := hEt2
    haveI : IsIntegrallyClosed (InvariantIdeals.awayIn N.etaleRing (f : E)) := Stages.isIntegrallyClosed_of_isNormalDomE _ hCn
    exact Curves.GaloisCharts.isIntegrallyClosed_of_etale_of_normal (Subalgebra.inclusion_injective hle2)
  let N₂ : InvariantIdeals.EtaleNeighborhood K Y :=
    { piece := N.piece, etaleRing := Stages.normE (Algebra.adjoin k ((InvariantIdeals.awayIn N.etaleRing (f : E) : Set E) ∪ InvariantIdeals.awayIn N₁.etaleRing (f₁ : E))),
      isChart_piece := N.isChart_piece, spec_piece_subset := N.spec_piece_subset, piece_le_etaleRing := hle03, etale := het03, isIntegrallyClosed := hA₂n }

  haveI : IsLocalRing O.toSubring := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.isLocalRing_toSubring hOl
  obtain ⟨V, hVle⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk O.toSubring)
  obtain ⟨hsub, hloc⟩ := (LocalSubring.le_def).1 hVle
  have hOV : ∀ y ∈ O, y ∈ V := fun y hy => hsub hy
  have hCO : InvariantIdeals.awayIn N.etaleRing (f : E) ≤ O :=
    Algebra.adjoin_le (Set.union_subset hNO (Set.singleton_subset_iff.2 hfO))
  have hDO : InvariantIdeals.awayIn N₁.etaleRing (f₁ : E) ≤ O :=
    Algebra.adjoin_le (Set.union_subset hN₁O (Set.singleton_subset_iff.2 hf₁O))
  have hA₂V : ∀ y ∈ N₂.etaleRing, y ∈ V :=
    normE_subset_valuationSubring V (fun c hc => adjoin_subset_valuationSubring V (B₀ := O) hOV
      (T := (InvariantIdeals.awayIn N.etaleRing (f : E) : Set E) ∪ InvariantIdeals.awayIn N₁.etaleRing (f₁ : E))
      (fun t ht => ht.elim (fun h => hOV _ (hCO h)) (fun h => hOV _ (hDO h))) c hc)
  have hk : ∀ c : k, algebraMap k E c ∈ V := fun c => hOV _ (O.algebraMap_mem c)
  have hV'l : IsLocalSubalgebra (valuationSubalgebra V hk) := isFrameLocalization_valuationSubalgebra V hk
  have hA₂V' : N₂.etaleRing ≤ valuationSubalgebra V hk := fun y hy => hA₂V y hy
  refine ⟨N₂, rfl, ⟨hxNB, Localizations.comapMaximalIdeal hA₂V' hV'l, Localizations.isPrime_comapMaximalIdeal hA₂V' hV'l, fun b hb => ?_⟩,
    hE12.1.trans hle2, fun y hy => Stages.subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr
      (KummerCharts.le_awayIn N₁.etaleRing _ hy))), hE13⟩
  rw [Localizations.mem_comapMaximalIdeal_iff hA₂V' hV'l]
  show ¬ IsUnitIn (valuationSubalgebra V hk) (b : E) ↔ b ∈ nonUnits x
  have hbx : b ∈ x := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hxNB).2.1 hb
  constructor
  · intro hn
    refine ⟨hbx, fun hU => hn ?_⟩
    have hUO : IsUnitIn O (b : E) := isUnitIn_of_le_subalgebra hxO.1 ((isUnitIn_toE_iff K b).2 hU)
    exact ⟨hOV _ hUO.1, hUO.2.1, hOV _ hUO.2.2⟩
  · intro hbN hU
    have hnO : (b : E) ∈ nonUnits O := hxO.2 ⟨⟨b, hbx, rfl⟩, fun hU' => hbN.2 ((isUnitIn_toE_iff K b).1 hU')⟩
    have hbO := hnO.1
    have hUV : IsUnit (⟨(b : E), hOV _ hbO⟩ : V) :=
      (isUnit_subring_iff_inv_mem (S := V.toSubring) (hOV _ hbO)).2 ⟨hU.2.1, hU.2.2⟩
    have hUO : IsUnit (⟨(b : E), hbO⟩ : O.toSubring) := hloc.map_nonunit ⟨(b : E), hbO⟩ hUV
    obtain ⟨h0', hi⟩ := (isUnit_subring_iff_inv_mem hbO).1 hUO
    exact hnO.2 ⟨hbO, h0', hi⟩

end Foliation.AllRanks.Global.FieldCriterion
