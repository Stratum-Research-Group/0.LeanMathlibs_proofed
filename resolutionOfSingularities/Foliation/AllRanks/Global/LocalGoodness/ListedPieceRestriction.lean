import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isFrameOpenIn_mono (ff : FrameData K F X π) {W' V V₁ : Model k K} (hV : ff.IsFrameOpenIn W' V)
    (h1 : IsOpenSubspace V₁ V) : ff.IsFrameOpenIn W' V₁ :=
  ⟨fun hB => ⟨(hV.1 hB).1, isOpenIn_trans' h1 (hV.1 hB).2.1, fun R hR => (hV.1 hB).2.2 R (h1.1 hR)⟩,
    fun hB => ⟨(hV.2 hB).1, isOpenIn_trans' h1 (hV.2 hB).2⟩⟩

theorem isCartierOn_mono [Desingularization.PerfectBaseField k] {V V₁ : Model k K} {D : IdealSheaf k K} (hD : IsCartierOn V D)
    (h1 : IsOpenSubspace V₁ V) : IsCartierOn V₁ D := by
  intro R hR
  obtain ⟨A₁, hA₁, hRA₁, hA₁V⟩ := h1.2 R hR
  obtain ⟨A, hA, hRA, -, g, hg, hgD⟩ := hD R (h1.1 hR)
  have hO : IsOpenSubspace (spec A ∩ spec A₁) (spec A) :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).inter (isOpenIn_spec_self hA) (isOpenIn_spec_self hA₁)
  obtain ⟨A₂, hA₂, hR₂, hA₂s⟩ := hO.2 R ⟨hRA, hRA₁⟩
  exact ⟨A₂, hA₂, hR₂, fun R' hR' => hA₁V (hA₂s hR').2, g, hg, fun R' hR' => hgD R' (hA₂s hR').1⟩

theorem isFrameList_mono [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V V₁ : Model k K} {La : DivisorList k K}
    (hL : IsFrameList ff V La) (h1 : IsOpenSubspace V₁ V) : IsFrameList ff V₁ La := by
  obtain ⟨⟨W', hW'⟩, hLa⟩ := hL
  exact ⟨⟨W', isFrameOpenIn_mono ff hW' h1⟩, fun a =>
    ⟨isCartierOn_mono (hLa a).1 h1, fun R hR hB => (hLa a).2.1 R (h1.1 hR) hB, (hLa a).2.2⟩⟩

theorem isListedPiece_restrict (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : ListedPieceRestrictOpen K F X π := by
  intro hS ff V V₁ La hP h1
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  exact ⟨isFrameList_mono ff hP.1 h1, fun A h hAh => hP.2 A h ⟨hAh.1, hAh.2.1.trans h1.1, hAh.2.2⟩⟩

end Foliation.AllRanks.Global.LocalGoodness
