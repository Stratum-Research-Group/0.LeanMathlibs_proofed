import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem spanIn_spanIn {R₀ S : Subalgebra k K} (hle : R₀ ≤ S) (T : Set K) :
    spanIn S (spanIn R₀ T) = spanIn S T := by
  apply le_antisymm (α := Set K)
  · show ((Submodule.span S (spanIn R₀ T) : Submodule S K) : Set K) ⊆ (Submodule.span S T : Set K)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ (Submodule.span S T : Set K)) ?_ ?_ ?_ ?_ hx
    · intro y hy; exact Submodule.subset_span hy
    · exact (Submodule.span S T).zero_mem
    · intro y z _ _ hy hz; exact (Submodule.span S T).add_mem hy hz
    · intro r y _ hy
      have := (Submodule.span S T).smul_mem (⟨(r : K), hle r.2⟩ : S) hy
      exact this
  · exact Submodule.span_mono (Submodule.subset_span (R := R₀))

theorem exists_ambientVariety_of_isFrameOpen [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V) :
    ∃ WV : Model k K, IsNormalVariety WV ∧ IsOpenSubspace V WV ∧ ∀ R ∈ WV, ∃ R₂ ∈ ff.model, Dominates R R₂ := by
  obtain ⟨W', h1, h2⟩ := hV
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · obtain ⟨-, hVo⟩ := h2 hB
    exact ⟨ff.model, ff.isNormalVariety, isOpenIn_trans' hVo ff.isOpenIn_adaptedNbhd, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩⟩
  · obtain ⟨⟨J, hJ, rfl⟩, hVo, -⟩ := h1 hB
    refine ⟨normalizedBlowup ff.model J, ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var ff.isNormalVariety hJ.1).1, hVo, fun R hR => ?_⟩
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR
    exact ⟨R₀, hR₀, hdom⟩

theorem isLocalSubalgebra_of_mem_variety [Desingularization.PerfectBaseField k] {W : Model k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).pt hW hR
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).1

theorem pull_eq_of_dominates [Desingularization.PerfectBaseField k] {WV V : Model k K} (hWV : IsNormalVariety WV) (hV : V ⊆ WV) (D : IdealSheaf k K)
    {S R₀ : Subalgebra k K} (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (hR₀ : R₀ ∈ V) (hd : Dominates S R₀) :
    pullback V D S = spanIn S (D R₀) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hdR, hf⟩
    rwa [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).dom_eq hWV (hV hR) (hV hR₀) hS hdR hd] at hf
  · intro hf
    exact ⟨R₀, hR₀, hd, hf⟩

theorem dominates_trans {S R₁ R₂ : Subalgebra k K} (h1 : Dominates S R₁) (h2 : Dominates R₁ R₂) :
    Dominates S R₂ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem not_isOverResidualLocus_of_dominates [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {S R₁ R₂ : Subalgebra k K}
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (hR₁ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₁) (hR₂ : R₂ ∈ ff.model) (h1 : Dominates S R₁)
    (h2 : Dominates R₁ R₂) (hnot : ¬ ff.IsOverResidualLocus S) : ¬ ff.IsOverResidualLocus R₁ := by
  unfold FrameData.IsOverResidualLocus at *
  push_neg at *
  rw [pull_eq_of_dominates ff.isNormalVariety subset_rfl _ hS hR₂ (dominates_trans h1 h2)] at hnot
  rw [pull_eq_of_dominates ff.isNormalVariety subset_rfl _ hR₁ hR₂ h2]
  by_contra hc
  have hsub : ff.β R₂ ⊆ nonUnits S := by
    intro t ht
    have htR₁ : t ∈ R₁ := h2.1 ht.1
    refine h1.2 ⟨htR₁, fun hu => hc ?_⟩
    have : (1 : K) = (⟨t⁻¹, hu.2.2⟩ : R₁) • t := by
      show (1 : K) = t⁻¹ * t
      rw [inv_mul_cancel₀ hu.2.1]
    rw [this]
    exact (Submodule.span R₁ (ff.β R₂)).smul_mem _ (Submodule.subset_span ht)
  have h1S : (1 : K) ∈ nonUnits S := by
    rw [← (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).nonU_add hS]
    exact Submodule.span_mono hsub hnot
  exact h1S.2 ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩

theorem frameList_pullback (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : ListPullbackAlongDominant K F X π := by
  intro hS ff V V' La hL hV' hdom
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  obtain ⟨WV, hWV, hVWV, hWVdom⟩ := exists_ambientVariety_of_isFrameOpen ff hL.1
  obtain ⟨WV', hWV', hV'WV', -⟩ := exists_ambientVariety_of_isFrameOpen ff hV'

  have hpullA : ∀ (A₀ : Subalgebra k K) (g : K) (a : Fin La.length), spec A₀ ⊆ V →
      (∀ R ∈ spec A₀, La.divisor a R = spanIn R {g}) → ∀ S : Subalgebra k K, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S → A₀ ≤ S →
      pullback V (La.divisor a) S = spanIn S {g} := by
    intro A₀ g a hA₀V hg S hSl hle
    obtain ⟨R₀, ⟨hR₀, hdS⟩, -⟩ := hB.centre hSl hle
    rw [pull_eq_of_dominates hWV hVWV.1 _ hSl (hA₀V hR₀) hdS, hg R₀ hR₀, spanIn_spanIn hdS.1]
  refine ⟨⟨hV', fun a => ⟨?_, ?_, (hL.2 a).2.2⟩⟩, ?_⟩
  ·
    intro R' hR'
    obtain ⟨R, hR, hdR⟩ := hdom R' hR'
    obtain ⟨A₀, hA₀, hRA₀, hA₀V, g, hg0, hg⟩ := (hL.2 a).1 R hR
    have hA₀R' : A₀ ≤ R' := (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.le_of_mem_spec hRA₀).trans hdR.1
    have hO : IsOpenSubspace (V' ∩ {R'' | R'' ∈ WV' ∧ A₀ ≤ R''}) WV' :=
      hVar.inter hV'WV' (hVar.above hWV' hA₀.1).1
    obtain ⟨A₁, hA₁, hR'A₁, hA₁s⟩ := hO.2 R' ⟨hR', hV'WV'.1 hR', hA₀R'⟩
    refine ⟨A₁, hA₁, hR'A₁, fun R'' hR'' => (hA₁s hR'').1, g, hg0, fun R'' hR'' => ?_⟩
    exact hpullA A₀ g a hA₀V hg R'' (hB.spec_iff.1 hR'').1
      (hA₁s hR'').2.2
  ·
    intro R'' hR'' hnot
    obtain ⟨R₁, hR₁, hd1⟩ := hdom R'' hR''
    have hR''l : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R'' := isLocalSubalgebra_of_mem_variety hWV' (hV'WV'.1 hR'')
    have hR₁l : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₁ := isLocalSubalgebra_of_mem_variety hWV (hVWV.1 hR₁)
    obtain ⟨R₂, hR₂, hd2⟩ := hWVdom R₁ (hVWV.1 hR₁)
    have hz := (hL.2 a).2.1 R₁ hR₁ (not_isOverResidualLocus_of_dominates ff hR''l hR₁l hR₂ hd1 hd2 hnot)
    show pullback V (La.divisor a) R'' = spanIn R'' {1}
    rw [pull_eq_of_dominates hWV hVWV.1 _ hR''l hR₁ hd1, hz, spanIn_spanIn hd1.1]
  ·
    intro A h A' htr hA' hA'V' hAA'
    refine ⟨⟨hA', hA'V', fun a => ⟨(htr.2.2 a).1, fun R'' hR'' => ?_⟩⟩, ?_⟩
    · exact hpullA A (h a) a htr.2.1 (htr.2.2 a).2 R'' (hB.spec_iff.1 hR'').1
        (hAA'.trans (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.le_of_mem_spec hR''))
    · intro x hx
      refine ⟨?_, hx.2⟩
      have hle : Statement.mapToExtension K A ≤ Statement.mapToExtension K A' := Subalgebra.map_mono hAA'
      letI : Algebra (Statement.mapToExtension K A) (Statement.mapToExtension K A') := (Subalgebra.inclusion hle).toAlgebra
      haveI : IsScalarTower (Statement.mapToExtension K A) (Statement.mapToExtension K A') E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact IsIntegral.tower_top (A := Statement.mapToExtension K A') (hx.1 : IsIntegral (Statement.mapToExtension K A) x)

end Foliation.AllRanks.Global.LocalGoodness
