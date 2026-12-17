import Foliation.AllRanks.Local.FrameFreeCharts.BlowupDescent

namespace Foliation.AllRanks.Local.FrameFreeCharts
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Curves.GlobalStep

universe u

theorem existsGaloisStableBlowupOverChart_of_normalizedBlowupDescends (hG : NormalizedBlowupDescends.{u}) : ExistsGaloisStableBlowupOverChart.{u} := by
  intro k K _ _ _ _ W hW β hβ w hwL A hA hAW hcen L _ _ _ _ _ _ At hAt S hSloc hSfrac Co r x' α s hCo hx'
    hSint hAtS h2 h3 h4 h5 h6
  have := perfectBaseField_of_charZero' k
  have hAAt : ∀ a ∈ A, algebraMap K L a ∈ At := fun a ha => by
    rw [← SetLike.mem_coe, hAt]; exact algebraMap_mem_integralClosureInField A ha
  obtain ⟨Sβ, hSβfin, hSβA, -, hSβ⟩ := hβ A hA hAW
  have hSβsec : ∀ g ∈ Sβ, g ∈ A ∧ ∀ R ∈ spec A, g ∈ β R := fun g hg =>
    ⟨hSβA hg, fun R hR => by rw [hSβ R hR]; exact Submodule.subset_span hg⟩
  have h5' : ∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c := fun g hg =>
    h5 g (hSβA hg) (hSβsec g hg).2
  obtain ⟨vt, hv1, hvS, hvmul, hvnon, hvA⟩ := h6

  have hvg : ∃ g ∈ Sβ, vt (algebraMap K L g) ≠ 0 := by
    obtain ⟨⟨hwRW, h1β, -⟩, -⟩ := hwL
    obtain ⟨R0, hR0, hcR0⟩ := hcen
    have hwA : w.R ∈ spec A :=
      Localizations.mem_spec_trans hR0 (((ChartProperties.normalVarietyProperties k).gen hW (hAW hR0)).2 ⟨hwRW, hcR0.1⟩)
    have hAw : A ≤ w.R := Localizations.le_of_mem_spec hwA
    change (1 : K) ∈ β w.R at h1β
    rw [hSβ _ hwA] at h1β
    by_contra hno
    simp only [not_exists, not_and, ne_eq, not_not] at hno
    have hsub : Sβ ⊆ nonUnits w.R := fun g hg => by
      refine ⟨hAw (hSβA hg), ?_⟩
      have h0 : w.v g = 0 := by rw [← hvA g (hSβA hg)]; exact hno g hg
      exact (w.supp g (hAw (hSβA hg))).1 h0
    have h1 : (1 : K) ∈ nonUnits w.R := by
      rw [← Localizations.spanIn_nonUnits_eq ((ChartProperties.valuationPointAxioms k).loc w)]
      exact Submodule.span_mono hsub h1β
    exact h1.2 ⟨w.R.one_mem, one_ne_zero, by simp [w.R.one_mem]⟩
  have hx'S : ∀ m, x' m ∈ S := fun m => hCo _ (hx' m)
  have hws : ∀ c ∈ Co, w.v (s c) ≠ 0 := fun c hc => by
    rw [← hvA _ (h3 c hc).2.1]; exact semivaluation_denominator_ne_zero hx'S h3 h5' hv1 hvmul hvg c hc
  obtain ⟨SA, J, hSAfin, hSAA, -, ⟨M, hpw⟩, hJidl, hJeq, hJcos, hSa, hb, hc1, hc2, hc3, -, -⟩ :=
    hG k K W hW w A hA hAW hcen L At hAt S hSloc hSfrac Co r x' α s hCo hx' hSint hAtS h2 h3 h4 Sβ hSβfin hSβA h5'
      hws ⟨vt, hv1, hvS, hvmul, hvnon, hvA⟩
  have hcosA : IsCosupportedIn (spec A) (fun R => spanIn R SA) (pullback W β) := by
    intro R hR
    rw [(ChartProperties.idealSheafAxioms k).pull_self hW hβ (hAW hR), hSβ R hR]
    intro z hz
    have hAR : A ≤ R := Localizations.le_of_mem_spec hR
    refine ⟨mem_of_mem_spanIn_of_subset R (fun x hx => hAR (hSβA hx)) hz, M, ?_⟩
    have hz' : z ^ M ∈ Submodule.span R Sβ ^ M := Submodule.pow_mem_pow _ hz _
    rw [Submodule.span_pow] at hz'
    refine (Submodule.span_le.2 ?_) hz'
    intro y hy
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 hy
    rw [List.prod_ofFn]
    exact Submodule.subset_span (Localizations.mem_span_of_le hAR (hpw (fun i => (f i : K)) fun i => Submodule.subset_span (f i).2))
  refine ⟨algebraMap K L '' SA, J, hSAfin.image _, ?_, ?_, ⟨M, ?_⟩, hJidl, hJcos β hβ hcosA, hSa, hb, hc1, hc2, hc3⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hAAt a (hSAA ha)
  · rintro σ _ ⟨a, ha, rfl⟩
    rw [AlgEquiv.commutes]; exact Submodule.subset_span ⟨a, ha, rfl⟩
  · intro f hf
    refine algebraMap_mem_span_image_of_mem_spanIn A At hAAt (hpw f fun i => ?_)
    exact Localizations.mem_spanIn_iff_forall_mem_spec.2 fun R hR => by rw [← hSβ R hR]; exact (hf i).2 R hR

theorem existsGaloisStableBlowupOverChart_via_general : ExistsGaloisStableBlowupOverChart.{u} := existsGaloisStableBlowupOverChart_of_normalizedBlowupDescends normalizedBlowupDescends

end Foliation.AllRanks.Local.FrameFreeCharts
