import Foliation.AllRanks.Global.Stages.CoarseIdealAssembly
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution

universe u

theorem stableFieldContainingChartsExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : StableFieldContainingChartsExists Good := by
  intro hk h0 hE K halg F X π V Y CS hCP ρ n P hPr Yi sys hsys hopen v hmax hfin j e hj hjz
  haveI := halg
  have hint : ∀ x : E, IsIntegral K x := fun x => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  choose s hs using fun a => (CoarseIdeal.isEtaleChart_constructedChart K hk hCP hPr hsys a).1.1
  set S0 : Set E := ⋃ a, ((s a : Finset E) : Set E) with hS0
  set S : Set E := ⋃ x ∈ S0, {y | ∃ τ : E ≃ₐ[K] E, τ x = y} with hS
  have hS0fin : S0.Finite := Set.finite_iUnion fun a => (s a).finite_toSet
  have hSfin : S.Finite := hS0fin.biUnion fun x _ => CoarseIdeal.aut_orbit_finite_of_isIntegral K (hint x)
  have hS0S : S0 ⊆ S := fun x hx => Set.mem_biUnion hx ⟨1, rfl⟩
  have hσS : ∀ σ : E ≃ₐ[K] E, (σ : E → E) '' S ⊆ S := by
    rintro σ _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, τ, rfl⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_biUnion hx ⟨τ.trans σ, rfl⟩
  haveI : Finite S := hSfin.to_subtype
  refine ⟨IntermediateField.adjoin K S, IntermediateField.finiteDimensional_adjoin (fun x _ => hint x), ?_, ?_⟩
  · intro σ x hx
    have h1 : σ x ∈ (IntermediateField.adjoin K S).map (σ : E →ₐ[K] E) := ⟨x, hx, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    exact IntermediateField.adjoin.mono K _ _ (hσS σ) h1
  · intro a x hx
    rw [← hs a] at hx
    have h2 : ((s a : Finset E) : Set E) ⊆ (((IntermediateField.adjoin K S).restrictScalars k).toSubalgebra : Set E) :=
      fun y hy => IntermediateField.subset_adjoin K S (hS0S (Set.mem_iUnion.2 ⟨a, hy⟩))
    exact (Algebra.adjoin_le h2) hx

theorem chartIdealFinitelyGenerated {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : ChartIdealFinitelyGenerated Good := by
  intro hk h0 hE K halg F X π V Y CS hCP ρ n P hPr Yi sys hsys hopen v hmax hfin j e hj hjz
  intro a
  have het := CoarseIdeal.isEtaleChart_constructedChart K hk hCP hPr hsys a
  have hsc : IsSystemChart K (sys.charts K) (sys.chart K a) := isSystemChart_member K (sys.charts K) a
  obtain ⟨⟨I, hI⟩, hnz⟩ := hj.1.1 _ het hsc
  refine ⟨?_, hnz, ?_⟩
  · rw [hI]
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  · haveI : Algebra.FiniteType k (sys.chart K a) := (Subalgebra.fg_iff_finiteType _).1 het.1.1
    haveI : IsNoetherianRing (sys.chart K a) := Algebra.FiniteType.isNoetherianRing k _
    obtain ⟨t, ht⟩ := (IsNoetherian.noetherian I : I.FG)
    refine ⟨Subtype.val '' (t : Set (sys.chart K a)), (t.finite_toSet).image _, ?_, ?_⟩
    · rw [hI]
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, ht ▸ Ideal.subset_span hy, rfl⟩
    · rw [hI]
      rintro _ ⟨y, hy, rfl⟩
      have h1 : (Algebra.linearMap (sys.chart K a) E) y ∈
          Submodule.map (Algebra.linearMap (sys.chart K a) E) (I : Submodule (sys.chart K a) (sys.chart K a)) :=
        Submodule.mem_map_of_mem hy
      rw [← ht, Submodule.map_span] at h1
      have e : (Algebra.linearMap (sys.chart K a) E) '' (t : Set (sys.chart K a)) =
          Subtype.val '' (t : Set (sys.chart K a)) := rfl
      rw [e] at h1
      exact h1

end Foliation.AllRanks.Global.Stages

end
