import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.Domination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.existsBaseChartAtPoint_of_existsStrictChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsBaseChartAtPoint Λ p κ red s t φ := by
  intro hWB K K' _ _ _ _ _ _ _ _ F₀ N l X' W R hB hW hRW h1
  have hpK : (F₀.p : K) ≠ 0 := by rw [F₀.pe]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.natCast_ne_zero_of_natCast_ne_zero hWB.p_ne_zero
  have hpK' : (F₀.p : K') ≠ 0 := by
    rw [← map_natCast (algebraMap K K')]; exact (map_ne_zero _).2 hpK
  have hsncB : ∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R := hB.2
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R₀, hR₀, -, -, -, A, -, hRA, hd⟩ := hRW
  have hlR : IsLocalSubalgebra R := (NormalAffineChart.mem_spec_iff.1 hRA).1
  have hlR₀ : IsLocalSubalgebra (comapBase (K := K) R₀) := CubeExtension.isLocalSubalgebra_comapBase (isLocalSubalgebra_of_mem X'.F.var hR₀)
  have hpull : pullback X'.F.X X'.F.π R = spanIn R (X'.F.π R₀) := pullback_eq_spanIn_of_dominates X'.F.var X'.F.π hR₀ hlR hd
  have hex : ∃ RB ∈ F₀.X, Dominates (comapBase (K := K) R₀) RB := by
    by_contra hne
    have hp0 := X'.F.pπ R₀ hR₀
    rw [X'.piEq R₀ hR₀, X'.pEq] at hp0
    have he : {f | ∃ R ∈ F₀.X, Dominates (comapBase (K := K) R₀) R ∧ f ∈ F₀.π R} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R₂, hR₂, hd₂, -⟩
      exact hne ⟨R₂, hR₂, hd₂⟩
    unfold pullToExtension at hp0
    rw [he, Set.image_empty] at hp0
    apply hpK'
    simpa [spanIn, Submodule.span_empty] using hp0
  obtain ⟨RB, hRB, hdB⟩ := hex
  have hπR₀ : X'.F.π R₀ = spanIn R₀ (algebraMap K K' '' F₀.π RB) := by
    rw [X'.piEq R₀ hR₀]
    unfold pullToExtension
    congr 2
    ext f
    constructor
    · rintro ⟨R₂, hR₂, hd₂, hf⟩
      rwa [eq_of_dominates_of_dominates F₀.var hlR₀ hR₂ hRB hd₂ hdB] at hf
    · intro hf; exact ⟨RB, hRB, hdB, hf⟩
  have h1B : (1 : K) ∉ F₀.π RB := fun h => h1 (by
    rw [hpull, hπR₀]
    exact Submodule.subset_span (Submodule.subset_span ⟨1, h, map_one _⟩))
  have hpB := pullback_eq_of_mem F₀.var F₀.idl hRB
  obtain ⟨c₀, hc₀, -⟩ := hZ p κ red e m s t φ hWB K 0 F₀ F₀.X F₀.X RB (isBlowupModel_self F₀.toEquivariantBoundaryVariety) (isOpenSubspace_self F₀.var) hRB
    (by unfold IsStrictNormalCrossingsPrincipal IsSncAt; rw [hpB]; exact hsncB RB hRB) (by rw [hpB]; exact h1B)
  let cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X :=
    { c₀ with pi := fun R' hR' => by rw [← pullback_eq_of_mem F₀.var F₀.idl (c₀.sub hR')]; exact c₀.pi R' hR' }
  have hπB : F₀.π RB = spanIn RB {(((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A)) : K)} := by
    rw [← hpB]; exact c₀.pi RB hc₀
  have hARB : c₀.A ≤ RB := (NormalAffineChart.mem_spec_iff.1 hc₀).2.1
  have ha : ∀ a ∈ c₀.A, algebraMap K K' a ∈ R := fun a h => hd.1 (hdB.1 (hARB h))
  have hb : pullback X'.F.X X'.F.π R =
      spanIn R {algebraMap K K' (((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A)) : K)} := by
    rw [hpull, hπR₀, hπB]
    have hin : spanIn R₀ (algebraMap K K' '' spanIn RB {(((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A)) : K)}) =
        spanIn R₀ {algebraMap K K' (((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A)) : K)} := by
      apply spanIn_eq_singleton_of_subset
      · exact ⟨_, mem_spanIn_singleton.2 ⟨1, one_mem _, (one_mul _).symm⟩, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton.1 hx
        exact mem_spanIn_singleton.2 ⟨algebraMap K K' c, hdB.1 hc, map_mul _ _ _⟩
    rw [hin]
    apply spanIn_eq_singleton_of_subset
    · exact mem_spanIn_singleton.2 ⟨1, one_mem _, (one_mul _).symm⟩
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton.1 hx
      exact mem_spanIn_singleton.2 ⟨c, hd.1 hc, rfl⟩
  refine ⟨cB, ha, hb, ?_⟩
  intro i hi
  obtain ⟨m, hm⟩ : ∃ m, c₀.C.α i = m + 1 := ⟨c₀.C.α i - 1, by have := c₀.C.α_pos i hi; omega⟩
  let e' : c₀.A := c₀.xA i ^ m * ∏ j ∈ Finset.univ.erase i, c₀.xA j ^ c₀.C.α j
  have hfac : (∏ j, c₀.xA j ^ c₀.C.α j) = c₀.xA i * e' := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hm, pow_succ]
    ring
  have hfacK : (((∏ j, c₀.xA j ^ c₀.C.α j : c₀.A)) : K) = ((c₀.xA i : c₀.A) : K) * (e' : K) := by
    rw [hfac]; rfl
  have hx0 : ((c₀.xA i : c₀.A) : K) ≠ 0 := by
    intro h0
    have hg0 : (((∏ j, c₀.xA j ^ c₀.C.α j : c₀.A)) : K) = 0 := by rw [hfacK, h0, zero_mul]
    have hpB' := F₀.pπ RB hRB
    rw [hπB, hg0] at hpB'
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.1 hpB'
    exact hpK (by rw [hc, mul_zero])
  refine ⟨ha _ (c₀.xA i).2, (map_ne_zero _).2 hx0, ?_⟩
  rw [hb]
  intro f hf
  obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton.1 hf
  refine ⟨mul_mem hc (ha _ (∏ j, c₀.xA j ^ c₀.C.α j).2), 1, ?_⟩
  rw [pow_one]
  refine mem_spanIn_singleton.2 ⟨c * algebraMap K K' (e' : K), mul_mem hc (ha _ e'.2), ?_⟩
  show c * algebraMap K K' (((∏ j, c₀.xA j ^ c₀.C.α j : c₀.A)) : K) = _
  rw [hfacK, map_mul]
  ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
