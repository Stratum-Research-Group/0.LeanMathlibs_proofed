import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CoeffStableSubfield
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormallyUnramifiedOrderIdeal
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
namespace SeparableCoeffSubfield
open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoefficientStableSubfields
variable {K : Type u} [Field K]

theorem isSeparable_subfield_of_minpoly_coeff_mem {M : Type u} [Field M] [Algebra M K] (F : Subfield K) (s : K) (hs : IsSeparable M s)
    (hF : ∀ n, algebraMap M K ((minpoly M s).coeff n) ∈ F) : IsSeparable F s := by
  have hl : (minpoly M s).map (algebraMap M K) ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, hF n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hl
  replace hq : q.map F.subtype = (minpoly M s).map (algebraMap M K) := hq
  have hqs : q.Separable := by
    rw [← Polynomial.separable_map F.subtype, hq, Polynomial.separable_map]
    exact hs
  have hq0 : Polynomial.aeval s q = 0 := by
    have h1 : Polynomial.aeval s q = Polynomial.eval s (q.map F.subtype) := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [h1, hq, Polynomial.eval_map_algebraMap, minpoly.aeval]
  exact hqs.of_dvd (minpoly.dvd F s hq0)

def seriesCoeffInSubfield {σ : Type} (L : Subfield K) : Subring (MvPowerSeries σ K) := (MvPowerSeries.map L.subtype).range

theorem mem_seriesCoeffInSubfield_iff {σ : Type} (L : Subfield K) (G : MvPowerSeries σ K) : G ∈ seriesCoeffInSubfield L ↔ ∀ d, coeff d G ∈ L := by
  constructor
  · rintro ⟨G, rfl⟩ d
    rw [coeff_map]; exact (coeff d G).2
  · intro h
    let G' : MvPowerSeries σ L := fun d => ⟨coeff d G, h d⟩
    refine ⟨G', ?_⟩
    ext d
    rw [coeff_map]; rfl

theorem C_mem_seriesCoeffInSubfield {σ : Type} (L : Subfield K) {a : K} (ha : a ∈ L) : (C a : MvPowerSeries σ K) ∈ seriesCoeffInSubfield L :=
  ⟨C (⟨a, ha⟩ : L), by rw [map_C]; rfl⟩

theorem X_mem_seriesCoeffInSubfield {σ : Type} (L : Subfield K) (i : σ) : (X i : MvPowerSeries σ K) ∈ seriesCoeffInSubfield L :=
  ⟨X i, by rw [map_X]⟩

variable {k : Type u} [Field k] [Algebra k K]

theorem exists_finset_mem_closure_image_of_mem_closure_range (F₀ : Subfield K) (H : Finset K)
    (hH : ∀ h ∈ H, h ∈ Subfield.closure ((F₀ : Set K) ∪ Set.range (algebraMap k K))) :
    ∃ C : Finset k, ∀ h ∈ H, h ∈ Subfield.closure ((F₀ : Set K) ∪ algebraMap k K '' (C : Set k)) := by
  classical
  have : ∀ h : H, ∃ C : Finset k, (h : K) ∈ Subfield.closure ((F₀ : Set K) ∪ algebraMap k K '' (C : Set k)) :=
    fun h => exists_finset_mem_closure_union_image F₀ (hH h h.2)
  choose Cf hCf using this
  refine ⟨Finset.univ.biUnion Cf, fun h hh => ?_⟩
  exact closure_union_image_mono F₀ (Finset.subset_biUnion_of_mem Cf (Finset.mem_univ (⟨h, hh⟩ : H))) (hCf ⟨h, hh⟩)

end SeparableCoeffSubfield
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
