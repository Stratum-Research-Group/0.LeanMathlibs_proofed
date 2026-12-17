import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.IntegralAlmostInvariant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace IntegralAlmostInvariant
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem norm_eq_one_of_normValuation_eq_one {x : Ω} (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω x = 1) : ‖x‖ = 1 := by
  have : ‖x‖₊ = 1 := h
  rw [← coe_nnnorm, this, NNReal.coe_one]

theorem normValuation_eq_one_of_norm_eq_one {x : Ω} (h : ‖x‖ = 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω x = 1 := by
  show ‖x‖₊ = 1
  ext; simpa using h

theorem coe_div (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (g h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) : ((g / h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) : Ω) = (g : Ω) / h :=
  map_div₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]).val g h

theorem embedding_mem_localizationAtCenter_map (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hBK : ∀ x ∈ B, x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
    (hBg : ∀ x ∈ B, ‖x‖ = 1 → Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y x) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (hf : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B) :
    Y.Q f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((B.comap ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Y.Q)) := by
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := hf
  have h1' : ‖h‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_eq_one_of_normValuation_eq_one h1
  let g' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨g, hBK g hg⟩
  let h' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨h, hBK h hh⟩
  have hF : f = g' / h' := Subtype.ext (by rw [hfe, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.coe_div])
  obtain ⟨f₀, hf₀, -, hq⟩ := hBg h hh h1'
  have hf₀' : f₀ = h' := Subtype.ext hf₀
  have hQh : ‖Y.Q h'‖ = 1 := by
    rw [← hf₀', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_eq_of_norm_sub_lt_norm (x := h) (by rw [h1']; exact hq), h1']
  exact ⟨Y.Q g', ⟨g', hg, rfl⟩, Y.Q h', ⟨h', hh, rfl⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.normValuation_eq_one_of_norm_eq_one hQh, by rw [hF, map_div₀]⟩

abbrev mappedSeriesRingAdjoinParam (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow K) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
  Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] => Y.Q f) '' {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {Y.u}

def preimageMappedSeriesRingAdjoinParam (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow K) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω where
  carrier := {x | ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (f : Ω) = x ∧ Y.Q f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.mappedSeriesRingAdjoinParam Y A}
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f * g, rfl, by rw [map_mul]; exact mul_mem hf hg⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, rfl, by rw [map_add]; exact add_mem hf hg⟩
  algebraMap_mem' c := ⟨algebraMap k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) c, rfl, by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c⟩

theorem exists_embedding_mem_mappedSeriesRingAdjoinParam (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow K) (hSg : (A.Sg : Set Ω) ⊆ X.C₁.R) {x : Ω}
    (hx : x ∈ A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![Y.u])) : ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (f : Ω) = x ∧ Y.Q f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.mappedSeriesRingAdjoinParam Y A := by
  have hle : A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![Y.u]) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.preimageMappedSeriesRingAdjoinParam Y A := by
    refine sup_le (fun z hz => ?_) (Algebra.adjoin_le ?_)
    · have hK : z ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ (hSg hz)
      exact ⟨⟨z, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hK⟩, rfl,
        (le_sup_left : _ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.mappedSeriesRingAdjoinParam Y A) (Algebra.subset_adjoin ⟨⟨z, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hK⟩, hz, rfl⟩)⟩
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      refine ⟨⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.var_mem_adjoinParams Y⟩, rfl, ?_⟩
      rw [Y.Q_u _ rfl]
      exact (le_sup_right : _ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.mappedSeriesRingAdjoinParam Y A) (Algebra.subset_adjoin rfl)
  exact hle hx

end IntegralAlmostInvariant
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace IntegralAlmostInvariant
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem localizationAtCenter_map_embedding_eq [CompleteSpace Ω] (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow K) (hSg : (A.Sg : Set Ω) ⊆ X.C₁.R)
    (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hBaff : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) B)
    (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B = (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![Y.u])) : Set Ω)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((B.comap ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Y.Q)) = (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.mappedSeriesRingAdjoinParam Y A) : Set Ω) := by
  have hBK : ∀ x ∈ B, x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := fun x hx => (hBaff.2.2 x).2 ⟨x, hx, 1, one_mem _, (div_one x).symm⟩
  have hBc : ∀ x ∈ B, x ∈ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![Y.u])) : Set Ω) := fun x hx => by
    rw [← hB]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra B hx
  have hBg : ∀ x ∈ B, ‖x‖ = 1 → Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.IsIntegralAlmostInvariant Y x := fun x hx _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_of_mem_localizationAtCenter Y A hSg (hBc x hx)
  have hQMemLocalizationAtCenter : ∀ g' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (g' : Ω) ∈ B → Y.Q g' ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.mappedSeriesRingAdjoinParam Y A) := by
    intro g' hg'
    obtain ⟨x, hx, y, hy, hy1, hge⟩ := hBc _ hg'
    obtain ⟨fx, hfx, hQx⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.exists_embedding_mem_mappedSeriesRingAdjoinParam Y A hSg hx
    obtain ⟨fy, hfy, hQy⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.exists_embedding_mem_mappedSeriesRingAdjoinParam Y A hSg hy
    obtain ⟨f₀, hf₀, -, hq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.isIntegralAlmostInvariant_of_mem_localizationAtCenter Y A hSg (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra _ hy)
    have hf₀' : f₀ = fy := Subtype.ext (hf₀.trans hfy.symm)
    have hy1' : ‖y‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_eq_one_of_normValuation_eq_one hy1
    have hQy1 : ‖Y.Q fy‖ = 1 := by
      rw [← hf₀', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_eq_of_norm_sub_lt_norm (x := y) (by rw [hy1']; exact hq), hy1']
    have hG : g' = fx / fy := Subtype.ext (by rw [hge, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.coe_div, hfx, hfy])
    exact ⟨Y.Q fx, hQx, Y.Q fy, hQy, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.normValuation_eq_one_of_norm_eq_one hQy1, by rw [hG, map_div₀]⟩
  ext z
  constructor
  · rintro ⟨g₁, hg₁, h₁, hh₁, hw, rfl⟩
    obtain ⟨g', hg', rfl⟩ := Subalgebra.mem_map.mp hg₁
    obtain ⟨h', hh', rfl⟩ := Subalgebra.mem_map.mp hh₁
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.localizationAtCenter_subset_centerSubalgebra _ ⟨_, hQMemLocalizationAtCenter g' hg', _, hQMemLocalizationAtCenter h' hh', hw, rfl⟩
  · intro hz
    have hle : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.mappedSeriesRingAdjoinParam Y A ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((B.comap ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Y.Q)) := by
      refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
      · rintro _ ⟨f, hf, rfl⟩
        refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.embedding_mem_localizationAtCenter_map Y B hBK hBg f ?_
        rw [hB]
        exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![Y.u])) hf)
      · rintro _ rfl
        have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.embedding_mem_localizationAtCenter_map Y B hBK hBg ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.var_mem_adjoinParams Y⟩ (by
          rw [hB]
          exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![Y.u]) ≤ A.Sg ⊔ _)
            (Algebra.subset_adjoin ⟨0, rfl⟩)))
        rwa [Y.Q_u _ rfl] at h
    obtain ⟨g, hg, h, hh, hw, rfl⟩ := hz
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.localizationAtCenter_subset_centerSubalgebra _ ⟨g, hle hg, h, hle hh, hw, rfl⟩

end IntegralAlmostInvariant
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
