import Desingularization.SemistableReduction.StableCharts.StandingHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ProductChartPushforward

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_pushedValuation_of_isCompatibleGroupFamily (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (hg : IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hF : ∀ t, ∃ Φ₁, IsCompatibleGroupFamily Y t Φ₁) (hTh : ∃ Θp, IsTransportFamily Y Θp) (hτ : ∃ τ, IsTorusOfUnit Y τ)
    (hfull : IsFullValuation (normValuation _) Y.Q.fieldRange) :
    ∃ Z : PushedValuation X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c := by
  choose F hF using hF
  obtain ⟨Θp, hΘ⟩ := hTh
  obtain ⟨τ, hτ⟩ := hτ
  refine ⟨{
    u := Y.u
    ru := Y.ru
    s' := Y.s'
    c := Y.c
    ru_pos := Y.ru_pos
    ru_lt := Y.ru_lt
    ru_gt := Y.ru_gt
    indep := Y.indep
    gauss := Y.gauss
    Q := Y.Q
    Q_u := Y.Q_u
    Q_eq := Y.Q_eq
    FF₁ := F
    Θp := Θp
    τ := τ
    gauss₁ := hg
    families_apply_generator_eq := ⟨fun t => (hF t).1, hΘ.1⟩
    ind := fun S hS π hπ hQ ha t f hf f' => (hF t).2.1 S hS π hπ hQ ha f hf f'
    ind' := fun Qa h1 h2 t f h hf hh => (hF t).2.2.1 Qa h1 h2 f h hf hh
    Θp_eq := hΘ.2.1
    τ_eq := hτ.1
    grp := ⟨fun t => (hF t).2.2.2, hΘ.2.2, hτ.2⟩
    full := hfull
    cor_lt := hY.2.2.1
    rank_eq := hY.2.2.2.1 }, rfl, rfl, rfl, rfl⟩

end
end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
