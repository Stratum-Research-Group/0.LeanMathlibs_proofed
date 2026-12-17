import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_pushedValuationWithFamilies_of_isCompatibleFamily (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg : IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hF : ∀ t, ∃ Φ₁, IsCompatibleFamily Y t Φ₁) (hTh : ∃ Θp, FixesParameterActsByTransition Y Θp) (hτ : ∃ τ, IsTorusForParameter Y τ)
    (hfull : IsFull (normValuation _) Y.Q.fieldRange) :
    ∃ Z : PushedValuationWithFamilies X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c := by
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
    pushedFamilies_apply_gaussVariable_eq := ⟨fun t => (hF t).1, hΘ.1⟩
    ind := fun S hS π hπ hQ ha t f hf f' => (hF t).2.1 S hS π hπ hQ ha f hf f'
    ind' := fun Qa h1 h2 t f h hf hh => (hF t).2.2.1 Qa h1 h2 f h hf hh
    Θp_eq := hΘ.2.1
    τ_eq := hτ.1
    grp := ⟨fun t => (hF t).2.2.2, hΘ.2.2, hτ.2⟩
    full := hfull
    cor_lt := hY.2.2.1
    rank_eq := hY.2.2.2.1
    vff := hY.2.2.2.2.1
    lnk := by
      obtain ⟨ρ, hρ, h⟩ := hY.2.2.2.2.2.1
      obtain ⟨B, hB, hR⟩ := X.G₁
      refine ⟨ρ, hρ, fun c hc => h c ?_⟩
      have hc' : (c : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ centerLocalization (normValuation _) B := ⟨c, hB.1.1 c hc, 1, one_mem _, by simp, by simp⟩
      rw [← hR] at hc'
      exact (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 hc') }, rfl, rfl, rfl, rfl⟩

end
end PushedFamilies
end Desingularization.LogResolution.PushedBall
