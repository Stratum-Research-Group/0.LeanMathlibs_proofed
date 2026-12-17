import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdjoinTermsFG
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def inclUnits (L : FunctionFieldFormOver g B K) {r : ℕ} (e : Fin r → L.FormFieldˣ) (i : Fin r) : Kˣ := Units.map (L.incl : L.FormField →* K) (e i)

noncomputable def adjoinTermsChart (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) :
    Subalgebra g.vE.integer K :=
  Algebra.adjoin g.vE.integer (L.incl '' (A' : Set L.FormField) ∪ {f | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t, f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) q})

noncomputable def principalBoundary (K : Type u) [Field K] [Algebra g.Eb K] (ϖ : g.Eb) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K := fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K ϖ}
end

variable {kk : Type u} [Field kk]

def AdjoinedChartIsEtaleLogChart (g : RankOneBase kk) : Prop :=
  ∀ (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ)
    (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField), IsLogChartWith L A' t e z → ∀ ϖ : g.Eb, ϖ ≠ 0 → g.vE ϖ < 1 →
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (principalBoundary K ϖ) (adjoinTermsChart L A' t e) (inclUnits L e) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (L.incl ∘ z) (Fin.elim0 : Fin 0 → K) (ϖ, 0)

def DominatingPointMemAdjoinedChart (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 → ∀ S ∈ levelModel A L 𝔰,
    ∀ (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField),
    IsLogChartWith L A' t e z → S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' → (∀ x : A.K, IsIntegral (adjoinTermsChart L A' t e) x → x ∈ adjoinTermsChart L A' t e) →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (extendedIdeal L 𝔰), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R) S → R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (adjoinTermsChart L A' t e)

def logCoordCastOfRadEq {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I I' : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R I) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R I' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R I) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R I' :=
  ⟨C.r, C.c, C.d, C.m, C.e, C.t, C.y, C.W, C.hor, C.sharp, C.maxl, C.res, C.sep, C.dim, by rw [h]; exact C.bdry⟩

theorem radical_boundaryIdeal_eq_radical_principalBoundary {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {R R0 : Subalgebra g.vE.integer A.K} (hR0 : R0 ∈ A.variety) (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R0) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (A.boundaryIdeal R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (principalBoundary A.K A.F.ϖ R) := by
  have key : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (A.boundaryIdeal R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (principalBoundary A.K A.F.ϖ R) := by
    show ((Submodule.span R ((Submodule.span R {f | ∃ R0 ∈ A.F.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R0 ∧ f ∈ A.F.π R0} : Submodule R A.K) : Set A.K) :
      Submodule R A.K) : Set A.K) = ((Submodule.span R ((Submodule.span R {algebraMap g.Eb A.K A.F.ϖ} : Submodule R A.K) : Set A.K) : Submodule R A.K) : Set A.K)
    rw [Submodule.span_eq, Submodule.span_eq]
    congr 1
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro f ⟨R1, hR1, hd1, hf⟩
      rw [A.F.const R1 hR1] at hf
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hf
      exact Submodule.mem_span_singleton.2 ⟨⟨t, hd1.1 t.2⟩, rfl⟩
    · rintro f rfl
      refine Submodule.subset_span ⟨R0, hR0, hd, ?_⟩
      rw [A.F.const R0 hR0]
      exact Submodule.subset_span rfl
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical
  rw [key]

theorem goodOverLogChartPoints_of_adjoinedChart_of_dominatingPoint (g : RankOneBase kk) (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood g.vE) (hUp : AdjoinedChartIsEtaleLogChart g) (hCov : DominatingPointMemAdjoinedChart g) : GoodOverLogChartPoints g := by
  rintro A L 𝔰 hOK hM S hS ⟨A', ⟨r, s, m, t, e, z, hC⟩, hSA, -⟩ R hR hd
  have hlt : g.vE A.F.ϖ < 1 := by
    have h1 : ((g.vE A.F.ϖ : ℝ≥0) : ℝ) < 1 := by rw [A.F.nrm]; exact Real.exp_lt_one_iff.2 (by norm_num)
    exact_mod_cast h1
  have hne : A.F.ϖ ≠ 0 := by
    intro h0
    have h1 := A.F.nrm
    rw [h0, map_zero] at h1
    exact absurd h1.symm (Real.exp_pos _).ne'
  have hL := hUp g.E₀ A.K L A' r s m t e z hC A.F.ϖ hne hlt
  have hRs := hCov A L 𝔰 hOK hM S hS A' r s m t e z hC hSA hL.1.2.2 R hR hd
  obtain ⟨C, -⟩ := hCG A.K _ _ _ _ _ _ _ _ _ _ hL R hRs
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdR⟩ := hR
  exact ⟨logCoordCastOfRadEq C (radical_boundaryIdeal_eq_radical_principalBoundary A hR0 hdR)⟩

end Desingularization.SemistableReduction.LevelIdeals
