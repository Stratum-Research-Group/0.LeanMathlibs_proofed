import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ClosenessOfMonomialBound
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem hasGroupLaw_of_isCompatibleFamilyMap [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)))
    (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hLH : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (hLF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationIsLocalIdempotent k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (hEps : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExpNegEpsBoundedMonotoneTendsToOne k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hCor : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NearPointExtendsToField k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBoundFor p K a FF ℓA) (hBQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallLemmaAcrossValuationsFor p K a FF ℓA)
    (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1)
    (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hE₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange) (hF₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsFull (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange) (hcap : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasGroupLawApproximation X)
    (t : Fin n) (Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsCompatibleFamilyMap Y t Φ₁) : Φ₁.HasGroupLaw := by
  obtain ⟨c, a'₀, a''₀, P₁, P₂, P₃, C, j', j'', jm, ϖ, hcR, hgs, -, hCC2, hiso, hfix, hj'', hja, hQ0, hgC1,
    hgC, -, hϖ, hϖθ, hlt, hcoord⟩ := hcap t
  refine ⟨Fin.append (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y (c i)) 0, fun i => ?_, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_restrictToBase_le_and_sub_lt Y hY (c i) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X (hcR i))).1
    | right i =>
      rw [Fin.append_right]; simp
  obtain ⟨S', Pt, hS', hPt, hPtK, hid⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.exists_isCentredPoint_identifying_translates hP1 hLH hLF Y hY hga hg1 hC c a'₀ a''₀ P₁ P₂ P₃ C j' j'' jm
    hcR hgs hCC2 hiso hfix hj'' hja hQ0 hgC1 hgC a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3
  obtain ⟨j₁, hj₁i, hj₁K, -, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂i, hj₂K, -, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃i, hj₃K, -, hQ₃⟩ := h3
  have hQ₁' : ∀ f, Q₁ f = j₁ (Φ₁.g f) := fun f => by rw [hQ₁ f]; simp
  have hQ₂' : ∀ f, Q₂ f = j₂ (Φ₁.g f) := fun f => by rw [hQ₂ f]; simp
  have hQ₃' : ∀ f, Q₃ f = j₃ (Φ₁.g f) := fun f => by rw [hQ₃ f]; simp
  have h₂ : ∀ z, ‖Q₂ z‖ = ‖(z : Ω)‖ := fun z => by rw [hQ₂', hj₂i, Φ₁.iso]
  have hu₂ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₂ z = Y.u := fun z hz => by
    rw [hQ₂', hz, hC.1, ← hz, hj₂K z, hQ₁', hz, hC.1, ← hz, hj₁K z]; rfl
  have hu₃ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₃ z = Y.u := fun z hz => by
    rw [hQ₃', hz, hC.1, ← hz, hj₃K z]; rfl
  have hlt' : ∀ x : K, (x : Ω) ∈ X.C₁.R → ‖Q₃ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x) - Q₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x)‖ < 1 := by
    intro x hx
    obtain ⟨y₂, y₃, hy₂, hy₃, e₂, e₃⟩ := hid x hx
    rw [e₂, e₃, norm_sub_rev, ← map_sub]
    refine (hPt.1 _).2 ?_
    rw [Subalgebra.coe_sub, hy₂, hy₃]
    exact hlt x hx
  have hco' : ∀ i (x ν : K), (x : Ω) = X.C₁.coord i → (ν : Ω) = X.C₁.logScale i →
      ‖Q₃ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x) - Q₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x)‖ ≤ X.θ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ν‖ := by
    intro i x ν hx hν
    have hxR : (x : Ω) ∈ X.C₁.R := by rw [hx]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coord_mem_ring X.C₁ i
    obtain ⟨y₂, y₃, hy₂, hy₃, e₂, e₃⟩ := hid x hxR
    have hD : ((y₂ - y₃ : S') : Ω) / (ϖ * X.C₁.logScale i) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ (Fin.append a'₀ a''₀)) := by
      rw [Subalgebra.coe_sub, hy₂, hy₃]
      exact hcoord i x hx
    have hb := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.norm_apply_le_monomialBound_mul_norm_logScale Y hY S' Pt hS' hPt hPtK ϖ hϖ hϖθ i ν hν (y₂ - y₃) hD
    rw [e₂, e₃, norm_sub_rev, ← map_sub]
    exact hb
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isClose_of_norm_sub_le_monomialBound hw hEps hCor hJ hBQ Y hY hE₁ hF₁ Q₂ Q₃ h₂ hu₂ hu₃ hlt' hco'

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
