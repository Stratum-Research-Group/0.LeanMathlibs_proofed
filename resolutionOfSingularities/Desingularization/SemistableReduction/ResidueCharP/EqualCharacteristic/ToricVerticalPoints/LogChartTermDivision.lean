import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.VerticalStrataFinite
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
universe u
namespace VerticalUnits
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.GeneratedFaces
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma exists_term_isUnitIn_div_of_isLogChart (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : LogCharts.IsLogChart π A e Q y W a₀) {η : Subalgebra vk.integer K} (hη : η ∈ spec A) (hv : IsVertical η) {m : K} (hm : m ∈ monomials π η) :
    ∃ a ∈ Q, a.1 ≠ 0 ∧ IsUnitIn η (m / monomialTerm e a) := by
  have hPt : IsPoint η := ⟨A, hL.1, hη⟩
  obtain ⟨C, φ, -, -, hCQ, -⟩ := hCG K π A r c d e Q y W a₀ hL η hη hv
  obtain ⟨b, hb, hb0, hbU⟩ := hMonomialEqUnitMulTerm K π η hPt C m hm
  obtain ⟨a, ha, f, hf, ha1, hf1, hfU, haU⟩ := hCQ b hb hb0
  have hc0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e hb0
  have ha0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e ha1
  have hf0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hf1
  refine ⟨a, ha, ha1, ?_⟩
  have h1 := isUnitIn_div (isUnitIn_mul hbU haU) hfU
  have h2 : m / monomialTerm C.e b * (monomialTerm C.e b * monomialTerm e f / monomialTerm e a) / monomialTerm e f = m / monomialTerm e a := by
    field_simp
  rwa [h2] at h1

end
end VerticalUnits
end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
