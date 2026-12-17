import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CenteredPointLocalHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {M : ℕ}

theorem nonempty_henselizationSubalgebra_sup_adjoin (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hLF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationIsLocalIdempotent k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) {b : Fin M → Ω}
    (hgb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val b 1) : Nonempty (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.HenselizationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b))) := by
  obtain ⟨C', hC'R, -⟩ := hP1 K C M b hgb
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.nonempty_henselizationSubalgebra hLF C' hC'R

theorem coe_henselizationSubalgebra_eq_localHenselization {C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K} {b : Fin M → Ω} (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.HenselizationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b))) :
    (H.S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C b) := by
  rw [H.coe, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.localHenselization_centerSubalgebra]

noncomputable def basePointValue (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (x : K) : Y.Q.fieldRange := ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y x, AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩

theorem aut_restrictToBase_eq_of_isCompatibleFamilyMap (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) {t : Fin n} {Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)} (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsCompatibleFamilyMap Y t Φ₁)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π)
    (z : K) (z' : S) (hz : (z' : Ω) = (FF t).g z) : Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y z) = π z' := by
  obtain ⟨B, hBaff, hRB⟩ := X.C₁.aff
  obtain ⟨n₀, hn, d₀, hd, hzd⟩ := (hBaff.2.2 (z : Ω)).1 z.2
  have hcen : ∀ y ∈ B, y ∈ X.C₁.R := fun y hy => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩
  have hn1 := hcen n₀ hn
  have hd1 := hcen d₀ hd
  have hSm : ∀ y ∈ X.C₁.R, (FF t).g y ∈ S := fun y hy => by
    rw [← SetLike.mem_coe, hS]; exact (X.g_mem t y hy).1
  have key : ∀ (y : K) (hy : (y : Ω) ∈ X.C₁.R), Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y y) = π ⟨(FF t).g y, hSm _ hy⟩ := fun y hy =>
    (hC.2.1 S hS π hπ.1 hπ.2.1 hπ.2.2 (IntermediateField.inclusion le_sup_left y) hy ⟨(FF t).g y, hSm _ hy⟩).1 rfl
  by_cases hd0 : d₀ = 0
  · have hz0 : z = 0 := Subtype.ext (by rw [hzd, hd0, div_zero]; rfl)
    have hz0' : z' = 0 := Subtype.ext (by rw [hz, hz0]; simp)
    simp [hz0, hz0']
  · let nK : K := ⟨n₀, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hn1⟩
    let dK : K := ⟨d₀, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hd1⟩
    have hzK : z * dK = nK := Subtype.ext (by simp [nK, dK, hzd, div_mul_cancel₀ _ hd0])
    have hdK : dK ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
    have e1 : z' * ⟨(FF t).g d₀, hSm _ hd1⟩ = ⟨(FF t).g n₀, hSm _ hn1⟩ := Subtype.ext (by
      simp only [Subalgebra.coe_mul]; rw [hz, ← map_mul]; congr 1; exact congrArg Subtype.val hzK)
    have a1 := congrArg π e1
    rw [map_mul] at a1
    have kn := key nK hn1
    have kd := key dK hd1
    have hne : Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y dK) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ Φ₁.g.injective]
      exact fun h => hdK ((map_eq_zero_iff (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y) (RingHom.injective (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω))).1 h)
    have : Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y z) * Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y dK) = π z' * Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y dK) := by
      rw [← map_mul, ← map_mul, hzK, kn, kd]; exact a1.symm
    exact mul_right_cancel₀ hne this

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
