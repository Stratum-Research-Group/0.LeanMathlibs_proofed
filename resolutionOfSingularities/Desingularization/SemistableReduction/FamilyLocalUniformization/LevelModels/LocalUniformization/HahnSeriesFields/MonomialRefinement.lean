import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.AffineRingOfChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem fg_adjoin_union_of_finite (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hA : A.FG) (t₁ t₂ t₃ : Set Ω) (h₁ : t₁.Finite)
    (h₂ : t₂.Finite) (h₃ : t₃.Finite) : (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((A : Set Ω) ∪ t₁ ∪ t₂ ∪ t₃)).FG := by
  rw [union_assoc, union_assoc, Algebra.adjoin_union, Algebra.adjoin_eq]
  exact hA.sup (Subalgebra.fg_def.2 ⟨_, h₁.union (h₂.union h₃), rfl⟩)

def IsMonomialRefinement {K : IntermediateField k Ω} (C₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) {jT : ℕ} (T : Fin jT → Ω)
    {K' : IntermediateField k Ω} (Φ : Finset (k × (Fin C₀.r ⊕ Fin jT → ℤ))) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K') : Prop :=
  ∃ Z₁ : Finset Ω,
    (∀ i, ∃ (γ : k) (a : Fin C₀.r ⊕ Fin jT → ℤ), γ ≠ 0 ∧ C.x i = algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a) ∧
    (∀ z ∈ Z₁, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z = 1 ∧ ∃ (γ : k) (a : Fin C₀.r ⊕ Fin jT → ℤ), γ ≠ 0 ∧
      z = algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a) ∧
    (C.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
      ((A₂ : Set Ω) ∪ range T ∪ insert C.x0 (range C.x) ∪ (Z₁ : Set Ω))) ∧
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K' (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
      ((A₂ : Set Ω) ∪ range T ∪ insert C.x0 (range C.x) ∪ (Z₁ : Set Ω))) ∧
    C.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T)) ∧ C₀.R ≤ C.R ∧
    (∀ e a, e ∈ C₀.R → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω e = 1 → C.IsMonomial (e * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a)) ∧
    ∀ m ∈ Φ, m.1 ≠ 0 → ∀ e, e ∈ C₀.R → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω e = 1 → C.IsAdaptedMonomial (e * (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) m.2))

theorem isMonomialRefinement_of_monomialBasisChange {K : IntermediateField k Ω} (C₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hA₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K A₂) (hC₀ : (C₀.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂) {jT : ℕ} {T : Fin jT → Ω}
    (D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C₀.x T) (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)
    {K' : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K') {θN : Ω}
    (hCR : C.R = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert θN (insert D.complementaryVar (range (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D))))))
    (hxy : C.HasParameters D.boundaryVar C₀.y) (hpi : C.HasPiAndComplementaryParameter D.π' D.complementaryVar) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsFullCoordinatesAndVariables C₀ D)
    {θ : Ω} {G : Polynomial Ω} (hstd : C₀.IsStandardEtalePresentation θ G) {N : ℕ} (hθ : θN = D.prodUnitVars ^ N * θ)
    (Φ : Finset (k × (Fin C₀.r ⊕ Fin jT → ℤ)))
    (hΦ : ∀ m ∈ Φ, m.1 ≠ 0 → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) m.2) < 1 → D.IsUniformizerMultiple m.1 m.2) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsMonomialRefinement C₀ A₂ T Φ C := by
  have hReq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ring_eq_localizationAtCenter_affineRingOfChart C₀ D hCR hxy hpi hF hstd hθ A₂ hC₀
  have hZ : (((finite_range D.unitVar).toFinset : Finset Ω) : Set Ω) = range D.unitVar := Set.Finite.coe_toFinset _
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart at hReq
  rw [← hZ] at hReq
  have hle := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ring_le_of_isFullCoordinatesAndVariables C₀ D hCR hF hstd hθ
  refine ⟨(finite_range D.unitVar).toFinset, fun i => ?_, fun z hz => ?_, hReq,
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isAffineModel_of_fg C _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.fg_adjoin_union_of_finite A₂ hA₂.1 _ _ _ (finite_range T) ((finite_range C.x).insert _)
      (Finset.finite_toSet _)) hReq, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.hasMonomialDenominatorsOver_sup_adjoin_params C₀ D hu hCR hxy hpi hF hstd hθ A₂ hC₀, hle,
    fun e a he he1 => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isMonomial_mul_laurentMonomial C₀ D hCR hxy e (hle he) he1 a,
    fun m hm hm0 e he he1 => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isAdaptedMonomial_mul_const_laurentMonomial C₀ D hCR hxy e (hle he) he1 hm0 m.2 (hΦ m hm hm0)⟩
  · have hxy' := hxy
    obtain ⟨hr, -, hx, -⟩ := hxy'
    exact ⟨_, _, D.hsc _, hx i⟩
  · rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨l, rfl⟩ := hz
    exact ⟨D.valuation_unitVar l, _, _, D.hsz l, rfl⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
