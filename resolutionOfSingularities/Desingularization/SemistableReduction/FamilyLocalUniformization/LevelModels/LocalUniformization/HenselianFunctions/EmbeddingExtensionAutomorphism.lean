import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.HenselizationOfGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem map_embedding_eq_extension_aut_of_comp_eq (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (hSinv : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π) (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) (hQa_a : ∀ i, Qa ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q)
    (σ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω) (hσR : ∀ z : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, σ₁ ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z z.2⟩ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily X t S hS π z)
    (g₁ : Ω ≃ₐ[k] Ω) (hg₁ : ∀ x, g₁ (Qa x) = σ₁ x) :
    ∀ (Qa' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a →ₐ[k] Ω),
      (∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a), (f : Ω) = f' → Qa' f' = Y.Q f) →
      (∀ i (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a), (f' : Ω) = a i → Qa' f' = a i) →
      ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a), (f : Ω) ∈ K → (FF t).g f = h → g₁ (Y.Q f) = Qa' h := by
  intro Qa' hQ1 hQ2 f h hfK hfh
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have hQQ : Qa'.comp (IntermediateField.inclusion hle) = Qa := by
    refine Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.ext_of_eq_on_tuple (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams le_rfl (fun x => ?_) (fun i => ?_)
    · rw [AlgHom.comp_apply, hQK]
      exact hQ1 (IntermediateField.inclusion le_sup_left x) _ rfl
    · rw [AlgHom.comp_apply, hQa_a]
      exact hQ2 i _ rfl
  have hu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val ![Y.u] ![Y.ru] := by
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    simp only [Function.comp_def, Fin.append_left] at this
    exact this
  have hh : (h : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) := by
    rw [← hfh, ← (FF t).hens_eq]
    exact ⟨f, Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.self_subset_henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) _ ((le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) hfK), rfl⟩
  have hz : (h : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ⊔ adjoin k (range ![Y.u]) :=
    (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) (le_sup_right.trans le_sup_left) :
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ⊔ adjoin k (range ![Y.u])) h.2
  have hKa : (h : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_henselization_of_isGaussTuple Y.ru_pos hu hz hh
  have e2 : Qa' h = Qa ⟨h, hKa⟩ := by rw [← hQQ]; rfl
  have e1 : Y.Q f = Qa (IntermediateField.inclusion le_sup_left (⟨f, hfK⟩ : K)) := by
    rw [hQK]; exact congrArg Y.Q (Subtype.ext rfl)
  rw [e1, hg₁, e2]
  have hfa : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a := (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) hfK
  obtain ⟨y, hy, z, hzR, hz0, hfyz⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_eq_div_of_mem_adjoinParams X f hfa
  have ex0 : IntermediateField.inclusion le_sup_left (⟨f, hfK⟩ : K) = (⟨f, hfa⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) := rfl
  have ex1 : (⟨f, hfa⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) * ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z hzR⟩ = ⟨y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X y hy⟩ := Subtype.ext (by
    rw [IntermediateField.coe_mul]; show (f : Ω) * z = y; rw [hfyz, div_mul_cancel₀ _ hz0])
  rw [ex0]
  have hσy : σ₁ ⟨y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X y hy⟩ = π ⟨(FF t).g y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS y hy⟩ := hσR ⟨y, hy⟩
  have hσz : σ₁ ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z hzR⟩ = π ⟨(FF t).g z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS z hzR⟩ := hσR ⟨z, hzR⟩
  have E1 : σ₁ ⟨f, hfa⟩ * π ⟨(FF t).g z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS z hzR⟩ = π ⟨(FF t).g y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS y hy⟩ := by
    rw [← hσz, ← hσy, ← map_mul, ex1]
  obtain ⟨P, hP, Q', hQ', hQ0, hPQ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_eq_div_ring_sup_adjoin_of_mem_adjoinParams a X.C₂ (h : Ω) hKa
  have hRS : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hz
  have hPRa : P ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := ⟨P, hP, 1, one_mem _, by simp, by simp⟩
  have hQRa : Q' ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := ⟨Q', hQ', 1, one_mem _, by simp, by simp⟩
  have agP := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.apply_eq_extension_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ P hPRa
  have agQ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.apply_eq_extension_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ Q' hQRa
  have eh1 : (⟨h, hKa⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) * ⟨Q', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X hQRa⟩ = ⟨P, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X hPRa⟩ := Subtype.ext (by
    rw [IntermediateField.coe_mul]; show (h : Ω) * Q' = P; rw [hPQ, div_mul_cancel₀ _ hQ0])
  have E2 : Qa ⟨h, hKa⟩ * π ⟨Q', hRS Q' hQRa⟩ = π ⟨P, hRS P hPRa⟩ := by
    rw [agQ, agP, ← map_mul, eh1]
  have hgz0 : (FF t).g z ≠ 0 := fun h0 => hz0 ((map_eq_zero_iff _ (FF t).g.injective).1 h0)
  have hhz : (h : Ω) * (FF t).g z = (FF t).g y := by
    rw [← hfh, hfyz, map_div₀, div_mul_cancel₀ _ hgz0]
  have heq : Q' * (FF t).g y = P * (FF t).g z := by
    rw [← hhz, hPQ]; field_simp
  have hS' : (⟨Q', hRS Q' hQRa⟩ : S) * ⟨(FF t).g y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS y hy⟩ =
      ⟨P, hRS P hPRa⟩ * ⟨(FF t).g z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS z hzR⟩ :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_mul]; exact heq)
  have E3 := congrArg π hS'
  rw [map_mul, map_mul] at E3
  have hπz : π ⟨(FF t).g z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS z hzR⟩ ≠ 0 := by
    rw [← hσz]; intro h0
    exact hz0 (congrArg Subtype.val ((map_eq_zero_iff σ₁ (RingHom.injective (σ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →+* Ω))).1 h0))
  have hπQ : π ⟨Q', hRS Q' hQRa⟩ ≠ 0 := by
    rw [agQ]; intro h0
    exact hQ0 (congrArg Subtype.val ((map_eq_zero_iff Qa (RingHom.injective (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →+* Ω))).1 h0))
  have key : (σ₁ ⟨f, hfa⟩ - Qa ⟨h, hKa⟩) * (π ⟨(FF t).g z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS z hzR⟩ * π ⟨Q', hRS Q' hQRa⟩) = 0 := by
    linear_combination π ⟨Q', hRS Q' hQRa⟩ * E1 - π ⟨(FF t).g z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS z hzR⟩ * E2 + E3
  rcases mul_eq_zero.1 key with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 (mul_ne_zero hπz hπQ)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
