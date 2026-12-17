import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ChartRingInProductChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingNorms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOverCenterLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem normEqOneAtShiftedPoint_of_exists (hSp : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.HenselizationElemIsHenselianFunction k Ω) (hGH : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.ExistsHomOfHenselianFunctions k Ω) (hEnv : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.ExistsIntegrallyClosedLocalRingOfPoint (X := X) (Y := Y)) :
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.NormEqOneAtShiftedPoint (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC Dq hDq
  have hC' := hC
  obtain ⟨-, hΘ, -, -, -, -, -, -, -, -, hB, hCS, hAC, hAk, -, ⟨g, hg⟩, -, hGQd, -⟩ := hC'
  haveI := hCS; haveI := hAC; haveI := hAk
  have hRd1 : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c), ‖f‖ ≤ 1 := fun f hf =>
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_le_one_of_mem_productChartRing Z.R₁ hGQd ⟨f, hf⟩
  obtain ⟨E⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.nonempty_autStableHenselization hB Z g hg
  have hgl : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c), g z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) :=
    fun z hz => by rw [← E.hS]; exact E.gS _ (E.TS hz)
  have hBd : Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append a Y.c)) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c) :=
    fun x hx => ⟨x, hx, 1, one_mem _, by simp, by simp⟩
  have hrep : ∀ q : Ω, ∃ P : MvPolynomial (Fin (N + X.e)) Z.R₁.R, q ∈ Dq →
      q = eval₂ (Z.R₁.R.val : Z.R₁.R →+* Ω) (Fin.append a Y.c) P := by
    intro q
    by_cases hq : q ∈ Dq
    · obtain ⟨P, hP⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin Z.R₁.R (Fin.append a Y.c) (hDq q hq).1
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose Pq hPq using hrep
  let Tf : Finset Ω := Dq.biUnion fun q => (Pq q).support.image fun m => (((Pq q).coeff m : Z.R₁.R) : Ω)
  have hTR : (Tf : Set Ω) ⊆ Z.R₁.R := by
    intro t ht
    obtain ⟨q, -, ht⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ht
    exact ((Pq q).coeff m).2
  have hqT : ∀ q ∈ Dq, q ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((Tf : Set Ω) ∪ Set.range (Fin.append a Y.c)) := by
    intro q hq
    rw [hPq q hq]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.eval₂_mem_adjoin_union_range Z.R₁.R _ _ _ fun m hm => ?_
    exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩
  let Zs : Finset Ω := Tf ∪ Dq
  have hZs : ∀ t ∈ Zs, t ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c) := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chart_ring_le_productChartRing_append Z (hTR h)
    · exact hBd (hDq t h).1
  have hsp : ∀ t : Ω, ∃ (U : Finset Ω) (z₀ : Ω), t ∈ Zs → (z₀ ∈ U ∧
      (↑U : Set Ω) ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) ∧ ‖g t - z₀‖ < 1 ∧
      ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ f ∈ A, ‖f‖ ≤ 1) →
        (∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A) →
        ∃ F : (A →+* Ω) → Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = g t) := by
    intro t
    by_cases ht : t ∈ Zs
    · obtain ⟨U, z₀, h1, h2, h3, h4⟩ := hSp _ hRd1 (g t) (hgl t (hZs t ht))
      exact ⟨U, z₀, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, 0, fun h => absurd h ht⟩
  choose Uf zf hUf using hsp
  obtain ⟨A₂, hA₂aff, hA₂⟩ := X.C₂.aff
  obtain ⟨G₂, hG₂⟩ := hA₂aff.1
  obtain ⟨G₁, hG₁⟩ := Z.hA₁.1.1
  let U : Finset Ω := Zs.biUnion Uf ∪ Finset.univ.image (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z) ∪ G₂.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.extensionEmbeddingOrZero Z) ∪ {Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u}
  have hG₂C : ∀ x ∈ G₂, x ∈ X.C₂.R := by
    intro x hx
    show x ∈ (X.C₂.R : Set Ω); rw [hA₂]
    exact ⟨x, hG₂ ▸ Algebra.subset_adjoin hx, 1, one_mem _, by simp, by simp⟩
  have hU : (↑U : Set Ω) ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c) := by
    intro x hx
    simp only [U, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Finset.coe_singleton,
      Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, Finset.mem_coe] at hx
    rcases hx with (((⟨t, ht, hx⟩ | ⟨i, -, rfl⟩) | ⟨y, hy, rfl⟩) | rfl)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.localizationAtCenter_subset_centerSubalgebra _ ((hUf t ht).2.1 hx)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.productChartRing_le_append_shiftVar Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i)
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.extensionEmbeddingOrZero_eq Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ (hG₂C y hy))]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chart_ring_le_productChartRing_append Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (hG₂C y hy)))
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chart_ring_le_productChartRing_append Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.secondScale_div_distinguishedVar_mem_chart Z)
  obtain ⟨H, hH⟩ := hEnv Z j hj D H₀ hC U hU
  refine ⟨H, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨A, ψ, hAle, hIC, hUA, hdA, -, hψU, hinv, hAdm, hψQb', hψd, -⟩ := hH c ϑ C' S hG hn
  intro hϑS P₀ hP₀ hR2 hP₀a π₁ hπ₁ ho₁ B σ hBdef hσ1 hσd f hfDq
  have hψQb : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f :=
    fun f f' e => (hψQb' f f' e).1
  have hSl : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R := hG.2.2.2.2.2.2.2
  have hvS : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ S := fun i => by
    show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ (S : Set Ω); rw [hSl]; exact hG.2.2.2.2.1 i
  have hA1 : ∀ f ∈ A, ‖f‖ ≤ 1 := fun f hf => hRd1 f (hAle hf)
  have hUA' : ∀ x ∈ U, x ∈ A := fun x hx => hUA hx
  have hvA : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ A := fun i => hUA' _ (by simp [U])
  have hnuA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u ∈ A := hUA' _ (by simp [U])
  have hcA : ∀ i, Y.c i ∈ A := fun i => by
    have := hdA (Fin.natAdd N i); rwa [Fin.append_right] at this
  obtain ⟨h12, π₂, hπ₂, hπ₂P⟩ := hR2
  have hGW : ∀ x ∈ (G₂ : Set Ω), ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A := by
    intro x hx
    refine ⟨⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ (hG₂C x hx)⟩, rfl, ?_⟩
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.extensionEmbeddingOrZero_eq Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ (hG₂C x hx))]
    exact hUA' _ (by simp only [U, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨x, hx, rfl⟩))
  have hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ContainsPushedGenerators Y A := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.containsGenerators_of_isPointOver Z ϑ S hϑS ψ hinv hψQb P₀ hP₀ π₂ hπ₂ hπ₂P hA₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_extensionEmbedding_mem_of_adjoin_eq Z hG₂ hGW) hnuA hcA
  have hZsU : ∀ t (ht : t ∈ Zs), Uf t ⊆ U := fun t ht x hx => by
    simp only [U, Finset.mem_union, Finset.mem_biUnion]; exact Or.inl (Or.inl (Or.inl ⟨t, ht, hx⟩))
  have hrepA : ∀ t (ht : t ∈ Zs), ∃ (hz : zf t ∈ A) (F : (A →+* Ω) → Ω),
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ⟨zf t, hz⟩ ∧ F (A.val : A →+* Ω) = g t := by
    intro t ht
    have hz : zf t ∈ A := hUA' _ (hZsU t ht (hUf t ht).1)
    obtain ⟨F, hF⟩ := (hUf t ht).2.2.2 A (fun x hx => hUA' _ (hZsU t ht hx)) hz hA1
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.inv_mem_of_norm_eq_one ψ (hZsU t ht) hUA hψU hinv)
    exact ⟨hz, F, hF⟩
  have hTrep : ∀ t ∈ (Tf : Set Ω), ∃ F, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t := by
    intro t ht
    obtain ⟨hz, F, hF, e⟩ := hrepA t (Finset.mem_union_left _ ht)
    exact ⟨F, ⟨_, hF⟩, e⟩
  have hfZ : (f : Ω) ∈ Zs := Finset.mem_union_right _ hfDq
  obtain ⟨hz, Fq, hFq, hFqv⟩ := hrepA _ hfZ
  have hq1 : ‖g (f : Ω)‖ = 1 := by rw [hg.1]; exact (hDq _ hfDq).2
  have hz₀ : ‖ψ ⟨zf (f : Ω), hz⟩‖ = 1 :=
    hψU _ (hZsU _ hfZ (hUf _ hfZ).1) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.norm_eq_one_of_norm_sub_lt_one hq1 (by rw [norm_sub_rev]; exact (hUf _ hfZ).2.2.1))
  rw [hΘ] at ho₁
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.norm_apply_eq_one_of_mem_adjoin hB hGH Z hj hg c ϑ hG.1 S hϑS hvS hA1 hIC hA hvA hdA ψ hAdm hψQb hψd P₀ hP₀ π₂ hπ₂ hπ₂P
    π₁ hπ₁ ho₁ hG₁ hTR hTrep (hqT _ hfDq) Fq _ hFq hFqv hz₀ B σ hBdef hσ1 hσd f rfl

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
