import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ThetaPushGroupLaw
import Desingularization.SemistableReduction.StableCharts.IsometricFamilyTorus
import Desingularization.SemistableReduction.StableCharts.HenselizationMap
import Desingularization.SemistableReduction.AbhyankarInequality.HenselizationImmediate
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {k κ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_isTransportFamily (hN1 : ThetaPushNearShiftedPointInHahnField.{u}) (hN2 : ThetaPushAdditiveInHahnField.{u}) (Y : PushedEmbedding X) (h : StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ Θp : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c), IsTransportFamily Y Θp := by
  classical
  obtain ⟨hBig, hC⟩ := EquivariantActions.largeAndComplete k κ p h.inf
  have := hC
  have hAC : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    rw [normValuation_apply]; ext; simpa using hBig.triv c hc
  have hHenselImmediateIdem : ImmediateExtensions.HenselizationIsImmediateIdempotent k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) := ImmediateExtensions.henselizationIsImmediateIdempotent_of_isTrivialOnBase hw
  have hKess : Algebra.EssFiniteType k (adjoinTuple K₀ T) := by
    have h0 := h.ess
    rw [IntermediateField.essFiniteType_iff] at h0 ⊢
    obtain ⟨t0, ht0⟩ := h0
    refine ⟨t0 ∪ Finset.univ.image T, ?_⟩
    rw [Finset.coe_union, adjoin_union, ht0, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hY1 : ThetaPushNearShiftedPoint Y := hN1 k κ p h.inf K₀ j T N n nA a FF ℓA X Y h
  have hY2 : ThetaPushAdditive Y := hN2 k κ p h.inf K₀ j T N n nA a FF ℓA X Y h
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPushExtension.norm_extraVariables Y i).le
  obtain ⟨ϑ, g, hϑR, hϑn, hϑa, hgi, hgq, hgu, hga, hgc⟩ := ThetaPushExtension.exists_isometric_algEquiv_extending_thetaPush hBig Y h.preserves_center_lowers_corank h.moves_points_over_valuation hY1 h.ga hKess
  have hinv := ThetaPushExtension.thetaPushOnChart_false_of_true_eq Y h.preserves_center_lowers_corank h.ga (ThetaPushExtension.norm_extraVariables Y) (P := baseEmbedding Y) (ϑ := ϑ)
    ⟨fun _ => rfl, ThetaPushExtension.isGaussTuple_baseEmbedding Y h.ga⟩ ⟨hϑn, hϑa⟩ hϑR
  have hsymm : ∀ b : chartSubring X.C₁, g.symm (baseEmbedding Y b) = thetaPushOnChart X false (baseEmbedding Y) Y.u Y.c b := fun b => by
    have e1 := ThetaPushExtension.algEquiv_thetaPushOnChart_of_isometry Y h.preserves_center_lowers_corank false g hgi (baseEmbedding Y) ϑ (fun _ => rfl) Y.c Y.c hcn hgq hgc hgu b
    rw [← hinv b, ← e1, AlgEquiv.symm_apply_apply]
  have hgA : ∀ i, g (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hga i
    · rw [Fin.append_right]; exact hgc i
  have hgAs : ∀ i, g.symm (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
    conv_lhs => rw [← hgA i]
    exact g.symm_apply_apply _
  have hgus : g.symm Y.u = Y.u := by conv_lhs => rw [← hgu]; exact g.symm_apply_apply _
  have hgis : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hgi (g.symm z), g.apply_symm_apply]
  set M' := adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) with hM'
  obtain ⟨E, hE⟩ := (hHenselImmediateIdem M').1
  have hEM : ∀ z, z ∈ Desingularization.henselization (normValuation _) M' ↔ z ∈ E := fun z => by rw [← SetLike.mem_coe, hE]
  have hsub : ∀ z ∈ M', z ∈ Desingularization.henselization (normValuation _) M' := fun z hz => (hHenselImmediateIdem M').2.1 hz
  have hQM : ∀ r : adjoinTuple K₀ T, baseEmbedding Y r ∈ M' := fun r =>
    (le_sup_left : Y.Q.fieldRange ≤ M') (ThetaPushExtension.baseEmbedding_mem_fieldRange Y r)
  have hcM : ∀ i, Y.c i ∈ M' := fun i => by
    have := mem_sup_adjoin_range_self Y.Q.fieldRange (Fin.append a Y.c) (Fin.natAdd N i)
    rwa [Fin.append_right] at this
  have huM : Y.u ∈ M' := (le_sup_left : Y.Q.fieldRange ≤ M') (ThetaPushExtension.parameter_mem_fieldRange_embedding Y)
  have hmap : ∀ (j' : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (bb : Bool),
      (∀ b : chartSubring X.C₁, j' (baseEmbedding Y b) = thetaPushOnChart X bb (baseEmbedding Y) Y.u Y.c b) → j' Y.u = Y.u →
      (∀ i, j' (Fin.append a Y.c i) = Fin.append a Y.c i) → ∀ x ∈ M', j' x ∈ Desingularization.henselization (normValuation _) M' := by
    intro j' bb hj' hu' hA
    have hth : ∀ b : chartSubring X.C₁, thetaPushOnChart X bb (baseEmbedding Y) Y.u Y.c b ∈ E := fun b => (hEM _).1
      (ThetaPushExtension.thetaPushOnChart_mem_henselization hw Y h.preserves_center_lowers_corank bb (baseEmbedding Y) (fun _ => rfl) Y.c hcn M' hQM hcM huM b)
    have hK : ∀ f ∈ ThetaPushExtension.imageOfBase Y, j' f ∈ Desingularization.henselization (normValuation _) M' := by
      intro f hf
      obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      obtain ⟨b₁, b₂, rfl⟩ := ThetaPushExtension.exists_eq_div_chartSubring X.C₁ y
      change j' (baseEmbedding Y ((b₁ : adjoinTuple K₀ T) / b₂)) ∈ _
      rw [map_div₀, map_div₀, hj', hj', hEM]
      exact E.div_mem (hth b₁) (hth b₂)
    have hL : ∀ f ∈ Y.Q.fieldRange, j' f ∈ Desingularization.henselization (normValuation _) M' := by
      intro f hf
      rw [← ThetaPushExtension.adjoinTuple_imageOfBase_parameter_eq_fieldRange Y] at hf
      refine DominatingCharts.map_mem_henselization_of_adjoinTuple hHenselImmediateIdem j' (ThetaPushExtension.imageOfBase Y) M' ![Y.u] hK (fun i => ?_) f hf
      have : i = 0 := Subsingleton.elim _ _
      subst this
      show j' Y.u ∈ _
      rw [hu']; exact hsub _ huM
    exact DominatingCharts.map_mem_henselization_of_adjoinTuple hHenselImmediateIdem j' Y.Q.fieldRange M' (Fin.append a Y.c) hL
      (fun i => by rw [hA]; exact hsub _ (mem_sup_adjoin_range_self _ _ i))
  have hgM := hmap g true (fun b => (hgq b).trans (hϑR b)) hgu hgA
  have hgsM := hmap g.symm false hsymm hgus hgAs
  have hens_eq : g '' Desingularization.henselization (normValuation _) M' = Desingularization.henselization (normValuation _) M' := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact DominatingCharts.map_mem_henselization_of_map_mem hHenselImmediateIdem g hgi M' M' hgM hz
    · intro z hz
      exact ⟨g.symm z, DominatingCharts.map_mem_henselization_of_map_mem hHenselImmediateIdem g.symm hgis M' M' hgsM hz, g.apply_symm_apply z⟩
  let Θp : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c) :=
    { g := g, iso := hgi, apply_param := hgA, hens_eq := hens_eq }
  refine ⟨Θp, hgu, fun π hπ b f hf => ?_, ThetaPushExtension.isGroupLaw_of_thetaPush Y h.preserves_center_lowers_corank hY2 ϑ hϑR hϑn Θp hgq hgu⟩
  have hπe : π = restrictPoint (baseEmbedding Y) (chartSubring X.C₂) :=
    RingHom.ext fun r => hπ r (IntermediateField.inclusion le_sup_left (r : adjoinTuple K₀ T))
      (by rw [IntermediateField.coe_inclusion])
  subst hπe
  have hfe : f = IntermediateField.inclusion le_sup_left (b : adjoinTuple K₀ T) :=
    Subtype.ext (hf.trans (by rw [IntermediateField.coe_inclusion]))
  subst hfe
  exact ⟨(hgq b).trans (hϑR b), hsymm b⟩

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
