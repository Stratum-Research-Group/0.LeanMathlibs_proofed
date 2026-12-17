import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GroupLawOfAdditiveThetaPush
import Desingularization.LogResolution.StableChartRefinement.TorusForParameter
import Desingularization.LogResolution.StableChartRefinement.HenselizationOverMap
import Desingularization.LogResolution.AbhyankarInequality.HenselizationBasicProperties
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.StableChartRefinement.MovedGround.PushedHenselization
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

set_option maxHeartbeats 1000000 in
theorem exists_automorphismFamily_fixesParameterActsByTransition (hN1 : ThetaPushNearPointHahn.{u}) (hN2 : ThetaPushAdditiveHahn.{u}) (Y : PushedValuation X) (h : StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ Θp : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c), FixesParameterActsByTransition Y Θp := by
  classical
  obtain ⟨hBig, hC⟩ := AdditiveWords.hahnFieldIsLargeComplete k κ p h.inf
  have := hC
  have hAC : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    rw [normValuation_apply]; ext; simpa using hBig.triv c hc
  have hKess : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T) := h.vff.1
  have hY1 : ThetaPushNearPoint Y := hN1 k κ p h.inf κg K₀ j T N n nA a FF ℓA X Y h
  have hY2 : ThetaPushAdditive Y := hN2 k κ p h.inf κg K₀ j T N n nA a FF ℓA X Y h
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPush.norm_familyParams Y i).le
  obtain ⟨ϑ, g, hϑR, hϑn, hϑa, hgi, hgq, hgu, hga, hgc⟩ := ThetaPush.exists_isometric_algEquiv_thetaPush hBig Y h.preserves_center_lowers_corank h.moves_points_over_valuation hY1 h.ga hKess
  have hinv := ThetaPush.thetaPush_inverse_thetaPush Y h.preserves_center_lowers_corank h.ga (ThetaPush.norm_familyParams Y) (P := pushedPoint Y) (ϑ := ϑ)
    ⟨fun _ => rfl, ThetaPush.isGaussTuple_pushedPoint Y h.ga⟩ ⟨hϑn, hϑa⟩ hϑR
  have hsymm : ∀ b : centerSubring X.C₁, g.symm (pushedPoint Y b) = thetaPush X false (pushedPoint Y) Y.u Y.c b := fun b => by
    have e1 := ThetaPush.map_thetaPush_of_isometry Y h.preserves_center_lowers_corank false g hgi (pushedPoint Y) ϑ (fun _ => rfl) Y.c Y.c hcn hgq hgc hgu b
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
  have hVFF1 : IsValuedFunctionFieldOverGround Y.pushedGround Y.Q.fieldRange := h.preserves_center_lowers_corank.2.2.2.2.1
  have hκM : ∀ c ∈ Y.pushedGround, c ∈ M' := fun c hc => (le_sup_left : Y.Q.fieldRange ≤ M') (hVFF1.1.mem_of_mem_ground c hc)
  have hsub : ∀ z ∈ M', z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation _) M' := fun z hz => RelativeHenselization.mem_henselizationOver_of_mem hz
  have hQM : ∀ r : adjoinTuple K₀ T, pushedPoint Y r ∈ M' := fun r =>
    (le_sup_left : Y.Q.fieldRange ≤ M') (ThetaPush.pushedPoint_mem_fieldRange Y r)
  have hcM : ∀ i, Y.c i ∈ M' := fun i => by
    have := apply_mem_sup_adjoin_range Y.Q.fieldRange (Fin.append a Y.c) (Fin.natAdd N i)
    rwa [Fin.append_right] at this
  have huM : Y.u ∈ M' := (le_sup_left : Y.Q.fieldRange ≤ M') (ThetaPush.gaussVariable_mem_fieldRange Y)
  have hmap : ∀ (j' : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (bb : Bool),
      (∀ b : centerSubring X.C₁, j' (pushedPoint Y b) = thetaPush X bb (pushedPoint Y) Y.u Y.c b) → j' Y.u = Y.u →
      (∀ i, j' (Fin.append a Y.c i) = Fin.append a Y.c i) → ∀ x ∈ M', j' x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation _) M' := by
    intro j' bb hj' hu' hA
    have hth : ∀ b : centerSubring X.C₁, thetaPush X bb (pushedPoint Y) Y.u Y.c b ∈ RelativeHenselization.sharpClosureIntermediateField Y.pushedGround M' := fun b => by
      have h1 := ThetaPush.thetaPush_mem_henselizationOver hw Y h.preserves_center_lowers_corank bb (pushedPoint Y) (fun _ => rfl) Y.c hcn M' hQM hcM huM b
      rw [PushedHenselization.ThetaPushHenselization.movedGround_pushedPoint Y] at h1
      exact RelativeHenselization.mem_sharpClosureIntermediateField_iff.2 h1
    have hK : ∀ f ∈ ThetaPush.baseFieldImage Y, j' f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation _) M' := by
      intro f hf
      obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hf
      obtain ⟨b₁, b₂, rfl⟩ := ThetaPush.exists_eq_div_centerSubring X.C₁ y
      change j' (pushedPoint Y ((b₁ : adjoinTuple K₀ T) / b₂)) ∈ _
      rw [map_div₀, map_div₀, hj', hj']
      exact RelativeHenselization.mem_sharpClosureIntermediateField_iff.1 ((RelativeHenselization.sharpClosureIntermediateField Y.pushedGround M').div_mem (hth b₁) (hth b₂))
    have hL : ∀ f ∈ Y.Q.fieldRange, j' f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation _) M' := by
      intro f hf
      rw [← ThetaPush.adjoinTuple_baseFieldImage_eq_fieldRange Y] at hf
      refine DominatingCharts.apply_mem_henselizationOver_of_mem_adjoinTuple j' (ThetaPush.baseFieldImage Y) M' ![Y.u] hK (fun i => ?_) f hf
      have : i = 0 := Subsingleton.elim _ _
      subst this
      show j' Y.u ∈ _
      rw [hu']; exact hsub _ huM
    exact DominatingCharts.apply_mem_henselizationOver_of_mem_adjoinTuple j' Y.Q.fieldRange M' (Fin.append a Y.c) hL
      (fun i => by rw [hA]; exact hsub _ (apply_mem_sup_adjoin_range _ _ i))
  have hgM := hmap g true (fun b => (hgq b).trans (hϑR b)) hgu hgA
  have hgsM := hmap g.symm false hsymm hgus hgAs
  have hlink : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ Y.pushedGround, ‖g c - c‖ ≤ ρ := PushedHenselization.ThetaPushHenselization.exists_norm_sub_le_on_pushedGround_of_thetaPush Y h.preserves_center_lowers_corank ϑ hϑR g hgq hcn
  have hens_eq : g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation _) M' = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation _) M' :=
    RelativeHenselization.image_henselizationOver_eq hVFF1.1.isFFiniteSubfield hκM (fun c hc => RelativeHenselization.norm_eq_one_of_isAffineModel_of_ne_zero hVFF1.1.1.choose_spec c hc) g hgi hlink hgM hgsM
  let Θp : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c) :=
    { g := g, iso := hgi, apply_param_eq := hgA, hens_eq := hens_eq, linked := hlink }
  refine ⟨Θp, hgu, fun π hπ b f hf => ?_, ThetaPush.hasGroupLaw_of_thetaPushAdditive Y h.preserves_center_lowers_corank hY2 ϑ hϑR hϑn Θp hgq hgu⟩
  have hπe : π = restrictPoint (pushedPoint Y) (centerSubring X.C₂) :=
    RingHom.ext fun r => hπ r (IntermediateField.inclusion le_sup_left (r : adjoinTuple K₀ T))
      (by rw [IntermediateField.coe_inclusion])
  subst hπe
  have hfe : f = IntermediateField.inclusion le_sup_left (b : adjoinTuple K₀ T) :=
    Subtype.ext (hf.trans (by rw [IntermediateField.coe_inclusion]))
  subst hfe
  exact ⟨(hgq b).trans (hϑR b), hsymm b⟩

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
