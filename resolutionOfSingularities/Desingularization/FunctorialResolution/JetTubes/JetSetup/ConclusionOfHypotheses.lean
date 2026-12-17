import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartIdealConclusion
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.StabilityOfActionCharts
import Desingularization.FunctorialResolution.JetTubes.CoactionActions
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

theorem toNormalization_parameter {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) : blowupRingToField hh 𝔞 b hb (S.normalizedChartParameter h 𝔞 b) = S.tCoordinate := by
  show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) = S.tCoordinate
  rw [localizedRingToField_algebraMap, toField_parameter]

namespace PatchAtlas

variable (D : S.PatchAtlas)

theorem parameterPatch_of_covers (hC : D.IsCovering) : D.ExistsPatchInvertingCoordT := by
  obtain ⟨a, h1, h2, -, -, -⟩ := hC.1
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [h1]; exact S.inv_coordT_mem_coordAlgebraAway
  · rw [h2, inv_one]; exact one_mem _
  · have := D.inv_h_mem_initialChart a
    rwa [h1] at this

theorem parameterPower_of_fits (hF : D.AllPatchesStandardOrTrivial) : D.CoordTPowerInSpans := by
  intro a
  rcases hF a with ⟨-, -, -, hj, hn⟩ | ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hP⟩
  · refine ⟨0, ?_, ?_⟩
    · rw [pow_zero, hj]; exact Submodule.subset_span (Set.mem_singleton 1)
    · rw [pow_zero, hn]; exact Submodule.subset_span (Set.mem_singleton 1)
  · have hJ := hP.2.2.2.2.2.1
    have hsj := hP.2.2.2.2.2.2.2.2.2.2.2.1
    have hsn := hP.2.2.2.2.2.2.2.2.2.2.2.2
    have e : blowupRingToField hh 𝔞 b hb (S.normalizedChartParameter h 𝔞 b ^ n) = S.tCoordinate ^ n := by rw [map_pow, toNormalization_parameter]
    have mj : S.tCoordinate ^ n ∈ blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b)) := ⟨_, hJ.1, e⟩
    have mn : S.tCoordinate ^ n ∈ blowupRingToField hh 𝔞 b hb '' (nf : Set (S.normalizedChart h 𝔞 b)) := ⟨_, hJ.2.1, e⟩
    have sj := Submodule.subset_span (R := D.blowupChart a) mj
    have sn := Submodule.subset_span (R := D.blowupChart a) mn
    refine ⟨n, ?_, ?_⟩
    · rw [hsj]; exact sj
    · rw [hsn]; exact sn

end PatchAtlas

variable (S)

theorem full_conclusion_of_hypotheses [PerfectField k] (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (hH : S.FullHypotheses T6 hρ)
    (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : S.EquivariantResolutionData T6 (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) := by
  have hS := hH.exists_stable_data
  obtain ⟨D, hA, hF, hC, hHom, hSt⟩ := hS
  have hrat := isAction_ambientCoaction S.ρ hρ S.M
  have ht := extendedCoaction_tVar S.ρ hρ S.M
  obtain ⟨Λ, hΛ, ci, cj, hh, hcov, hnear⟩ := PatchAtlas.isChart_action_charts hA hrat ht hSt
  have : PerfectBaseField k := ⟨inferInstance⟩
  have hall : ∀ R ∈ LogRegularModels.spec S.torusChart, R ∈ D.resolvedSpace := fun R hR =>
    PatchAtlas.IsAdmissible.mem_chartSpace hA (PatchAtlas.parameterPower_of_fits D hF)
      (PatchAtlas.parameterPatch_of_covers D hC) R hR
  obtain ⟨hX, hG, hch, hcov2, hpi, hne, hmem, hco, hinv⟩ := PatchAtlas.gradedFrame_spec hHom hA hall
  unfold JetSetup.EquivariantResolutionData
  refine ⟨PatchAtlas.gradedFrame hHom hA hall, D.ChartIndex, inferInstance, D.affineChart, Λ, hΛ, ci, cj, hh,
    hrat, hcov, hnear, fun i => ⟨(hch i).1, by rw [hG]; exact (hch i).2.1, (hch i).2.2⟩, hcov2, ?_, hpi, hne, hmem, ht, hco, hinv, ?_, ?_, ?_⟩
  · rw [hG]
    intro l f
    unfold JetSetup.coactionGrading
    generalize_proofs _ _ hp
    exact Classical.choose_spec hp l f
  · rintro R ⟨B, rfl, hR⟩
    rw [hX]
    exact hall R hR
  · intro hco'
    exact hH.chart_maps D hA hF hC
  · intro J k₀ hJ hk
    exact S.chart_ideal_conclusion T6 hρ hH hY3 D hA hF hC _ ci cj hh
      (fun i => ⟨(hch i).1, (hch i).2.2⟩) hinv J k₀ hJ hk

end JetSetup

def FullHypothesesForAll : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u) [CommRing A]
    [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ),
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) → S.FullHypotheses T6 hρ

theorem full_conclusion_forall_of_hypotheses (hH : FullHypothesesForAll.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) :
    ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u) [CommRing A]
      [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
      (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ),
      (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) → S.EquivariantResolutionData T6 (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) :=
  fun k _ _ p _ _ A K _ _ _ _ Q q m _ S T6 hρ hCD => S.full_conclusion_of_hypotheses T6 hρ (hH k p A K Q q m S T6 hρ hCD) hY3

end

end Desingularization.FunctorialResolution.JetTubes
