import Desingularization.SemistableReduction.PolydiscInvariance.PartialDeformations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence Desingularization.LocalCoordinates.RegularAndNormalCrossings
universe u

theorem ballIsProductOfAxes_of_weightedBoundProperties (k : Type u) [Field k] (hG : WeightedBoundProperties k) (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) : BallIsProductOfAxes k := by
  intro K _ _ σ _ _ q x ε α hball hα
  obtain ⟨hq, hsep, -, htr, -⟩ := hball
  have htr' : ∀ i, q (x i) = Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.translate (x i) (ε i) (X i) := fun i => by
    rw [htr i]; unfold Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.translate; simp only [map_one, one_mul]
  have hα' : ∀ l, IsDeformation (α l) ∧ ∀ i, α l (x i) = if i = l then Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.translate (x i) (ε i) (X ()) else C (x i) :=
    fun l => ⟨(hα l).1, fun i => (hα l).2 i⟩
  refine ⟨fun l f a => ?_, ?_⟩
  · let eL : Unit ↪ σ := ⟨fun _ => l, fun a b _ => Subsingleton.elim a b⟩
    let φ : SeriesAlgHom k K Unit := ((killCompl eL).restrictScalars k).comp q
    have hφa : ∀ f, φ f = killCompl eL (q f) := fun f => rfl
    have hφ : φ = α l := by
      refine hB.uniq x φ (α l) hsep (fun f => ?_) (fun i => ?_)
      · rw [hφa, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
          coeff_zero_eq_constantCoeff_apply, hq f, (hα l).1 f]
      · rw [hφa, htr', Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.killCompl_translate, (hα' l).2 i]
        by_cases hil : i = l
        · subst hil
          rw [if_pos rfl]
          congr 1
          exact killCompl_X (e := eL) ()
        · rw [if_neg hil, killCompl_X_eq_zero, Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.translate_zero]
          rintro ⟨_, h⟩; exact hil h.symm
    rw [← hφ, hφa, coeff_killCompl, Finsupp.embDomain_single]
    rfl
  obtain ⟨τN, hτm, hτx, hτF, hτS⟩ := Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.existsPartialDeformation_of_le_card hA hG x ε α hα' (Fintype.card σ) le_rfl
  let ψ : SeriesAlgHom k K (Fin (Fintype.card σ)) := ((rename (Fintype.equivFin σ)).restrictScalars k).comp q
  have hψa : ∀ f, ψ f = rename (Fintype.equivFin σ) (q f) := fun f => rfl
  have hψ : τN = ψ := by
    refine hB.uniq x τN ψ hsep (fun f => ?_) (fun i => ?_)
    · rw [hτm f, hψa, constantCoeff_rename, hq f]
    · rw [hτx, dif_pos (Fin.is_lt _), hψa, htr', Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.rename_translate, rename_X]
  refine ⟨fun w ρ hρ hfix f hf => ?_, fun y M v vl hvM hv0 hvl hαs => ?_⟩
  · have h1 := hτF w ρ hρ hfix f hf
    rw [hψ] at h1
    change IsBoundedOnPolydisc w _ (rename (Fintype.equivFin σ) (q f)) _ at h1
    have h2 := Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.isBoundedOnPolydisc_of_rename_equiv (Fintype.equivFin σ) h1
    have h3 : (fun j : Fin (Fintype.card σ) => ρ ((Fintype.equivFin σ).symm (Fin.castLE le_rfl j))) ∘
        (Fintype.equivFin σ) = ρ := by
      funext i; simp
    rwa [h3] at h2
  · have hαs' : ∀ l, PreservesCoeffs (rescaleSeries (fun _ => v) (α l)) (y : Set K) ∧
        ∀ m ∈ M, MapsToUnitMultiple (y : Set K) (rescaleSeries (fun _ => v) (α l)) m := by
      intro l
      have hres : ∀ f, rescaleSeries (fun _ => v) (α l) f =
          rescale (fun _ => v / vl l) (rescaleSeries (fun _ => vl l) (α l) f) := by
        intro f
        simp only [rescaleSeries]
        rw [rescale_rescale]
        congr 2
        funext _
        simp only [Pi.mul_apply]
        rw [mul_div_cancel₀ _ (hvl l).1]
      refine ⟨fun f hf => ?_, fun m hm => ?_⟩
      · rw [hres]; exact Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.hasCoeffsIn_rescale ((hαs l).1 f hf) (hvl l).2
      · obtain ⟨u, hu, hu1, huv⟩ := (hαs l).2 m hm
        refine ⟨rescale (fun _ => v / vl l) u, Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.hasCoeffsIn_rescale hu (hvl l).2, by rw [Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.constantCoeff_rescale, hu1], ?_⟩
        rw [hres, huv, map_mul, Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.rescale_C]
    obtain ⟨hK, hS⟩ := hτS y M v hvM hv0 hαs'
    refine ⟨fun f hf => ?_, fun m hm => ?_⟩
    · have h1 := hK f hf
      rw [hψ] at h1
      change HasCoeffsIn _ (rescale (fun _ => v) (rename (Fintype.equivFin σ) (q f))) at h1
      rw [Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.rescale_rename_equiv, Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.hasCoeffsIn_rename_equiv_iff] at h1
      exact h1
    · obtain ⟨u, hu, hu1, huv⟩ := hS m hm
      rw [hψ] at huv
      change rescale (fun _ => v) (rename (Fintype.equivFin σ) (q m)) = C m * u at huv
      rw [Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.rescale_rename_equiv] at huv
      refine ⟨rename (Fintype.equivFin σ).symm u, (Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.hasCoeffsIn_rename_equiv_iff _ _ _).2 hu,
        by rw [constantCoeff_rename, hu1], ?_⟩
      show rescale (fun _ => v) (q m) = C m * rename (Fintype.equivFin σ).symm u
      have h2 := congrArg (rename (Fintype.equivFin σ).symm) huv
      rw [Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence.rename_symm_rename, map_mul, rename_C] at h2
      exact h2

end Desingularization.SemistableReduction.CubeTranslations
