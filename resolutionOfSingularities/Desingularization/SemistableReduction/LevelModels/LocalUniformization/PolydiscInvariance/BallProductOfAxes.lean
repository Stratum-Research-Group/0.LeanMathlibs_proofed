import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PartialBallMove
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates
universe u

theorem ballIsProductOfAxes_of_weightedBoundProperties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hG : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : BallIsProductOfAxes vk := by
  intro K _ _ σ _ _ q x ε α hball hα
  obtain ⟨hq, hsep, -, htr, -⟩ := hball
  have htr' : ∀ i, q (x i) = Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates.translate (x i) (ε i) (X i) := fun i => by
    rw [htr i]; unfold Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates.translate; simp only [map_one, one_mul]
  have hα' : ∀ l, IsDeformationMap (α l) ∧ ∀ i, α l (x i) = if i = l then Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates.translate (x i) (ε i) (X ()) else C (x i) :=
    fun l => ⟨(hα l).1, fun i => (hα l).2 i⟩
  refine ⟨fun l f a => ?_, ?_⟩
  · let eL : Unit ↪ σ := ⟨fun _ => l, fun a b _ => Subsingleton.elim a b⟩
    let φ : PowerSeriesHom vk K Unit := ((killCompl eL).restrictScalars k).comp q
    have hφa : ∀ f, φ f = killCompl eL (q f) := fun f => rfl
    have hφ : φ = α l := by
      refine hB.uniq x φ (α l) hsep (fun f => ?_) (fun i => ?_)
      · rw [hφa, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
          coeff_zero_eq_constantCoeff_apply, hq f, (hα l).1 f]
      · rw [hφa, htr', killCompl_translate, (hα' l).2 i]
        by_cases hil : i = l
        · subst hil
          rw [if_pos rfl]
          congr 1
          exact killCompl_X (e := eL) ()
        · rw [if_neg hil, killCompl_X_eq_zero, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates.translate_zero]
          rintro ⟨_, h⟩; exact hil h.symm
    rw [← hφ, hφa, coeff_killCompl, Finsupp.embDomain_single]
    rfl
  obtain ⟨τN, hτm, hτx, hτF, hτS⟩ := partialBallMoveExists_of_le_card hA hG x ε α hα' (Fintype.card σ) le_rfl
  let ψ : PowerSeriesHom vk K (Fin (Fintype.card σ)) := ((rename (Fintype.equivFin σ)).restrictScalars k).comp q
  have hψa : ∀ f, ψ f = rename (Fintype.equivFin σ) (q f) := fun f => rfl
  have hψ : τN = ψ := by
    refine hB.uniq x τN ψ hsep (fun f => ?_) (fun i => ?_)
    · rw [hτm f, hψa, constantCoeff_rename, hq f]
    · rw [hτx, dif_pos (Fin.is_lt _), hψa, htr', rename_translate, rename_X]
  refine ⟨fun w ρ hρ hfix f hf => ?_, fun y M v vl hvM hv0 hvl hαs => ?_⟩
  · have h1 := hτF w ρ hρ hfix f hf
    rw [hψ] at h1
    change IsBoundedOnPolydisc w _ (rename (Fintype.equivFin σ) (q f)) _ at h1
    have h2 := isBoundedOnPolydisc_of_rename_equiv (Fintype.equivFin σ) h1
    have h3 : (fun j : Fin (Fintype.card σ) => ρ ((Fintype.equivFin σ).symm (Fin.castLE le_rfl j))) ∘
        (Fintype.equivFin σ) = ρ := by
      funext i; simp
    rwa [h3] at h2
  · have hαs' : ∀ l, MapsCoeffsInto (rescaleBy (fun _ => v) (α l)) (y : Set K) ∧
        ∀ m ∈ M, ScalesByUnit (y : Set K) (rescaleBy (fun _ => v) (α l)) m := by
      intro l
      have hres : ∀ f, rescaleBy (fun _ => v) (α l) f =
          rescale (fun _ => v / vl l) (rescaleBy (fun _ => vl l) (α l) f) := by
        intro f
        simp only [rescaleBy]
        rw [rescale_rescale]
        congr 2
        funext _
        simp only [Pi.mul_apply]
        rw [mul_div_cancel₀ _ (hvl l).1]
      refine ⟨fun f hf => ?_, fun m hm => ?_⟩
      · rw [hres]; exact hasCoeffsIn_rescale ((hαs l).1 f hf) (hvl l).2
      · obtain ⟨u, hu, hu1, huv⟩ := (hαs l).2 m hm
        refine ⟨rescale (fun _ => v / vl l) u, hasCoeffsIn_rescale hu (hvl l).2, by rw [constantCoeff_rescale, hu1], ?_⟩
        rw [hres, huv, map_mul, rescale_C]
    obtain ⟨hK, hS⟩ := hτS y M v hvM hv0 hαs'
    refine ⟨fun f hf => ?_, fun m hm => ?_⟩
    · have h1 := hK f hf
      rw [hψ] at h1
      change HasCoeffsIn _ (rescale (fun _ => v) (rename (Fintype.equivFin σ) (q f))) at h1
      rw [rescale_rename_equiv, hasCoeffsIn_rename_equiv_iff] at h1
      exact h1
    · obtain ⟨u, hu, hu1, huv⟩ := hS m hm
      rw [hψ] at huv
      change rescale (fun _ => v) (rename (Fintype.equivFin σ) (q m)) = C m * u at huv
      rw [rescale_rename_equiv] at huv
      refine ⟨rename (Fintype.equivFin σ).symm u, (hasCoeffsIn_rename_equiv_iff _ _ _).2 hu,
        by rw [constantCoeff_rename, hu1], ?_⟩
      show rescale (fun _ => v) (q m) = C m * rename (Fintype.equivFin σ).symm u
      have h2 := congrArg (rename (Fintype.equivFin σ).symm) huv
      rw [rename_symm_rename, map_mul, rename_C] at h2
      exact h2

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
