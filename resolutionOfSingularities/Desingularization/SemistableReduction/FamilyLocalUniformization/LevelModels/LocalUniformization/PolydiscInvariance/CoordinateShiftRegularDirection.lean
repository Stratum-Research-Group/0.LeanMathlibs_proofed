import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.FramedIndexTransport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

namespace ImageCoordinateShift
variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

def isMultiplicativeShift (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) : C.CoordIndex → Bool
  | Sum.inr (Sum.inr (Sum.inr _)) => true
  | _ => false

theorem transportCoordinateShift_eq_of_coord [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) (l : C.CoordIndex) (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit)
    (hax : C.IsCoordinateTranslation l α) (i' : Fin C.r ⊕ Fin (C.c + C.s) ⊕ Fin C.d) (f n : L) (hf : (f : Ω) = (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageFramedRing hP hL C).coord i')
    (hn : (n : Ω) = if Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.isMultiplicativeShift C l then (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageFramedRing hP hL C).coord i' else (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageFramedRing hP hL C).axisScale i') :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α f = PowerSeries.C f + (if i' = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C l then PowerSeries.C n * PowerSeries.X else 0) := by
  obtain ⟨i, rfl⟩ : ∃ i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C i = i' := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.ofFramedIndex C i', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex_ofFramedIndex C i'⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageFramedRing_coord_toFramedIndex] at hf
  have hf' : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm f = C.coord i := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField_symm_apply_of_eq hL hf
  have hfe : f = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL (C.coord i) := by rw [← hf', AlgEquiv.apply_symm_apply]
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift_apply, hf', hax.2.2 i]
  by_cases h : i = l
  · subst h
    simp only [if_true]
    rcases i with i | i | i | i
    · have hne : n = f := by
        apply Subtype.ext; rw [hn, hf]; rfl
      rw [hne]
      change MvPowerSeries.map _ (MvPowerSeries.C (C.coord (Sum.inl i)) * (1 + X ())) = _
      rw [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X, mul_add, mul_one, hfe]
      rfl
    · have hne : n = 1 := by
        apply Subtype.ext; rw [hn]; rfl
      rw [hne]
      change MvPowerSeries.map _ (MvPowerSeries.C (C.coord (Sum.inr (Sum.inl i))) + X ()) = _
      rw [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hfe, map_one, one_mul]
      rfl
    · have hne : n = 1 := by
        apply Subtype.ext; rw [hn]; rfl
      rw [hne]
      change MvPowerSeries.map _ (MvPowerSeries.C (C.coord (Sum.inr (Sum.inr (Sum.inl i)))) + X ()) = _
      rw [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hfe, map_one, one_mul]
      rfl
    · have hne : n = f := by
        apply Subtype.ext; rw [hn, hf]
        simpa only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.isMultiplicativeShift, if_true] using
          Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageFramedRing_coord_toFramedIndex hP hL C (Sum.inr (Sum.inr (Sum.inr i)))
      rw [hne]
      change MvPowerSeries.map _ (MvPowerSeries.C (C.coord (Sum.inr (Sum.inr (Sum.inr i)))) * (1 + X ())) = _
      rw [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X, mul_add, mul_one, hfe]
      rfl
  · rw [if_neg h, if_neg (fun e => h (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex_injective C e)), add_zero, MvPowerSeries.map_C, hfe]
    rfl

theorem transportCoordinateShift_leadCoord_mul [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) (l : C.CoordIndex) (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit)
    (hax : C.IsCoordinateTranslation l α) (f : L) (hf : (f : Ω) = (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageFramedRing hP hL C).x0) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α f * (1 + if (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C l).isLeft then PowerSeries.X else 0) = PowerSeries.C f := by
  have hf' : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm f = C.complementaryCoord := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField_symm_apply_of_eq hL hf
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift_apply, hf']
  have hX : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
  have hx0 : C.complementaryCoord * ∏ i, C.x i = algebraMap k K C.ϖ := by unfold Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing.complementaryCoord; exact div_mul_cancel₀ _ hX
  set g : MvPowerSeries Unit K := (if l.isLeft then 1 + X () else 1) with hg
  have hprod : ∏ i, α (C.x i) = MvPowerSeries.C (∏ i, C.x i) * g := by
    rcases l with i0 | l'
    · have e : ∀ i, α (C.x i) = MvPowerSeries.C (C.x i) * (if i = i0 then 1 + X () else 1) := by
        intro i
        have h := hax.2.2 (Sum.inl i)
        by_cases hi : i = i0
        · subst hi
          rw [if_pos rfl] at h
          rw [if_pos rfl]
          exact h
        · rw [if_neg (fun e => hi (Sum.inl_injective e))] at h
          rw [if_neg hi, mul_one]
          exact h
      rw [Finset.prod_congr rfl (fun i _ => e i), Finset.prod_mul_distrib, ← map_prod, Finset.prod_ite_eq']
      simp [hg]
    · have e : ∀ i, α (C.x i) = MvPowerSeries.C (C.x i) := by
        intro i
        have h := hax.2.2 (Sum.inl i)
        rw [if_neg Sum.inl_ne_inr] at h
        exact h
      rw [Finset.prod_congr rfl (fun i _ => e i), ← map_prod]
      simp [hg]
  have h1 := hax.2.1
  rw [hprod] at h1
  have hinv : MvPowerSeries.C (∏ i, C.x i) * MvPowerSeries.C (∏ i, C.x i)⁻¹ = (1 : MvPowerSeries Unit K) := by
    rw [← map_mul, mul_inv_cancel₀ hX, map_one]
  have key : α C.complementaryCoord * g = MvPowerSeries.C C.complementaryCoord := by
    calc α C.complementaryCoord * g = (α C.complementaryCoord * (MvPowerSeries.C (∏ i, C.x i) * g)) * MvPowerSeries.C (∏ i, C.x i)⁻¹ := by
          rw [mul_comm (MvPowerSeries.C _) g, ← mul_assoc, mul_assoc (α C.complementaryCoord * g), hinv, mul_one]
      _ = MvPowerSeries.C C.complementaryCoord := by
          rw [h1, ← hx0, map_mul, mul_assoc, hinv, mul_one]
  have hg' : (1 + if (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C l).isLeft then PowerSeries.X else 0 : PowerSeries L) =
      MvPowerSeries.map (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).toAlgHom.toRingHom g := by
    rcases l with i0 | j | j | j <;> simp [hg, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex, PowerSeries.X]
  rw [hg', ← map_mul, key, MvPowerSeries.map_C]
  show MvPowerSeries.C _ = MvPowerSeries.C f
  congr 1
  rw [← hf']
  exact AlgEquiv.apply_symm_apply (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL) f

noncomputable def imageCoordinateShift [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) (l : C.CoordIndex)
    (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit) (hax : C.IsCoordinateTranslation l α) (cap : ℝ) (h0 : 0 < cap) (h1 : cap < 1) : Desingularization.SemistableReduction.LevelSubrings.CoordinateShift L where
  σ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageFramedRing hP hL C
  l := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.toFramedIndex C l
  hm := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.isMultiplicativeShift C l
  τ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α
  id0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.constantCoeff_transportCoordinateShift hL α hax.1
  taylor_coord := fun i f n hf hn => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift_eq_of_coord hP hL C l α hax i f n hf hn
  tay0 := fun f hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift_leadCoord_mul hP hL C l α hax f hf
  cap := cap
  cap_pos := h0
  cap_lt := h1

theorem isImageCoordinateShift_imageCoordinateShift [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) (l : C.CoordIndex)
    (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit) (hax : C.IsCoordinateTranslation l α) (cap : ℝ) (h0 : 0 < cap) (h1 : cap < 1) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageCoordinateShift P α (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageCoordinateShift hP hL C l α hax cap h0 h1) := by
  intro f z hz n
  change ((PowerSeries.coeff n (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α z) : L) : Ω) = _
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.coeff_transportCoordinateShift, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField_symm_apply_of_eq hL hz]

theorem radiusPow_const_unit (t : ℝ) (d : Unit →₀ ℕ) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow (fun _ => t) d = t ^ d () := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.radiusPow, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

theorem single_unit_eq (d : Unit →₀ ℕ) : Finsupp.single () (d ()) = d := by
  ext; simp

theorem imageCoordinateShift_fixesAtRadius_iff [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) (l : C.CoordIndex)
    (α : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K Unit) (hax : C.IsCoordinateTranslation l α) (cap : ℝ) (h0 : 0 < cap) (h1 : cap < 1) (t : ℝ) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageCoordinateShift hP hL C l α hax cap h0 h1).FixesAtRadius t ↔ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsInvariantUnderPolydisc η (fun _ => t) α := by
  have hn : ∀ (z : L) (a : ℕ), ‖((PowerSeries.coeff a (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α z) : L) : Ω)‖ =
      η.v (coeff (Finsupp.single () a) (α ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm z))) := by
    intro z a; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.coeff_transportCoordinateShift, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField_apply, hP.2.1]
  have hz : ∀ z : L, ‖(z : Ω)‖ = η.v ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm z) := by
    intro z; rw [← hP.2.1, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.apply_equivImageField_symm hL z]
  constructor
  · intro hF f _
    refine ⟨fun d => by rw [hP.1]; exact Algebra.mem_top, fun d => ?_⟩
    have := hF (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL f) (d ())
    change ‖((PowerSeries.coeff (d ()) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL f)) : L) : Ω)‖ * t ^ d () ≤ _ at this
    rw [hn, hz, AlgEquiv.symm_apply_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.single_unit_eq] at this
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.radiusPow_const_unit]; exact this
  · intro hR z a
    change ‖((PowerSeries.coeff a (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.transportCoordinateShift hL α z) : L) : Ω)‖ * t ^ a ≤ _
    rw [hn, hz]
    have := (hR ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.equivImageField hL).symm z) (by rw [hP.1]; exact Algebra.mem_top)).2 (Finsupp.single () a)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.radiusPow_const_unit, Finsupp.single_eq_same] at this
    exact this
end ImageCoordinateShift

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsCoordinateShiftOfRegularDirection : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCoordinateShiftOfRegularDirection vk := by
  intro K _ _ Ω _ _ _ _ η P L σ l α cap hP hL hax h0 h1
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageCoordinateShift hP hL σ l α hax cap h0 h1, rfl, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.isImageCoordinateShift_imageCoordinateShift hP hL σ l α hax cap h0 h1,
    fun t _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageCoordinateShift.imageCoordinateShift_fixesAtRadius_iff hP hL σ l α hax cap h0 h1 t⟩
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
