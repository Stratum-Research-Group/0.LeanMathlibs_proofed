import Desingularization.SemistableReduction.InitialFrames.AlgebraicValues
import Desingularization.SemistableReduction.TaylorPolydiscs.TateAlgebraComposition
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

noncomputable def liftToUnitBall (f : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
  fun I => if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0

lemma coeff_liftToUnitBall (f : MvPowerSeries (Fin m) P) (I : Fin m →₀ ℕ) :
    coeff I (liftToUnitBall f) = if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0 := rfl

lemma map_unitBallSubtype_liftToUnitBall {f : MvPowerSeries (Fin m) P} (hf : CoeffsNormLeOne f) : map unitBallSubtype (liftToUnitBall f) = f := by
  ext I
  rw [coeff_map, coeff_liftToUnitBall, dif_pos (hf I)]; rfl

lemma map_unitBallSubtype_injective :
    Function.Injective (map (unitBallSubtype (P := P)) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) → MvPowerSeries (Fin m) P) := by
  intro a b h
  ext I
  have hc := congrArg (coeff I) h
  rw [coeff_map, coeff_map] at hc
  exact hc

lemma map_unitBallSubtype_eval₂_liftToUnitBall {n : Type} (V : n → MvPowerSeries (Fin m) P) (hV : ∀ i, CoeffsNormLeOne (V i))
    (F : MvPolynomial n (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    map unitBallSubtype (MvPolynomial.eval₂ C (fun i => liftToUnitBall (V i)) F) = MvPolynomial.eval₂ C V (F.map unitBallSubtype) := by
  rw [show map unitBallSubtype (MvPolynomial.eval₂ C (fun i => liftToUnitBall (V i)) F) =
    (map (σ := Fin m) (unitBallSubtype (P := P))) (MvPolynomial.eval₂ C (fun i => liftToUnitBall (V i)) F) from rfl,
    MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  congr 1
  · ext a : 1; simp [map_C]
  · funext i; exact map_unitBallSubtype_liftToUnitBall (hV i)

lemma map_residue_eval₂ {n : Type} (W : n → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (F : MvPolynomial n (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (MvPolynomial.eval₂ C W F) =
      MvPolynomial.eval₂ C (fun i => map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (W i))
        (F.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))) := by
  rw [show map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (MvPolynomial.eval₂ C W F) =
    (map (σ := Fin m) (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))) (MvPolynomial.eval₂ C W F) from rfl,
    MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  congr 1
  ext a : 1; simp [map_C]

lemma map_residue_liftToUnitBall_eq_C {f : MvPowerSeries (Fin m) P} (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (h0 : constantCoeff f = x)
    (hI : ∀ I, I ≠ 0 → ‖coeff I f‖ < 1) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (liftToUnitBall f) = C (residue x) := by
  ext I
  rw [coeff_map, coeff_C, coeff_liftToUnitBall]
  by_cases h : I = 0
  · subst h
    rw [if_pos rfl]
    have e : coeff 0 f = x := by rw [coeff_zero_eq_constantCoeff_apply, h0]
    rw [dif_pos (by rw [e]; exact norm_coe_le_one x)]
    congr 1; exact Subtype.ext e
  · rw [if_neg h, dif_pos (hI I h).le]
    exact (residue_eq_zero_iff_norm_lt_one _).2 (hI I h)

lemma supNorm_lt_one_of_forall_norm_coeff_lt_one {f : MvPowerSeries (Fin m) P} (hR : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (h : ∀ I, ‖coeff I f‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  classical
  have hfin := hR (1 / 2) (by norm_num)
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨I₀, -, hI₀⟩ := hfin.toFinset.exists_max_image (fun I => ‖coeff I f‖) hne
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (C := max (1 / 2) ‖coeff I₀ f‖) (le_max_of_le_left (by norm_num))
      fun I => ?_) (max_lt (by norm_num) (h I₀))
    by_cases hI : I ∈ hfin.toFinset
    · exact le_max_of_le_right (hI₀ I hI)
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI
      exact le_max_of_le_left hI.le
  · refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
    by_contra hI
    exact hne ⟨I, by simpa using (not_le.1 hI).le⟩

end Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
