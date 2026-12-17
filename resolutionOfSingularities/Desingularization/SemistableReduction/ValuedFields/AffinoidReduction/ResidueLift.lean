import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AlgebraicGenerator
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedComposition
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

noncomputable def lift (f : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (stalk P) :=
  fun I => if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, mem_integers.2 h⟩ else 0

lemma coeff_lift (f : MvPowerSeries (Fin m) P) (I : Fin m →₀ ℕ) :
    coeff I (lift f) = if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, mem_integers.2 h⟩ else 0 := rfl

lemma map_lift {f : MvPowerSeries (Fin m) P} (hf : IntegralityCondition f) : map valuationSubringInclusion (lift f) = f := by
  ext I
  rw [coeff_map, coeff_lift, dif_pos (hf I)]; rfl

lemma map_integersInclusion_injective :
    Function.Injective (map (valuationSubringInclusion (P := P)) : MvPowerSeries (Fin m) (stalk P) → MvPowerSeries (Fin m) P) := by
  intro a b h
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map, coeff_map] at this
  exact this

lemma eval_lift {n : Type} (V : n → MvPowerSeries (Fin m) P) (hV : ∀ i, IntegralityCondition (V i))
    (F : MvPolynomial n (stalk P)) :
    map valuationSubringInclusion (MvPolynomial.eval₂ C (fun i => lift (V i)) F) = MvPolynomial.eval₂ C V (F.map valuationSubringInclusion) := by
  rw [show map valuationSubringInclusion (MvPolynomial.eval₂ C (fun i => lift (V i)) F) =
    (map (σ := Fin m) (valuationSubringInclusion (P := P))) (MvPolynomial.eval₂ C (fun i => lift (V i)) F) from rfl,
    MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  congr 1
  · ext a : 1; simp [map_C]
  · funext i; exact map_lift (hV i)

lemma reduction_eval {n : Type} (W : n → MvPowerSeries (Fin m) (stalk P)) (F : MvPolynomial n (stalk P)) :
    map (IsLocalRing.residue (stalk P)) (MvPolynomial.eval₂ C W F) =
      MvPolynomial.eval₂ C (fun i => map (IsLocalRing.residue (stalk P)) (W i))
        (F.map (IsLocalRing.residue (stalk P))) := by
  rw [show map (IsLocalRing.residue (stalk P)) (MvPolynomial.eval₂ C W F) =
    (map (σ := Fin m) (IsLocalRing.residue (stalk P))) (MvPolynomial.eval₂ C W F) from rfl,
    MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  congr 1
  ext a : 1; simp [map_C]

lemma reduction_C {f : MvPowerSeries (Fin m) P} (x : stalk P) (h0 : constantCoeff f = x)
    (hI : ∀ I, I ≠ 0 → ‖coeff I f‖ < 1) :
    map (IsLocalRing.residue (stalk P)) (lift f) = C (restriction x) := by
  ext I
  rw [coeff_map, coeff_C, coeff_lift]
  by_cases h : I = 0
  · subst h
    rw [if_pos rfl]
    have e : coeff 0 f = x := by rw [coeff_zero_eq_constantCoeff_apply, h0]
    rw [dif_pos (by rw [e]; exact norm_le_one x)]
    congr 1; exact Subtype.ext e
  · rw [if_neg h, dif_pos (hI I h).le]
    exact (residue_eq_zero_iff _).2 (hI I h)

lemma supNorm_lt_one {f : MvPowerSeries (Fin m) P} (hR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (h : ∀ I, ‖coeff I f‖ < 1) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f < 1 := by
  classical
  have hfin := hR (1 / 2) (by norm_num)
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨I₀, -, hI₀⟩ := hfin.toFinset.exists_max_image (fun I => ‖coeff I f‖) hne
    refine lt_of_le_of_lt (supNorm_le (C := max (1 / 2) ‖coeff I₀ f‖) (le_max_of_le_left (by norm_num))
      fun I => ?_) (max_lt (by norm_num) (h I₀))
    by_cases hI : I ∈ hfin.toFinset
    · exact le_max_of_le_right (hI₀ I hI)
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI
      exact le_max_of_le_left hI.le
  · refine lt_of_le_of_lt (supNorm_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
    by_contra hI
    exact hne ⟨I, by simpa using (not_le.1 hI).le⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
