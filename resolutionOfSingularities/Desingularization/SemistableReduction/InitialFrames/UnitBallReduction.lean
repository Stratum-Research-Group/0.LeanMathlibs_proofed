import Desingularization.SemistableReduction.InitialFrames.GeometricApproximation
import Desingularization.CompleteValuedFields.IntegralSeries
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

abbrev UnitBallResidueField (F : Type u) [NormedField F] [IsUltrametricDist F] := IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)
noncomputable abbrev residueHom (F : Type u) [NormedField F] [IsUltrametricDist F] : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F →+* UnitBallResidueField F :=
  IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)

noncomputable def liftValuationRing (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) := fun I =>
  if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0

noncomputable abbrev mapSubtype (F : Type u) [NormedField F] [IsUltrametricDist F] (m : ℕ) :
    MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype

lemma coeff_liftValuationRing (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (I) (h : ‖coeff I f‖ ≤ 1) : ((coeff I (liftValuationRing f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = coeff I f := by
  show ((liftValuationRing f I : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = _
  simp [liftValuationRing, h]

lemma mapSubtype_liftValuationRing {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffsNormLeOne f) : mapSubtype F m (liftValuationRing f) = f := by
  ext I
  rw [coeff_map]
  exact coeff_liftValuationRing f I (hf I)

lemma liftValuationRing_mapSubtype (g : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) : liftValuationRing (mapSubtype F m g) = g := by
  ext I
  rw [coeff_liftValuationRing _ _ (by rw [coeff_map]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (coeff I g).2), coeff_map]
  rfl

lemma coeffsNormLeOne_mapSubtype (g : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) : CoeffsNormLeOne (mapSubtype F m g) := fun I => by
  rw [coeff_map]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (coeff I g).2

lemma mapSubtype_injective : Function.Injective (mapSubtype F m) := fun a b h => by
  rw [← liftValuationRing_mapSubtype a, ← liftValuationRing_mapSubtype b, h]

lemma liftValuationRing_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : liftValuationRing (f + g) = liftValuationRing f + liftValuationRing g :=
  mapSubtype_injective (by rw [map_add, mapSubtype_liftValuationRing hf, mapSubtype_liftValuationRing hg, mapSubtype_liftValuationRing (fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I)))])

lemma liftValuationRing_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : liftValuationRing (f * g) = liftValuationRing f * liftValuationRing g :=
  mapSubtype_injective (by rw [map_mul, mapSubtype_liftValuationRing hf, mapSubtype_liftValuationRing hg, mapSubtype_liftValuationRing (coeffsNormLeOne_mul hf hg)])

noncomputable def reduction (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : MvPowerSeries (Fin m) (UnitBallResidueField F) := map (residueHom F) (liftValuationRing f)

lemma reduction_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : reduction (f + g) = reduction f + reduction g := by
  rw [reduction, liftValuationRing_add hf hg, map_add]
  rfl

lemma reduction_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : reduction (f * g) = reduction f * reduction g := by
  rw [reduction, liftValuationRing_mul hf hg, map_mul]
  rfl

lemma coeffsNormLeOne_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffsNormLeOne_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, CoeffsNormLeOne (f i)) :
    CoeffsNormLeOne (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro I; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeffsNormLeOne_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, CoeffsNormLeOne (f i)) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := liftValuationRing_mapSubtype (F := F) (m := m) 0
    rw [map_zero] at this
    simp [reduction, this]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduction_add (h a (Finset.mem_insert_self a s))
        (coeffsNormLeOne_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma coeff_reduction (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (I) : coeff I (reduction f) = residueHom F (coeff I (liftValuationRing f)) := by
  rw [reduction, coeff_map]

lemma reduction_eq_zero_of_norm_coeff_lt_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (h : ∀ I, ‖coeff I f‖ < 1) : reduction f = 0 := by
  ext I
  rw [coeff_reduction, map_zero]
  by_contra hne
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
  rw [coeff_liftValuationRing f I (h I).le] at this
  exact absurd this (h I).ne

lemma norm_coeff_eq_one_of_coeff_reduction_ne_zero {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffsNormLeOne f) {I} (h : coeff I (reduction f) ≠ 0) :
    ‖coeff I f‖ = 1 := by
  rw [coeff_reduction] at h
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 h
  rwa [coeff_liftValuationRing f I (hf I)] at this

lemma reduction_monomial_one (J : Fin m →₀ ℕ) :
    reduction (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = monomial J (1 : UnitBallResidueField F) := by
  classical
  ext I
  rw [coeff_reduction, coeff_monomial]
  have hI : ‖coeff I (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)‖ ≤ 1 := by
    rw [coeff_monomial]; split_ifs <;> simp
  have : coeff I (liftValuationRing (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) = if I = J then 1 else 0 := by
    apply Subtype.ext; rw [coeff_liftValuationRing _ _ hI, coeff_monomial]; split_ifs <;> rfl
  rw [this]; split_ifs <;> simp

lemma exists_mvPolynomial_eq_reduction_of_restricted {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ q : MvPolynomial (Fin m) (UnitBallResidueField F), (q : MvPowerSeries (Fin m) (UnitBallResidueField F)) = reduction f := by
  classical
  set S := (hf 1 one_pos).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (coeff I (reduction f)), ?_⟩
  ext J
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · symm
    have hJ : ‖coeff J f‖ < 1 := by
      by_contra h'
      push Not at h'
      exact h (by simp [S, h'])
    rw [coeff_reduction]
    by_contra hne
    have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
    rw [coeff_liftValuationRing f J hJ.le] at this
    exact absurd this hJ.ne

end
end Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation
