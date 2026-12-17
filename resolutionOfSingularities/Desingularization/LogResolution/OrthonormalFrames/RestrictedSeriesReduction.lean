import Desingularization.LogResolution.OrthonormalFrames.ExactRepresentation
import Desingularization.CompleteValuedFields.IntegralSeries
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

abbrev ResidueField (F : Type u) [NormedField F] [IsUltrametricDist F] := IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)
noncomputable abbrev residueHom (F : Type u) [NormedField F] [IsUltrametricDist F] : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F →+* ResidueField F :=
  IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)

noncomputable def liftCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) := fun I =>
  if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0

noncomputable abbrev mapSubtypeHom (F : Type u) [NormedField F] [IsUltrametricDist F] (m : ℕ) :
    MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype

lemma coeff_liftCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (I) (h : ‖coeff I f‖ ≤ 1) : ((coeff I (liftCoeffs f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = coeff I f := by
  show ((liftCoeffs f I : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = _
  simp [liftCoeffs, h]

lemma mapSubtypeHom_liftCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) : mapSubtypeHom F m (liftCoeffs f) = f := by
  ext I
  rw [coeff_map]
  exact coeff_liftCoeffs f I (hf I)

lemma liftCoeffs_mapSubtypeHom (g : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) : liftCoeffs (mapSubtypeHom F m g) = g := by
  ext I
  rw [coeff_liftCoeffs _ _ (by rw [coeff_map]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (coeff I g).2), coeff_map]
  rfl

lemma coeffNormLeOne_mapSubtypeHom (g : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) : CoeffNormLeOne (mapSubtypeHom F m g) := fun I => by
  rw [coeff_map]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (coeff I g).2

lemma mapSubtypeHom_injective : Function.Injective (mapSubtypeHom F m) := fun a b h => by
  rw [← liftCoeffs_mapSubtypeHom a, ← liftCoeffs_mapSubtypeHom b, h]

lemma liftCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : liftCoeffs (f + g) = liftCoeffs f + liftCoeffs g :=
  mapSubtypeHom_injective (by rw [map_add, mapSubtypeHom_liftCoeffs hf, mapSubtypeHom_liftCoeffs hg, mapSubtypeHom_liftCoeffs (fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I)))])

lemma liftCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : liftCoeffs (f * g) = liftCoeffs f * liftCoeffs g :=
  mapSubtypeHom_injective (by rw [map_mul, mapSubtypeHom_liftCoeffs hf, mapSubtypeHom_liftCoeffs hg, mapSubtypeHom_liftCoeffs (coeffNormLeOne_mul hf hg)])

noncomputable def reduction (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : MvPowerSeries (Fin m) (ResidueField F) := map (residueHom F) (liftCoeffs f)

lemma reduction_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : reduction (f + g) = reduction f + reduction g := by
  rw [reduction, liftCoeffs_add hf hg, map_add]
  rfl

lemma reduction_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : reduction (f * g) = reduction f * reduction g := by
  rw [reduction, liftCoeffs_mul hf hg, map_mul]
  rfl

lemma coeffNormLeOne_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffNormLeOne_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, CoeffNormLeOne (f i)) :
    CoeffNormLeOne (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro I; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeffNormLeOne_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, CoeffNormLeOne (f i)) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := liftCoeffs_mapSubtypeHom (F := F) (m := m) 0
    rw [map_zero] at this
    simp [reduction, this]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduction_add (h a (Finset.mem_insert_self a s))
        (coeffNormLeOne_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma coeff_reduction (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (I) : coeff I (reduction f) = residueHom F (coeff I (liftCoeffs f)) := by
  rw [reduction, coeff_map]

lemma reduction_eq_zero {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (h : ∀ I, ‖coeff I f‖ < 1) : reduction f = 0 := by
  ext I
  rw [coeff_reduction, map_zero]
  by_contra hne
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
  rw [coeff_liftCoeffs f I (h I).le] at this
  exact absurd this (h I).ne

lemma norm_coeff_eq_one_of_reduction_ne {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) {I} (h : coeff I (reduction f) ≠ 0) :
    ‖coeff I f‖ = 1 := by
  rw [coeff_reduction] at h
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 h
  rwa [coeff_liftCoeffs f I (hf I)] at this

lemma reduction_monomial (J : Fin m →₀ ℕ) :
    reduction (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = monomial J (1 : ResidueField F) := by
  classical
  ext I
  rw [coeff_reduction, coeff_monomial]
  have hI : ‖coeff I (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)‖ ≤ 1 := by
    rw [coeff_monomial]; split_ifs <;> simp
  have : coeff I (liftCoeffs (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) = if I = J then 1 else 0 := by
    apply Subtype.ext; rw [coeff_liftCoeffs _ _ hI, coeff_monomial]; split_ifs <;> rfl
  rw [this]; split_ifs <;> simp

lemma exists_polynomial_eq_reduction_of_isRestricted {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ q : MvPolynomial (Fin m) (ResidueField F), (q : MvPowerSeries (Fin m) (ResidueField F)) = reduction f := by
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
    rw [coeff_liftCoeffs f J hJ.le] at this
    exact absurd this hJ.ne

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation
