import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionCoefficientNorm
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPolynomial

section
variable {P : Type u} [CommRing P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma coeff_pow_self (f : PowerSeries P) (N : ℕ) :
    PowerSeries.coeff (p ^ N) (f ^ p ^ N) = (PowerSeries.coeff 1 f) ^ p ^ N := by
  have hq : p ^ N ≠ 0 := (pow_pos (Fact.out : p.Prime).pos N).ne'
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
  rw [add_pow_char_pow, mul_pow, map_add, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    ← map_pow PowerSeries.C, PowerSeries.coeff_C, if_neg hq, add_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mk]

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

variable (N : ℕ) (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1)
  (F : CoordinateFrame U.I (coefficientBounds B N hι)) (Θ : Matrix (Fin F.m) (Fin F.m) (PowerSeries (residue U.K')))
  (hΘ : ∀ i, DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C (F.y i)) -
    ∑ i', C (Θ i i') * map PowerSeries.C (F.y i') ∈ U.I.map (map (PowerSeries.C (R := residue U.K'))))

include hΘ in
lemma twist_coeffSeq (i : Fin F.m) (n : ℕ) :
    coefficientNorm n (DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C (F.y i))) -
      ∑ i', C (PowerSeries.coeff n (Θ i i')) * F.y i' ∈ U.I := by
  have := coeffNormalization_mem_of_mem_map U.I n (hΘ i)
  rwa [map_sub, map_sum, Finset.sum_congr rfl fun i' _ => coeffNormalization_C_mul_mapC n (Θ i i') (F.y i')] at this

include hΘ in
lemma twist_zero : Θ.map (PowerSeries.coeff 0) = 1 := by
  ext i i'
  have h := twist_coeffSeq B N hι F Θ hΘ i 0
  rw [coefficientNorm_zero_substitution _ (seriesMap_zero B)] at h
  have hyi : F.y i = ∑ i'', C (if i = i'' then (1 : residue U.K') else 0) * F.y i'' := by
    simp [apply_ite C]
  rw [hyi, ← Finset.sum_sub_distrib] at h
  simp_rw [← sub_mul, ← map_sub] at h
  have := congrFun (coeffRepresentation_unique F _ h) i'
  rw [Matrix.map_apply, Matrix.one_apply]
  simp only [Pi.zero_apply, sub_eq_zero] at this
  rw [← this]

include hΘ in
lemma twist_dvd (i i' : Fin F.m) (n : ℕ) (hn : PowerSeries.coeff n (Θ i i') ≠ 0) : p ^ N ∣ n := by
  by_contra hdvd
  have h1 := (coefficientNorm_substitution_mem_coefficientBounds B N hι (F.y i) (F.mem i) n).2 hdvd
  have h := twist_coeffSeq B N hι F Θ hΘ i n
  have h2 : ∑ i'', C (PowerSeries.coeff n (Θ i i'')) * F.y i'' ∈ U.I := by
    have := U.I.sub_mem h1 h
    rwa [sub_sub_cancel] at this
  exact hn (congrFun (coeffRepresentation_unique F _ h2) i')

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
