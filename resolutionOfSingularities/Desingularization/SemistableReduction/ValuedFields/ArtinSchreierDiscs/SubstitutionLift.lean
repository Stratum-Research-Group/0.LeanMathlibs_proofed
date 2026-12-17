import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IntegralSubstitution
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation

section
variable {R : Type u} [CommRing R]

lemma exists_decomposition (f : PowerSeries R) : f = PowerSeries.C (PowerSeries.coeff 0 f) +
    PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X +
    PowerSeries.X ^ 2 * PowerSeries.mk (fun n => PowerSeries.coeff (n + 2) f) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_X_pow_mul']
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul, PowerSeries.coeff_X]

lemma coeff_one_subst {e f : PowerSeries R} (he : PowerSeries.constantCoeff e = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst e f) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 e := by
  have hS : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he
  obtain ⟨e', rfl⟩ := PowerSeries.X_dvd_iff.2 he
  conv_lhs => rw [exists_decomposition f]
  rw [PowerSeries.subst_add hS, PowerSeries.subst_add hS, PowerSeries.subst_mul hS,
    PowerSeries.subst_mul hS, PowerSeries.subst_pow hS, PowerSeries.subst_X hS]
  rw [show PowerSeries.subst (PowerSeries.X * e') (PowerSeries.C (PowerSeries.coeff 0 f)) =
      PowerSeries.C (PowerSeries.coeff 0 f) from PowerSeries.subst_C _,
    show PowerSeries.subst (PowerSeries.X * e') (PowerSeries.C (PowerSeries.coeff 1 f)) =
      PowerSeries.C (PowerSeries.coeff 1 f) from PowerSeries.subst_C _]
  rw [mul_pow, mul_assoc, map_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C,
    PowerSeries.coeff_C_mul]
  simp [PowerSeries.coeff_succ_X_mul, mul_comm]

lemma constantCoeff_subst_powerSeries {e f : PowerSeries R} (he : PowerSeries.constantCoeff e = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst e f) = PowerSeries.constantCoeff f := by
  have hS : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
  rw [PowerSeries.subst_add hS, PowerSeries.subst_mul hS, PowerSeries.subst_X hS,
    show PowerSeries.subst e (PowerSeries.C (PowerSeries.constantCoeff f)) =
      PowerSeries.C (PowerSeries.constantCoeff f) from PowerSeries.subst_C _]
  simp [he]

end

section
variable {K : Type u} [Field K]

lemma subst_ne_zero {a e : PowerSeries K} (ha : a ≠ 0) (he : e ≠ 0) (he0 : PowerSeries.constantCoeff e = 0) :
    PowerSeries.subst e a ≠ 0 := by
  have hS : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he0
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := a), PowerSeries.subst_mul hS,
    PowerSeries.subst_pow hS, PowerSeries.subst_X hS]
  refine mul_ne_zero (pow_ne_zero _ he) fun h => ?_
  have := congrArg PowerSeries.constantCoeff h
  rw [constantCoeff_subst_powerSeries he0, map_zero, PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff] at this
  exact ha this

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def lift (f : PowerSeries P) (hf : IntegralityCondition f) : PowerSeries (SeriesComposition.stalk P) :=
  fun I => ⟨MvPowerSeries.coeff I f, SeriesComposition.mem_integers.2 (hf I)⟩

lemma map_lift (f : PowerSeries P) (hf : IntegralityCondition f) : PowerSeries.map (SeriesComposition.stalk P).subtype (lift f hf) = f := by
  ext n; rfl

lemma map_sub_injective {f g : PowerSeries (SeriesComposition.stalk P)}
    (h : PowerSeries.map (SeriesComposition.stalk P).subtype f = PowerSeries.map (SeriesComposition.stalk P).subtype g) : f = g := by
  ext n
  have := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  exact this

lemma lift_subst {e f : PowerSeries P} (he : IntegralityCondition e) (he0 : PowerSeries.constantCoeff e = 0) (hf : IntegralityCondition f)
    (hef : IntegralityCondition (PowerSeries.subst e f)) : lift (PowerSeries.subst e f) hef = PowerSeries.subst (lift e he) (lift f hf) := by
  have h0 : PowerSeries.constantCoeff (lift e he) = 0 := Subtype.ext (by
    show MvPowerSeries.coeff 0 e = 0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact he0)
  apply map_sub_injective
  rw [map_lift]
  show _ = MvPowerSeries.map (SeriesComposition.stalk P).subtype (PowerSeries.subst (lift e he) (lift f hf))
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0)]
  have h1 : MvPowerSeries.map (SeriesComposition.stalk P).subtype (lift e he) = e := map_lift e he
  rw [h1, map_lift]

lemma isUnit_subst {e f : PowerSeries P} (he : IntegralityCondition e) (he0 : PowerSeries.constantCoeff e = 0)
    (heu : ∃ n, ‖PowerSeries.coeff n e‖ = 1) (hf : IntegralityCondition f) (hfu : ∃ n, ‖PowerSeries.coeff n f‖ = 1) :
    ∃ n, ‖PowerSeries.coeff n (PowerSeries.subst e f)‖ = 1 := by
  have hef : IntegralityCondition (PowerSeries.subst e f) := sub_mem_ideal (fun _ => he0) (fun _ => he) hf
  set ρ := IsLocalRing.residue (SeriesComposition.stalk P)
  have key : ∀ g (hg : IntegralityCondition g), (∃ n, ‖PowerSeries.coeff n g‖ = 1) ↔ PowerSeries.map ρ (lift g hg) ≠ 0 := by
    intro g hg; constructor
    · rintro ⟨n, hn⟩ h
      have := congrArg (PowerSeries.coeff n) h
      rw [PowerSeries.coeff_map, map_zero] at this
      exact (SeriesComposition.residue_ne_zero_iff _).2 hn this
    · intro h
      obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n (PowerSeries.map ρ (lift g hg)) ≠ 0 := by
        by_contra hc; simp only [not_exists, not_not] at hc; exact h (PowerSeries.ext fun n => by rw [hc n, map_zero])
      rw [PowerSeries.coeff_map] at hn
      exact ⟨n, (SeriesComposition.residue_ne_zero_iff _).1 hn⟩
  rw [key _ hef, lift_subst he he0 hf hef]
  have h0 : PowerSeries.constantCoeff (lift e he) = 0 := Subtype.ext (by
    show MvPowerSeries.coeff 0 e = 0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact he0)
  show MvPowerSeries.map ρ (PowerSeries.subst (lift e he) (lift f hf)) ≠ 0
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0)]
  refine subst_ne_zero ((key f hf).1 hfu) ((key e he).1 heu) ?_
  show ρ (PowerSeries.constantCoeff (lift e he)) = 0
  rw [h0, map_zero]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
