import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LogDerivative
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma mk_sum_monomial {S : Subring P} {s p : ℕ} (zz : Fin s → ball S) (cc : (Fin s → Fin p) → ball S) :
    ∑ I, (∏ i, (Ideal.Quotient.mk (smallIdeal S) (zz i)) ^ (I i : ℕ)) * (Ideal.Quotient.mk (smallIdeal S) (cc I)) ^ p =
      Ideal.Quotient.mk (smallIdeal S) (∑ I, (∏ i, zz i ^ (I i : ℕ)) * cc I ^ p) := by
  simp only [map_sum, map_mul, map_prod, map_pow]

lemma coe_sum_monomial {S : Subring P} {s p : ℕ} (zz : Fin s → ball S) (cc : (Fin s → Fin p) → ball S) :
    (((∑ I, (∏ i, zz i ^ (I i : ℕ)) * cc I ^ p : ball S) : S) : P) =
      ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun i => ((zz i : S) : P)) I * ((cc I : S) : P) ^ p := by
  push_cast; rfl

noncomputable instance instFieldResidueField (K' : Subfield P) : Field (ball K'.toSubring ⧸ smallIdeal K'.toSubring) :=
  Ideal.Quotient.field _

lemma span_scalars (K' : Subfield P) {p : ℕ} [Fact p.Prime] {j : ℕ} (u : Fin j → K') (hopb : IsOrthogonalBasis p u)
    (hu1 : ∀ m, ‖(u m : P)‖ ≤ 1) (x : ball K'.toSubring ⧸ smallIdeal K'.toSubring) :
    ∃ c : (Fin j → Fin p) → ball K'.toSubring ⧸ smallIdeal K'.toSubring,
      x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun m => Ideal.Quotient.mk (smallIdeal K'.toSubring)
        (⟨⟨(u m : P), (u m).2⟩, hu1 m⟩ : ball K'.toSubring)) I * c I ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := hopb.1 ⟨((x0 : K'.toSubring) : P), (x0 : K'.toSubring).2⟩
  have hb1 : ∀ I, ‖(b I : P)‖ ≤ 1 := fun I => by
    have h := (hopb.2 b I).1
    rw [← hb] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp (h.trans x0.2)
  let uh : Fin j → ball K'.toSubring := fun m => ⟨⟨(u m : P), (u m).2⟩, hu1 m⟩
  let bh : (Fin j → Fin p) → ball K'.toSubring := fun I => ⟨⟨(b I : P), (b I).2⟩, hb1 I⟩
  refine ⟨fun I => Ideal.Quotient.mk _ (bh I), ?_⟩
  have hx : x0 = ∑ I, (∏ m, uh m ^ (I m : ℕ)) * bh I ^ p := by
    apply Subtype.ext; apply Subtype.ext
    rw [coe_sum_monomial]
    have := congrArg (fun x : K' => (x : P)) hb
    simpa [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial] using this
  rw [hx, ← mk_sum_monomial]
  rfl
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
