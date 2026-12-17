import Desingularization.SemistableReduction.LevelSubgroups.ResidueAction
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma sum_prod_mk_pow_mul_pow_eq_mk {S : Subring P} {s p : ℕ} (zz : Fin s → unitBall S) (cc : (Fin s → Fin p) → unitBall S) :
    ∑ I, (∏ i, (Ideal.Quotient.mk (openUnitBallIdeal S) (zz i)) ^ (I i : ℕ)) * (Ideal.Quotient.mk (openUnitBallIdeal S) (cc I)) ^ p =
      Ideal.Quotient.mk (openUnitBallIdeal S) (∑ I, (∏ i, zz i ^ (I i : ℕ)) * cc I ^ p) := by
  simp only [map_sum, map_mul, map_prod, map_pow]

lemma coe_sum_prod_pow_mul_pow {S : Subring P} {s p : ℕ} (zz : Fin s → unitBall S) (cc : (Fin s → Fin p) → unitBall S) :
    (((∑ I, (∏ i, zz i ^ (I i : ℕ)) * cc I ^ p : unitBall S) : S) : P) =
      ∑ I, basisMonomial (fun i => ((zz i : S) : P)) I * ((cc I : S) : P) ^ p := by
  push_cast; rfl

noncomputable instance instFieldResidueRing (K' : Subfield P) : Field (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) :=
  Ideal.Quotient.field _

lemma exists_residueField_eq_sum_basisMonomial_mul_pow (K' : Subfield P) {p : ℕ} [Fact p.Prime] {j : ℕ} (u : Fin j → K') (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)
    (hu1 : ∀ m, ‖(u m : P)‖ ≤ 1) (x : unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) :
    ∃ c : (Fin j → Fin p) → unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring,
      x = ∑ I, basisMonomial (fun m => Ideal.Quotient.mk (openUnitBallIdeal K'.toSubring)
        (⟨⟨(u m : P), (u m).2⟩, hu1 m⟩ : unitBall K'.toSubring)) I * c I ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := hopb.1 ⟨((x0 : K'.toSubring) : P), (x0 : K'.toSubring).2⟩
  have hb1 : ∀ I, ‖(b I : P)‖ ≤ 1 := fun I => by
    have h := (hopb.2 b I).1
    rw [← hb] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp (h.trans x0.2)
  let uh : Fin j → unitBall K'.toSubring := fun m => ⟨⟨(u m : P), (u m).2⟩, hu1 m⟩
  let bh : (Fin j → Fin p) → unitBall K'.toSubring := fun I => ⟨⟨(b I : P), (b I).2⟩, hb1 I⟩
  refine ⟨fun I => Ideal.Quotient.mk _ (bh I), ?_⟩
  have hx : x0 = ∑ I, (∏ m, uh m ^ (I m : ℕ)) * bh I ^ p := by
    apply Subtype.ext; apply Subtype.ext
    rw [coe_sum_prod_pow_mul_pow]
    have := congrArg (fun x : K' => (x : P)) hb
    simpa [basisMonomial] using this
  rw [hx, ← sum_prod_mk_pow_mul_pow_eq_mk]
  rfl
end

end Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
