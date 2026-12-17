import Desingularization.SemistableReduction.LevelSubgroups.UnitBallResidueRing
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_natCast_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] [CharP P p] (n : ℕ) (h : ¬ p ∣ n) :
    ‖(n : P)‖ = 1 := by
  have hp := (Fact.out : p.Prime)
  have hx : (n : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h
  have h1 := ZMod.pow_card_sub_one_eq_one hx
  have h2 := congrArg (ZMod.castHom (dvd_refl p) P) h1
  rw [map_pow, map_natCast, map_one] at h2
  have h3 : ‖(n : P)‖ ^ (p - 1) = 1 := by rw [← norm_pow, h2, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := hp.two_le; omega)).mp h3

lemma coe_natCast_unitBall (S : Subring P) (n : ℕ) : (((n : unitBall S) : S) : P) = n := by
  induction n with
  | zero => rfl
  | succ n ih => push_cast; rfl

instance instCharPResidueRing (K' : Subfield P) {p : ℕ} [Fact p.Prime] [CharP P p] :
    CharP (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) p := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (openUnitBallIdeal K'.toSubring)), mk_eq_zero_iff_norm_lt_one, coe_natCast_unitBall]
  constructor
  · intro h
    by_contra hn
    rw [norm_natCast_eq_one_of_not_dvd n hn] at h
    exact lt_irrefl _ h
  · intro h
    rw [(CharP.cast_eq_zero_iff P p n).mpr h, norm_zero]
    exact one_pos

def unitBallInclusion (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) :
    unitBall K'.toSubring →+* unitBall C where
  toFun x := ⟨⟨((x : K'.toSubring) : P), h (x : K'.toSubring).2⟩, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def residueRingMap (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) :
    (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) →+* (unitBall C ⧸ openUnitBallIdeal C) :=
  Ideal.quotientMap (openUnitBallIdeal C) (unitBallInclusion K' C h) (fun _ hx => hx)

lemma residueRingMap_mk (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) (x : unitBall K'.toSubring) :
    residueRingMap K' C h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (unitBallInclusion K' C h x) :=
  Ideal.quotientMap_mk

theorem finiteType_residueRing [CompleteSpace P] (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P)
    (haff : IsAffinoidPresentation K' C a) :
    letI := (residueRingMap K' C haff.2.2.1).toAlgebra
    Algebra.FiniteType (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C) := by
  classical
  letI := (residueRingMap K' C haff.2.2.1).toAlgebra
  let ahat : Fin r → unitBall C := fun ν => ⟨⟨a ν, (haff.1 ν).1⟩, (haff.1 ν).2⟩
  let abar : Fin r → unitBall C ⧸ openUnitBallIdeal C := fun ν => Ideal.Quotient.mk _ (ahat ν)
  refine ⟨⟨Finset.univ.image abar, ?_⟩⟩
  rw [eq_top_iff]
  rintro yb -
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  obtain ⟨F, c, hc, hF⟩ := exists_monomial_approx_of_isAffinoidPresentation K' C a haff _ (y : C).2 (1 / 2) (by norm_num)
  have hc1 : ∀ K, ‖c K‖ ≤ 1 := fun K => (hc K).2.trans y.2
  let ck : (Fin r →₀ ℕ) → unitBall K'.toSubring := fun K => ⟨⟨c K, (hc K).1⟩, hc1 K⟩
  let e : unitBall C := ∑ K ∈ F, unitBallInclusion K' C haff.2.2.1 (ck K) * ∏ ν, ahat ν ^ (K ν)
  have he : ((e : C) : P) = ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K := by
    simp only [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    push_cast
    rfl
  have hye : Ideal.Quotient.mk (openUnitBallIdeal C) y = Ideal.Quotient.mk (openUnitBallIdeal C) e :=
    (mk_eq_mk_iff_norm_sub_lt_one _ _).mpr (by rw [he]; exact hF.trans_lt (by norm_num))
  rw [hye, map_sum]
  refine Subalgebra.sum_mem _ fun K _ => ?_
  rw [map_mul, map_prod]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun ν _ => ?_)
  · have : Ideal.Quotient.mk (openUnitBallIdeal C) (unitBallInclusion K' C haff.2.2.1 (ck K)) =
        algebraMap (unitBall K'.toSubring ⧸ openUnitBallIdeal K'.toSubring) (unitBall C ⧸ openUnitBallIdeal C)
          (Ideal.Quotient.mk _ (ck K)) := (residueRingMap_mk _ _ _ _).symm
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  · rw [map_pow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp [abar])) _
end

end Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
