import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SmallIdeal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_natCast_eq_one {p : ℕ} [Fact p.Prime] [CharP P p] (n : ℕ) (h : ¬ p ∣ n) :
    ‖(n : P)‖ = 1 := by
  have hp := (Fact.out : p.Prime)
  have hx : (n : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h
  have h1 := ZMod.pow_card_sub_one_eq_one hx
  have h2 := congrArg (ZMod.castHom (dvd_refl p) P) h1
  rw [map_pow, map_natCast, map_one] at h2
  have h3 : ‖(n : P)‖ ^ (p - 1) = 1 := by rw [← norm_pow, h2, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := hp.two_le; omega)).mp h3

lemma coe_natCast_ball (S : Subring P) (n : ℕ) : (((n : ball S) : S) : P) = n := by
  induction n with
  | zero => rfl
  | succ n ih => push_cast; rfl

instance instCharPResidueField (K' : Subfield P) {p : ℕ} [Fact p.Prime] [CharP P p] :
    CharP (ball K'.toSubring ⧸ smallIdeal K'.toSubring) p := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (smallIdeal K'.toSubring)), mk_eq_zero_iff, coe_natCast_ball]
  constructor
  · intro h
    by_contra hn
    rw [norm_natCast_eq_one n hn] at h
    exact lt_irrefl _ h
  · intro h
    rw [(CharP.cast_eq_zero_iff P p n).mpr h, norm_zero]
    exact one_pos

def inclusion (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) :
    ball K'.toSubring →+* ball C where
  toFun x := ⟨⟨((x : K'.toSubring) : P), h (x : K'.toSubring).2⟩, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def residueFieldMap (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) :
    (ball K'.toSubring ⧸ smallIdeal K'.toSubring) →+* (ball C ⧸ smallIdeal C) :=
  Ideal.quotientMap (smallIdeal C) (inclusion K' C h) (fun _ hx => hx)

lemma map_mk (K' : Subfield P) (C : Subring P) (h : K'.toSubring ≤ C) (x : ball K'.toSubring) :
    residueFieldMap K' C h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (inclusion K' C h x) :=
  Ideal.quotientMap_mk

theorem finiteType [CompleteSpace P] (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P)
    (haff : AffineChart K' C a) :
    letI := (residueFieldMap K' C haff.2.2.1).toAlgebra
    Algebra.FiniteType (ball K'.toSubring ⧸ smallIdeal K'.toSubring) (ball C ⧸ smallIdeal C) := by
  classical
  letI := (residueFieldMap K' C haff.2.2.1).toAlgebra
  let ahat : Fin r → ball C := fun ν => ⟨⟨a ν, (haff.1 ν).1⟩, (haff.1 ν).2⟩
  let abar : Fin r → ball C ⧸ smallIdeal C := fun ν => Ideal.Quotient.mk _ (ahat ν)
  refine ⟨⟨Finset.univ.image abar, ?_⟩⟩
  rw [eq_top_iff]
  rintro yb -
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yb
  obtain ⟨F, c, hc, hF⟩ := affine_approx K' C a haff _ (y : C).2 (1 / 2) (by norm_num)
  have hc1 : ∀ K, ‖c K‖ ≤ 1 := fun K => (hc K).2.trans y.2
  let ck : (Fin r →₀ ℕ) → ball K'.toSubring := fun K => ⟨⟨c K, (hc K).1⟩, hc1 K⟩
  let e : ball C := ∑ K ∈ F, inclusion K' C haff.2.2.1 (ck K) * ∏ ν, ahat ν ^ (K ν)
  have he : ((e : C) : P) = ∑ K ∈ F, c K * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K := by
    simp only [e, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    push_cast
    rfl
  have hye : Ideal.Quotient.mk (smallIdeal C) y = Ideal.Quotient.mk (smallIdeal C) e :=
    (mk_eq_iff _ _).mpr (by rw [he]; exact hF.trans_lt (by norm_num))
  rw [hye, map_sum]
  refine Subalgebra.sum_mem _ fun K _ => ?_
  rw [map_mul, map_prod]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun ν _ => ?_)
  · have : Ideal.Quotient.mk (smallIdeal C) (inclusion K' C haff.2.2.1 (ck K)) =
        algebraMap (ball K'.toSubring ⧸ smallIdeal K'.toSubring) (ball C ⧸ smallIdeal C)
          (Ideal.Quotient.mk _ (ck K)) := (map_mk _ _ _ _).symm
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  · rw [map_pow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp [abar])) _
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
