import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NonlinearPartOrder
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateDecomposition
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {σ : Type}

theorem charP_powerSeries : CharP (MvPowerSeries σ R) p := by
  refine charP_of_injective_algebraMap (R := R) ?_ p
  intro a b h
  have := congrArg (constantCoeff (σ := σ) (R := R)) h
  simpa [MvPowerSeries.algebraMap_apply] using this

theorem pow_eq_expand (N : ℕ) (f : MvPowerSeries σ R) :
    f ^ p ^ N = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) (map (iterateFrobenius R p N) f) := by
  have : ExpChar R p := ExpChar.prime hp.out
  rw [← map_expand, map_iterateFrobenius_expand p hp.out.ne_zero f N]

theorem expand_injective (q : ℕ) (hq : q ≠ 0) :
    Function.Injective (expand q hq : MvPowerSeries σ R → MvPowerSeries σ R) := by
  intro f g h
  ext I
  rw [← coeff_expand_smul q hq f I, ← coeff_expand_smul q hq g I, h]

variable [PerfectRing R p]

noncomputable def frobeniusInverse (N : ℕ) : R →+* R := (iterateFrobeniusEquiv R p N).symm.toRingHom

theorem frobenius_frobeniusInv (N : ℕ) (x : R) : iterateFrobenius R p N (frobeniusInverse (p := p) N x) = x :=
  (iterateFrobeniusEquiv R p N).apply_symm_apply x

theorem frobeniusInv_frobenius (N : ℕ) (x : R) : frobeniusInverse (p := p) N (iterateFrobenius R p N x) = x :=
  (iterateFrobeniusEquiv R p N).symm_apply_apply x

theorem map_frobenius_frobeniusInv (N : ℕ) (f : MvPowerSeries σ R) :
    map (iterateFrobenius R p N) (map (frobeniusInverse (p := p) N) f) = f := by
  ext I; simp [frobenius_frobeniusInv]

theorem expand_eq_pow (N : ℕ) (f : MvPowerSeries σ R) :
    expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) f = (map (frobeniusInverse (p := p) N) f) ^ p ^ N := by
  rw [pow_eq_expand (p := p) N, map_frobenius_frobeniusInv]
end

section
variable {R : Type u} [CommRing R] {m : ℕ}
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes

theorem coeff_single_mul (F G : MvPowerSeries (Fin m) R) (l : Fin m) :
    coeff (Finsupp.single l 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single l 1) G + coeff (Finsupp.single l 1) F * constantCoeff G := by
  set F1 := F - C (constantCoeff F) with hF1
  set G1 := G - C (constantCoeff G) with hG1
  have h1 : order 1 F1 := order_one_of_const (by simp [F1])
  have h2 : order 1 G1 := order_one_of_const (by simp [G1])
  have h12 : coeff (Finsupp.single l 1) (F1 * G1) = 0 :=
    (h1.mul h2) _ (by rw [Finsupp.degree_single]; norm_num)
  have hs : Finsupp.single l 1 ≠ (0 : Fin m →₀ ℕ) := by simp
  have eF : F = C (constantCoeff F) + F1 := by rw [hF1]; ring
  have eG : G = C (constantCoeff G) + G1 := by rw [hG1]; ring
  have e : F * G = C (constantCoeff F * constantCoeff G) + C (constantCoeff F) * G1 +
      C (constantCoeff G) * F1 + F1 * G1 := by
    conv_lhs => rw [eF, eG]
    rw [map_mul]; ring
  have cF : coeff (Finsupp.single l 1) F1 = coeff (Finsupp.single l 1) F := by
    simp [F1, coeff_C, hs]
  have cG : coeff (Finsupp.single l 1) G1 = coeff (Finsupp.single l 1) G := by
    simp [G1, coeff_C, hs]
  rw [e, map_add, map_add, map_add, h12, coeff_C, if_neg hs, coeff_C_mul, coeff_C_mul, cF, cG]
  ring
end

section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [CharP P p] [PerfectRing P p] {m : ℕ}
open Desingularization.SemistableReduction.RegularModels.HullDynamics
include hp

noncomputable def partialDerivative (T : series m P →ₐ[P] MvPowerSeries (Fin m) (series m P)) (l : Fin m) (f : series m P) : P :=
  constantCoeff (coeff (Finsupp.single l 1) (T f))

variable {T : series m P →ₐ[P] MvPowerSeries (Fin m) (series m P)}

theorem partialDerivative_add (l : Fin m) (f g : series m P) : partialDerivative T l (f + g) = partialDerivative T l f + partialDerivative T l g := by
  simp [partialDerivative]

theorem partialDerivative_mul (hT0 : ∀ f, constantCoeff (T f) = f) (l : Fin m) (f g : series m P) :
    partialDerivative T l (f * g) = constantCoeff f * partialDerivative T l g + partialDerivative T l f * constantCoeff g := by
  simp only [partialDerivative, map_mul, coeff_single_mul, hT0, map_add]

theorem partialDerivative_C (l : Fin m) (c : P) : partialDerivative T l (C c) = 0 := by
  have h : T (C c) = C (C c) := by
    have e1 : (C c : series m P) = algebraMap P (series m P) c := by
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [e1, T.commutes, MvPowerSeries.algebraMap_apply, ← e1]
  simp [partialDerivative, h, coeff_C]

theorem partialDerivative_pow (hT0 : ∀ f, constantCoeff (T f) = f) (l : Fin m) (h : series m P) (k : ℕ) :
    partialDerivative T l (h ^ k) = (k : P) * constantCoeff h ^ (k - 1) * partialDerivative T l h := by
  induction k with
  | zero => simpa using partialDerivative_C (T := T) l 1
  | succ k ih =>
    rw [pow_succ, partialDerivative_mul hT0, ih, map_pow]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

theorem partialDerivative_pow_char (hT0 : ∀ f, constantCoeff (T f) = f) (l : Fin m) (h : series m P) :
    partialDerivative T l (h ^ p) = 0 := by
  rw [partialDerivative_pow hT0, CharP.cast_eq_zero, zero_mul, zero_mul]

theorem partialDerivative_eq_sum (hT0 : ∀ f, constantCoeff (T f) = f) (l : Fin m) (f : series m P) :
    partialDerivative T l f = ∑ k, partialDerivative T l (X k) * coeff (Finsupp.single k 1) f := by
  classical
  let S : series m P → Prop := fun f => partialDerivative T l f = ∑ k, partialDerivative T l (X k) * coeff (Finsupp.single k 1) f
  have hadd : ∀ f g, S f → S g → S (f + g) := by
    intro f g hf hg; simp only [S] at *
    rw [partialDerivative_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [map_add]; ring
  have hmul : ∀ f g, S f → S g → S (f * g) := by
    intro f g hf hg; simp only [S] at *
    rw [partialDerivative_mul hT0, hf, hg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [coeff_single_mul]; ring
  have hC : ∀ c, S (C c) := by
    intro c; simp only [S]; rw [partialDerivative_C]
    symm; refine Finset.sum_eq_zero fun k _ => ?_; simp [coeff_C]
  have hX : ∀ k', S (X k') := by
    intro k'; simp only [S]
    rw [Finset.sum_eq_single k']
    · simp [coeff_X]
    · intro b _ hb; rw [coeff_X, if_neg, mul_zero]
      intro h; exact hb (Finsupp.single_left_injective one_ne_zero h)
    · simp
  have hpow : ∀ f, S f → ∀ e : ℕ, S (f ^ e) := by
    intro f hf e; induction e with
    | zero => simpa using hC 1
    | succ e ih => rw [pow_succ]; exact hmul _ _ ih hf
  have hmono : ∀ a : Fin m →₀ ℕ, S (MvPowerSeries.monomial a 1) := by
    intro a
    induction a using Finsupp.induction with
    | zero => simpa using hC 1
    | single_add k e a _ _ ih =>
      rw [← mul_one (1 : P), ← monomial_mul_monomial, ← X_pow_eq]
      exact hmul _ _ (hpow _ (hX k) e) ih
  have hp1 : p ^ 1 ≠ 0 := pow_ne_zero 1 hp.out.ne_zero
  have hfrob : ∀ g : series m P, S (expand (p ^ 1) hp1 g) := by
    intro g
    have hc : ∀ k, coeff (Finsupp.single k 1) (expand (p ^ 1) hp1 g) = 0 := fun k =>
      coeff_expand_of_not_dvd (p ^ 1) hp1 g (i := k)
        (by simp only [Finsupp.single_eq_same, pow_one]; exact hp.out.not_dvd_one)
    show partialDerivative T l (expand (p ^ 1) hp1 g) =
      ∑ k, partialDerivative T l (X k) * coeff (Finsupp.single k 1) (expand (p ^ 1) hp1 g)
    rw [Finset.sum_eq_zero (fun k _ => by rw [hc k, mul_zero])]
    rw [expand_eq_pow (p := p) 1, pow_one, partialDerivative_pow_char hT0]
  rw [decomposition_spec (p ^ 1) hp1 f]
  change S _
  have hsum : ∀ s : Finset (Fin m → Fin (p ^ 1)), S (∑ r ∈ s, coordinateRestriction (p ^ 1) r * expand (p ^ 1) hp1 (decomposition (p ^ 1) f r)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using hC 0
    | insert a s _ ih => rw [Finset.sum_insert ‹_›]; exact hadd _ _ (hmul _ _ (hmono _) (hfrob _)) ih
  exact hsum Finset.univ

theorem linear_inv_apply {β : Fin m → series m P} (hT : IsBoundedTaylorSeries β T) :
    ∃ B : Matrix (Fin m) (Fin m) P,
      Matrix.of (fun a l => coeff (Finsupp.single l 1) (β a)) * B = 1 := by
  classical
  set A := Matrix.of (fun a l => coeff (Finsupp.single l 1) (β a))
  set M : Matrix (Fin m) (Fin m) P := Matrix.of fun l k => partialDerivative T l (X k)
  have hd : ∀ l l', partialDerivative T l (β l') = if l = l' then 1 else 0 := by
    intro l l'
    have hs : Finsupp.single l 1 ≠ (0 : Fin m →₀ ℕ) := by simp
    simp only [partialDerivative, hT.2, map_add, coeff_C, if_neg hs, map_zero, zero_add, coeff_X]
    by_cases h : l = l'
    · subst h; simp
    · rw [if_neg, if_neg h, map_zero]
      intro h'; exact h (Finsupp.single_left_injective one_ne_zero h')
  have hMA : M * A.transpose = 1 := by
    ext l l'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hd l l', partialDerivative_eq_sum hT.1]
    rfl
  refine ⟨M.transpose, ?_⟩
  have h2 : A.transpose * M = 1 := mul_eq_one_comm.1 hMA
  have h3 := congrArg Matrix.transpose h2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h3
  exact mul_eq_one_comm.1 h3
end

section
variable {R : Type u} [CommRing R] {m : ℕ}
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes

theorem coeff_expand_frobenius (E : Fin m → MvPowerSeries (Fin m) R) (A B : Matrix (Fin m) (Fin m) R)
    (hE0 : ∀ a, constantCoeff (E a) = 0) (hE1 : ∀ a l, coeff (Finsupp.single l 1) (E a) = A a l)
    (hAB : A * B = 1) :
    ∃ G : Fin m → MvPowerSeries (Fin m) R, (∀ a, constantCoeff (G a) = 0) ∧
      (∀ a, subst G (E a) = X a) ∧ ∀ a, subst E (G a) = X a := by
  obtain ⟨G, hG0, hG1, hGE⟩ := exists_inv E A B hE0 hE1 hAB
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  obtain ⟨H, hH0, -, hHG⟩ := exists_inv G B A hG0 hG1 hBA
  have hEH : E = H := by
    funext a
    have hsG := hasSubst_of_constantCoeff_zero hG0
    have hsH := hasSubst_of_constantCoeff_zero hH0
    calc E a = subst (fun k => X k) (E a) := by rw [subst_self]; rfl
      _ = subst (fun k => subst H (G k)) (E a) := by simp only [hHG]
      _ = subst H (subst G (E a)) := (subst_comp_subst_apply hsG hsH (E a)).symm
      _ = H a := by rw [hGE, subst_X hsH]
  refine ⟨G, hG0, hGE, fun a => ?_⟩
  rw [hEH]; exact hHG a
end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
