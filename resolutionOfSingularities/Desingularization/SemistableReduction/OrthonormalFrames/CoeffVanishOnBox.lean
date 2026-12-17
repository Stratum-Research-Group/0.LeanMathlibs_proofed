import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlag
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries

section
variable {σ R : Type*} [CommRing R]

def CoeffVanishOnBox (e : ℕ) (d : MvPowerSeries σ R) : Prop :=
  ∀ I : σ →₀ ℕ, (∀ m, I m < e) → coeff I d = 0

lemma CoeffVanishOnBox.sub {e : ℕ} {d d' : MvPowerSeries σ R} (h : CoeffVanishOnBox e d) (h' : CoeffVanishOnBox e d') :
    CoeffVanishOnBox e (d - d') := fun I hI => by simp [h I hI, h' I hI]

lemma CoeffVanishOnBox.mul_left {e : ℕ} {d : MvPowerSeries σ R} (a : MvPowerSeries σ R) (h : CoeffVanishOnBox e d) :
    CoeffVanishOnBox e (a * d) := by
  classical
  intro I hI
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx : x.1 + x.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have : ∀ m, x.2 m < e := fun m => lt_of_le_of_lt (by rw [← hx, Finsupp.add_apply]; omega) (hI m)
  rw [h x.2 this, mul_zero]

lemma coeffVanishOnBox_sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → MvPowerSeries σ R)
    (h : ∀ i ∈ s, CoeffVanishOnBox e (f i)) : CoeffVanishOnBox e (∑ i ∈ s, f i) := by
  intro I hI
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi I hI

lemma CoeffVanishOnBox.pow_char {p : ℕ} [Fact p.Prime] [CharP R p] {N : ℕ} {d : MvPowerSeries σ R}
    (h : CoeffVanishOnBox (p ^ N) d) : CoeffVanishOnBox (p ^ (N + 1)) (d ^ p) := by
  classical
  have : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro I hI
  rw [← map_frobenius_expand p hp, coeff_map]
  by_cases hdiv : ∀ i, p ∣ I i
  · let I' : σ →₀ ℕ := Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) I
    have hI' : I = p • I' := by
      ext i
      simp only [I', Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact (Nat.mul_div_cancel' (hdiv i)).symm
    rw [hI', coeff_expand_smul]
    have : ∀ m, I' m < p ^ N := by
      intro m
      simp only [I', Finsupp.mapRange_apply]
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hp), ← pow_succ]
      exact hI m
    rw [h I' this, map_zero]
  · push Not at hdiv
    obtain ⟨i, hi⟩ := hdiv
    rw [coeff_expand_of_not_dvd p hp d hi, map_zero]

lemma eq_zero_of_forall_coeffVanishOnBox_pow {p : ℕ} (hp : 1 < p) {d : MvPowerSeries σ R}
    (h : ∀ N, CoeffVanishOnBox (p ^ N) d) : d = 0 := by
  classical
  ext I
  rw [coeff_zero]
  apply h (∑ m ∈ I.support, I m) I
  intro m
  refine lt_of_le_of_lt ?_ (Nat.lt_pow_self hp)
  by_cases hm : m ∈ I.support
  · exact Finset.single_le_sum (f := fun m => I m) (fun _ _ => Nat.zero_le _) hm
  · rw [Finsupp.notMem_support_iff.mp hm]; exact Nat.zero_le _

lemma constantCoeff_subst_of_constantCoeff_eq_zero {τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  rw [constantCoeff_subst hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨s, hs'⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [Finsupp.prod, map_prod, Finset.prod_eq_zero hs' (by
      rw [map_pow, ha, zero_pow (Finsupp.mem_support_iff.mp hs')]), smul_zero]

end

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries
