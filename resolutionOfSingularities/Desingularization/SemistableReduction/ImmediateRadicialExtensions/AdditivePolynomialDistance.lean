import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DistToSubfield
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AdditivePolynomialDistanceReduction
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
open Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis

theorem additivePolynomialDistReduction_of_equalDegree {p : ℕ} [hp : Fact p.Prime] (h : AdditivePolynomialDistReductionEqualDegree.{u} p) : AdditivePolynomialDistReduction.{u} p := by
  intro M _ _ _ K' K1 hsph hroots j e u s θ g hu hG hw hmon hg h0 hder hK1 himm N c d α hα htop ξ
    hdd hrel
  have hder' : (Polynomial.derivative g).eval θ ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hder; exact zero_ne_one hder
  have hbase := isOrthonormalPowBasis_reducedMonomial_adjoin_simple_root (p := p) K' K1 u s θ g hu hw (fun i => (hg i).1) h0 hder' hK1
  set D := Finset.univ.sup d with hD
  have hdD : ∀ l, d l ≤ D := fun l => Finset.le_sup (Finset.mem_univ l)
  have hON : ∀ l, ∃ (T : Type) (_ : Fintype T) (γ : T → M), IsOrthonormalPowBasis (p ^ (D - d l)) γ K1 :=
    fun l => IsOrthonormalPowBasis.exists_of_pow_one hbase _
  choose T hT γ hγ using hON
  let := hT
  choose a ha using fun l => (hγ l).span (ξ l)
  let eqv := Fintype.equivFin (Σ l, T l)
  let α' : Fin (Fintype.card (Σ l, T l)) → ℕ → Fin c → M := fun n i b =>
    shiftedCoeff (p := p) (γ (eqv.symm n).1) (D - d (eqv.symm n).1) (fun i => α (eqv.symm n).1 i b)
      (eqv.symm n).2 i
  let ξ' : Fin (Fintype.card (Σ l, T l)) → M := fun n => a (eqv.symm n).1 (eqv.symm n).2
  have hsum : ∀ F : (Σ l, T l) → M, ∑ n, F (eqv.symm n) = ∑ l, ∑ t, F ⟨l, t⟩ := fun F => by
    rw [Equiv.sum_comp eqv.symm F, Fintype.sum_sigma]
  have hsum' : ∀ (F : (Σ l, T l) → M) (G : Fin (Fintype.card (Σ l, T l)) → M),
      (∀ n, G n = F (eqv.symm n)) → ∑ n, G n = ∑ l, ∑ t, F ⟨l, t⟩ := fun F G hG => by
    rw [Finset.sum_congr rfl (fun n _ => hG n)]; exact hsum F
  have key := h M K' K1 hsph hroots j e u s θ g hu hG hw hmon hg h0 hder hK1 himm _ c D α' ?_ ?_ ξ'
    ?_ ?_
  · intro l
    refine distToSubfield_lt_one_of_coeffs (hγ l) (ξ l) (a l) (ha l) fun t => ?_
    have := key (eqv ⟨l, t⟩)
    simp only [ξ'] at this; rw [Equiv.symm_apply_apply] at this; exact this
  · intro n i b
    simp only [α', shiftedCoeff]
    split_ifs
    · refine ⟨K1.mul_mem (hα _ _ _).1 (K1.pow_mem ((hγ _).mem _) _), ?_⟩
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (hα _ _ _).2 (by positivity) (pow_le_one₀ (norm_nonneg _) ((hγ _).le1 _))
    · exact ⟨K1.zero_mem, by simp⟩
  · intro y n0
    set X : Fin N → M := fun l => ∑ t, γ l t * y (eqv ⟨l, t⟩) ^ p ^ (D - d l) with hX
    obtain ⟨b, hb⟩ := htop X (eqv.symm n0).1
    refine ⟨b, ?_⟩
    have hS : ∑ n, α' n D b * y n ^ p ^ D = ∑ l, α l (d l) b * X l ^ p ^ d l := by
      let F : (Σ l, T l) → M := fun x => shiftedCoeff (p := p) (γ x.1) (D - d x.1)
          (fun i => α x.1 i b) x.2 D * y (eqv x) ^ p ^ D
      have e : ∀ n, α' n D b * y n ^ p ^ D = F (eqv.symm n) := by
        intro n; simp [α', F]
      refine (hsum' F _ e).trans ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      have := sum_shiftedCoeff_last_mul_pow (p := p) (k := D - d l) (d := d l) (γ l) (fun t => y (eqv ⟨l, t⟩))
        (fun i => α l i b)
      rwa [Nat.sub_add_cancel (hdD l)] at this
    rw [hS]
    refine le_trans ?_ hb
    have ho := (hγ (eqv.symm n0).1).orth (fun t => y (eqv ⟨(eqv.symm n0).1, t⟩)) (eqv.symm n0).2
    have hy : y n0 = y (eqv ⟨(eqv.symm n0).1, (eqv.symm n0).2⟩) := by simp
    rw [hy]
    calc ‖y (eqv ⟨(eqv.symm n0).1, (eqv.symm n0).2⟩)‖ ^ p ^ D
        = (‖y (eqv ⟨(eqv.symm n0).1, (eqv.symm n0).2⟩)‖ ^ p ^ (D - d (eqv.symm n0).1)) ^
            p ^ d (eqv.symm n0).1 := by
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (hdD _)]
      _ ≤ ‖X (eqv.symm n0).1‖ ^ p ^ d (eqv.symm n0).1 :=
          pow_le_pow_left₀ (by positivity) ho _
  · intro n
    have := distToSubfield_coeff_pow_le (hγ _) (ξ _) (a _) (ha _) (eqv.symm n).2
    exact (pow_le_one_iff_of_nonneg (distToSubfield_nonneg _ _) (pow_ne_zero _ hp.out.ne_zero)).1
      (this.trans (hdd _))
  · intro b
    have e : ∑ n, ∑ i ∈ Finset.range (D + 1), α' n i b * ξ' n ^ p ^ i =
        ∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ l ^ p ^ i := by
      let F : (Σ l, T l) → M := fun x => ∑ i ∈ Finset.range (D + 1), shiftedCoeff (p := p) (γ x.1)
          (D - d x.1) (fun i => α x.1 i b) x.2 i * a x.1 x.2 ^ p ^ i
      have e1 : ∀ n, ∑ i ∈ Finset.range (D + 1), α' n i b * ξ' n ^ p ^ i = F (eqv.symm n) :=
        fun n => rfl
      refine (hsum' F _ e1).trans ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      have := sum_shiftedCoeff_mul_pow (p := p) (D - d l) (d l) (γ l) (a l) (fun i => α l i b)
      rw [Nat.sub_add_cancel (hdD l), ← ha l] at this
      exact this
    rw [e]; exact hrel b

end Desingularization.SemistableReduction.AlgClosedValuedFields
