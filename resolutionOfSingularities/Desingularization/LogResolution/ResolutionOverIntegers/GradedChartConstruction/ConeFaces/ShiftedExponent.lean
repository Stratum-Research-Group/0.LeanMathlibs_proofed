import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.GaussValuationExtension
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ShiftedExponents
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.GaussValue Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.GaussValuationExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
universe u

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K'] {l : ℕ} (v : Fin l → K')
  (hv : AlgebraicIndependent K v) (hadj : IntermediateField.adjoin K (Set.range v) = ⊤)
  (w : AddValuation K (WithTop ℤ)) (u : Fin l → ℤ)

noncomputable def shiftedExponent (N : ℕ) (b : Fin l → ℤ) : Fin l →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (b j + N).toNat)

theorem shiftedExponent_apply {N : ℕ} {b : Fin l → ℤ} (hb : ∀ j, 0 ≤ b j + N) (j : Fin l) : ((shiftedExponent N b j : ℕ) : ℤ) = b j + N := by
  simp [shiftedExponent, Int.toNat_of_nonneg (hb j)]

theorem monomialWeight_shiftedExponent {N : ℕ} {b : Fin l → ℤ} (hb : ∀ j, 0 ≤ b j + N) :
    monomialWeight u (shiftedExponent N b) = (∑ j, u j * b j) + N * ∑ j, u j := by
  simp only [monomialWeight, shiftedExponent_apply hb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem aeval_monomial_shiftedExponent (hv : AlgebraicIndependent K v) {N : ℕ} {b : Fin l → ℤ} (hb : ∀ j, 0 ≤ b j + N) (a : K) :
    MvPolynomial.aeval v (MvPolynomial.monomial (shiftedExponent N b) a) = algebraMap K K' a * laurentMonomial v b * (∏ j, v j) ^ N := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), mul_assoc]
  congr 1
  rw [laurentMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [← zpow_natCast, shiftedExponent_apply hb, zpow_add₀ (hv.ne_zero j), zpow_natCast]

theorem eq_of_add_coe_eq (x y : WithTop ℤ) (d : ℤ) (h : x + (d : WithTop ℤ) = y + d) : x = y := by
  induction x with
  | top => induction y with
    | top => rfl
    | coe y => rw [WithTop.top_add, ← WithTop.coe_add] at h; exact absurd h WithTop.top_ne_coe
  | coe x => induction y with
    | top => rw [WithTop.top_add, ← WithTop.coe_add] at h; exact absurd h WithTop.coe_ne_top
    | coe y => norm_cast at h ⊢; omega

theorem gaussValuationExtension_sum_mul_prod_pow (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K) (N : ℕ) (hN : ∀ b ∈ D, ∀ j, 0 ≤ b j + N) :
    gaussValuationExtension v hv hadj w u ((∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial v b) * (∏ j, v j) ^ N) =
      D.inf (fun b => w (c b) + (((∑ j, u j * b j : ℤ)) : WithTop ℤ)) + ((N * ∑ j, u j : ℤ) : WithTop ℤ) := by
  classical
  set P : MvPolynomial (Fin l) K := ∑ b ∈ D, MvPolynomial.monomial (shiftedExponent N b) (c b) with hP
  have hinj : ∀ b ∈ D, ∀ b' ∈ D, shiftedExponent N b = shiftedExponent N b' → b = b' := by
    intro b hb b' hb' h
    funext j
    have h1 := shiftedExponent_apply (hN b hb) j
    have h2 := shiftedExponent_apply (hN b' hb') j
    rw [h] at h1
    omega
  have h1 : MvPolynomial.aeval v P = (∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial v b) * (∏ j, v j) ^ N := by
    rw [hP, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b hb => aeval_monomial_shiftedExponent v hv (hN b hb) (c b))
  have hcoeff : ∀ m, P.coeff m = ∑ b ∈ D, if shiftedExponent N b = m then c b else 0 := by
    intro m
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
  have hc1 : ∀ b ∈ D, P.coeff (shiftedExponent N b) = c b := by
    intro b hb
    rw [hcoeff, Finset.sum_eq_single b]
    · simp
    · intro b' hb' hne
      rw [if_neg (fun h => hne (hinj b' hb' b hb h))]
    · intro h; exact absurd hb h
  have hc0 : ∀ m, (∀ b ∈ D, shiftedExponent N b ≠ m) → P.coeff m = 0 := by
    intro m hm
    rw [hcoeff]
    exact Finset.sum_eq_zero (fun b hb => if_neg (hm b hb))
  set T : (Fin l → ℤ) → WithTop ℤ := fun b => w (c b) + (((∑ j, u j * b j : ℤ)) : WithTop ℤ) with hT
  set s : ℤ := N * ∑ j, u j with hs
  have h2 : gaussValue w u P = D.inf T + (s : WithTop ℤ) := by
    apply le_antisymm
    · rcases D.eq_empty_or_nonempty with hD | hD
      · rw [hD, Finset.inf_empty, WithTop.top_add]; exact le_top
      · obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_inf D hD T
        rw [hbe]
        calc gaussValue w u P ≤ w (P.coeff (shiftedExponent N b)) + ((monomialWeight u (shiftedExponent N b) : ℤ) : WithTop ℤ) := gaussValue_le_coeff w u P _
          _ = T b + (s : WithTop ℤ) := by
            rw [hc1 b hb, monomialWeight_shiftedExponent u (hN b hb), WithTop.coe_add, hT, add_assoc]
    · rw [le_gaussValue_iff]
      intro m
      by_cases hm : ∃ b ∈ D, shiftedExponent N b = m
      · obtain ⟨b, hb, rfl⟩ := hm
        rw [hc1 b hb, monomialWeight_shiftedExponent u (hN b hb), WithTop.coe_add, ← add_assoc]
        exact add_le_add_left (Finset.inf_le (f := T) hb) _
      · push Not at hm
        rw [hc0 m hm, AddValuation.map_zero, WithTop.top_add]
        exact le_top
  rw [← h1, gaussValuationExtension_aeval v hadj w u hv, h2]

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ShiftedExponents

namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ShiftedExponents Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.GaussValuationExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
universe u

theorem existsGaussValuationExtension : ExistsGaussValuationExtension.{u} := by
  intro K K' _ _ _ l v hv hadj w u
  refine ⟨gaussValuationExtension v hv hadj w u, fun D c => ?_⟩
  classical
  set N : ℕ := ∑ b ∈ D, ∑ j, (b j).natAbs with hNdef
  have hN : ∀ b ∈ D, ∀ j, 0 ≤ b j + N := by
    intro b hb j
    have e1 : (b j).natAbs ≤ ∑ j, (b j).natAbs :=
      Finset.single_le_sum (f := fun j => (b j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have e2 : ∑ j, (b j).natAbs ≤ N :=
      Finset.single_le_sum (f := fun b : Fin l → ℤ => ∑ j, (b j).natAbs) (fun _ _ => Nat.zero_le _) hb
    have e3 : ((b j).natAbs : ℤ) ≤ N := by exact_mod_cast e1.trans e2
    have e4 : -((b j).natAbs : ℤ) ≤ b j := by omega
    omega
  have hk := gaussValuationExtension_sum_mul_prod_pow v hv hadj w u D c N hN
  have h0 := gaussValuationExtension_sum_mul_prod_pow v hv hadj w u {0} (fun _ => 1) N (by simp)
  have hvm0 : laurentMonomial v (0 : Fin l → ℤ) = 1 := by simp [laurentMonomial]
  simp only [Finset.sum_singleton, map_one, one_mul, hvm0, Finset.inf_singleton, AddValuation.map_one,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, WithTop.coe_zero, zero_add] at h0
  rw [AddValuation.map_mul, h0] at hk
  exact eq_of_add_coe_eq _ _ _ hk

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
