import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentCharacter
import Mathlib.RingTheory.MvPolynomial.Basic
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

theorem linearIndependent_finsuppProd_pow_of_algebraicIndependent {k L ι : Type*} [Field k] [Field L] [Algebra k L] {f : ι → L}
    (hf : AlgebraicIndependent k f) :
    LinearIndependent k (fun m : ι →₀ ℕ => m.prod fun i n => f i ^ n) := by
  have h := (MvPolynomial.basisMonomials ι k).linearIndependent.map'
    (MvPolynomial.aeval f).toLinearMap
    (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hf))
  have hfun : (fun m : ι →₀ ℕ => m.prod fun i n => f i ^ n) =
      (MvPolynomial.aeval f).toLinearMap ∘ MvPolynomial.basisMonomials ι k := by
    funext m
    simp [MvPolynomial.aeval_monomial]
  rw [hfun]
  exact h

theorem linearIndependent_prod_zpow_of_algebraicIndependent {k L ι : Type*} [Field k] [Field L] [Algebra k L] [Fintype ι] {f : ι → L}
    (hf : AlgebraicIndependent k f) :
    LinearIndependent k (fun z : ι → ℤ => ∏ i, f i ^ z i) := by
  classical
  have hne : ∀ i, f i ≠ 0 := fun i => hf.ne_zero i
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let N : ι → ℕ := fun i => ∑ z ∈ s, (z i).natAbs
  have hle : ∀ z ∈ s, ∀ i, 0 ≤ z i + N i := by
    intro z hz i
    have h1 : (z i).natAbs ≤ N i :=
      Finset.single_le_sum (f := fun z : ι → ℤ => (z i).natAbs) (fun _ _ => Nat.zero_le _) hz
    have h1' : ((z i).natAbs : ℤ) ≤ (N i : ℤ) := by exact_mod_cast h1
    rw [Int.natCast_natAbs] at h1'
    linarith [neg_abs_le (z i)]
  let m : s → (ι →₀ ℕ) := fun z => Finsupp.equivFunOnFinite.symm fun i => (z.1 i + N i).toNat
  have hm : Function.Injective m := by
    intro a b hab
    apply Subtype.ext
    funext i
    have h := congrArg (fun g : ι →₀ ℕ => g i) hab
    simp only [m, Finsupp.coe_equivFunOnFinite_symm] at h
    have ha := hle a.1 a.2 i
    have hb := hle b.1 b.2 i
    omega
  let P : L := ∏ i, f i ^ N i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i)
  have key : ∀ z : s, (∏ i, f i ^ z.1 i) * P = (m z).prod fun i n => f i ^ n := by
    intro z
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [m, Finsupp.coe_equivFunOnFinite_symm]
    rw [← zpow_natCast (f i) (z.1 i + N i).toNat, Int.toNat_of_nonneg (hle z.1 z.2 i),
      zpow_add₀ (hne i), zpow_natCast]
  apply LinearIndependent.of_comp (LinearMap.mulRight k P)
  have h2 := (linearIndependent_finsuppProd_pow_of_algebraicIndependent hf).comp m hm
  have hfun : (LinearMap.mulRight k P) ∘ ((fun z : ι → ℤ => ∏ i, f i ^ z i) ∘ (Subtype.val : s → ι → ℤ)) =
      (fun m : ι →₀ ℕ => m.prod fun i n => f i ^ n) ∘ m := by
    funext z
    simp only [Function.comp_apply, LinearMap.mulRight_apply]
    exact key z
  rw [hfun]
  exact h2

theorem linearIndependent_laurentCharacter_mul_prod {k L : Type u} [Field k] [Field L] [Algebra k L] {r c d : ℕ} (e : Fin r → Lˣ) (y : Fin c → L)
    (ν : L) (W : Fin d → L)
    (hind : AlgebraicIndependent k (Sum.elim (fun j => (e j : L)) (Sum.elim y (Fin.cons ν W : Fin (d + 1) → L)))) :
    LinearIndependent k (fun t : ExponentLattice r c × (Fin d →₀ ℕ) => laurentCharacter e y ν t.1 * t.2.prod fun l n => W l ^ n) := by
  let zm : ExponentLattice r c × (Fin d →₀ ℕ) → (Fin r ⊕ Fin c ⊕ Fin (d + 1)) → ℤ := fun t =>
    Sum.elim t.1.1 (Sum.elim t.1.2.1 (Fin.cons t.1.2.2 (fun l => (t.2 l : ℤ)) : Fin (d + 1) → ℤ))
  have hinj : Function.Injective zm := by
    intro t t' h
    have h1 : t.1.1 = t'.1.1 := funext fun j => by simpa [zm] using congrFun h (Sum.inl j)
    have h2 : t.1.2.1 = t'.1.2.1 := funext fun j => by simpa [zm] using congrFun h (Sum.inr (Sum.inl j))
    have h3 : t.1.2.2 = t'.1.2.2 := by simpa [zm] using congrFun h (Sum.inr (Sum.inr 0))
    have h4 : t.2 = t'.2 := Finsupp.ext fun l => by
      have := congrFun h (Sum.inr (Sum.inr l.succ))
      simp only [zm, Sum.elim_inr, Fin.cons_succ] at this
      exact_mod_cast this
    exact Prod.ext (Prod.ext h1 (Prod.ext h2 h3)) h4
  have h := (linearIndependent_prod_zpow_of_algebraicIndependent hind).comp zm hinj
  have hfun : (fun t : ExponentLattice r c × (Fin d →₀ ℕ) => laurentCharacter e y ν t.1 * t.2.prod fun l n => W l ^ n) =
      (fun z : (Fin r ⊕ Fin c ⊕ Fin (d + 1)) → ℤ =>
        ∏ i, (Sum.elim (fun j => (e j : L)) (Sum.elim y (Fin.cons ν W : Fin (d + 1) → L))) i ^ z i) ∘ zm := by
    funext t
    simp only [Function.comp_apply, zm, laurentCharacter, laurentMonomial_eq_prod_zpow, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, zpow_natCast]
    rw [Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
    ring
  rw [hfun]
  exact h

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
