import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleUnitFactorization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentInjectivity
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentInjectivity in
theorem exists_isUnitIn_monomialTerm_and_mul_mem {r c d : ℕ} {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K}
    (hQ : IsPolytopeMonoid vk Q) (hI : LogMonomialsLinearIndependent (k := k) e Q y W) {R : Subalgebra vk.integer K} (hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ R)
    {S : Set K} (hS : nonunitsIn R = span R S)
    {q : k × (Fin r → ℤ)} {t h : K} (ht : t ∈ monoidTermAlgebra (vk := vk) e Q y W)
    (htU : IsUnitIn R t) (hh : h ∈ monoidTermAlgebra (vk := vk) e Q y W) (heq : t * monomialTerm e q = h) :
    ∃ f ∈ Q, f.1 ≠ 0 ∧ IsUnitIn R (monomialTerm e f) ∧ ((f.1 * q.1, f.2 + q.2) : k × (Fin r → ℤ)) ∈ Q := by
  classical
  obtain ⟨F, hF, rfl⟩ : ∃ F ∈ (integralCoeffSubalgebra (c := c) (d := d) hQ : Set (AddMonoidAlgebra k (MonomialExponents Q c d))), evalMonomialAlgebra e Q y W F = t := by
    have h1 : t ∈ (monoidTermAlgebra (vk := vk) e Q y W : Set K) := ht
    rw [monoidTermAlgebra_eq_image_evalMonomialAlgebra hQ] at h1; exact h1
  obtain ⟨H, hH, rfl⟩ : ∃ H ∈ (integralCoeffSubalgebra (c := c) (d := d) hQ : Set (AddMonoidAlgebra k (MonomialExponents Q c d))), evalMonomialAlgebra e Q y W H = h := by
    have h1 : h ∈ (monoidTermAlgebra (vk := vk) e Q y W : Set K) := hh
    rw [monoidTermAlgebra_eq_image_evalMonomialAlgebra hQ] at h1; exact h1
  have hF' : ∀ x : MonomialExponents Q c d, (F.coeff x, x.1) ∈ Q := hF
  have hH' : ∀ x : MonomialExponents Q c d, (H.coeff x, x.1) ∈ Q := hH
  obtain ⟨x0, hx0, hU⟩ : ∃ x0 : MonomialExponents Q c d, F.coeff x0 ≠ 0 ∧ IsUnitIn R (monomialTerm e (F.coeff x0, x0.1)) := by
    by_contra hno
    have hno' : ∀ x0 : MonomialExponents Q c d, F.coeff x0 ≠ 0 → ¬ IsUnitIn R (monomialTerm e (F.coeff x0, x0.1)) :=
      fun x0 h0 h1 => hno ⟨x0, h0, h1⟩
    have hsum : evalMonomialAlgebra e Q y W F =
        ∑ i ∈ F.coeff.support, evalMonomialAlgebra e Q y W (AddMonoidAlgebra.single i (F.coeff i)) := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
      rw [Finsupp.sum, map_sum]
    have hmem : evalMonomialAlgebra e Q y W F ∈ nonunitsIn R := by
      rw [hsum]
      refine sum_mem_nonunitsIn hS _ _ fun i hi => ?_
      rw [evalMonomialAlgebra_single]
      have hi0 : F.coeff i ≠ 0 := Finsupp.mem_support_iff.1 hi
      have hp : (i.2.prod fun j n => Sum.elim y W j ^ n) ∈ R := by
        refine hPR (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _)
        rcases j with j | j
        · exact Or.inl (Or.inr ⟨j, rfl⟩)
        · exact Or.inr ⟨j, rfl⟩
      have htm : monomialTerm e (F.coeff i, i.1) ∈ R :=
        hPR (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hF' i, rfl⟩)))
      have h2 := mul_mem_nonunitsIn hS hp (⟨htm, hno' i hi0⟩ : monomialTerm e (F.coeff i, i.1) ∈ nonunitsIn R)
      have h3 : F.coeff i • (laurentMonomial e i.1 * i.2.prod fun j n => Sum.elim y W j ^ n) =
          (i.2.prod fun j n => Sum.elim y W j ^ n) * monomialTerm e (F.coeff i, i.1) := by
        rw [Algebra.smul_def]
        show _ = _ * (algebraMap k K (F.coeff i) * laurentMonomial e i.1)
        ring
      rw [h3]
      exact h2
    exact hmem.2 htU
  have hFH : F * AddMonoidAlgebra.single ((q.2, 0) : MonomialExponents Q c d) q.1 = H := by
    apply evalMonomialAlgebra_injective hI
    rw [← heq, map_mul, evalMonomialAlgebra_single]
    congr 1
    simp [monomialTerm, laurentMonomial, Algebra.smul_def]
  have hc : H.coeff (x0 + ((q.2, 0) : MonomialExponents Q c d)) = F.coeff x0 * q.1 := by
    rw [← hFH]
    refine AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul x0 (fun m' _ => ⟨fun hm => ?_, fun hm => by rw [hm]⟩)
    have e1 : m'.1 + q.2 = x0.1 + q.2 := congrArg Prod.fst hm
    have e2 : m'.2 + 0 = x0.2 + 0 := congrArg Prod.snd hm
    rw [add_zero, add_zero] at e2
    exact Prod.ext (add_right_cancel e1) e2
  have h1 : (F.coeff x0 * q.1, x0.1 + q.2) ∈ Q := by
    have h2 := hH' (x0 + ((q.2, 0) : MonomialExponents Q c d))
    rw [hc] at h2
    exact h2
  exact ⟨(F.coeff x0, x0.1), hF' x0, hx0, hU, h1⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentInjectivity
