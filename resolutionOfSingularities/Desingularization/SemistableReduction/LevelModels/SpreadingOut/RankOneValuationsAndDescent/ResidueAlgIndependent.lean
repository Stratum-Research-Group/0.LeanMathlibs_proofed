import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PolynomialCenterIdeal
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GaussNorm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.VertexValuationsFinite

open Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_algebraicIndependent_comp_of_adjoin_eq_top {R : Type u} [CommRing R] [IsDomain R] [Algebra kk R] {m n : ℕ} (x : Fin m → R)
    (hx : Algebra.adjoin kk (Set.range x) = ⊤) (y : Fin n → R) (hy : AlgebraicIndependent kk y) :
    ∃ τ : Fin n → Fin m, AlgebraicIndependent kk (x ∘ τ) := by
  have : FaithfulSMul kk R := (faithfulSMul_iff_algebraMap_injective kk R).2 (algebraMap kk R).injective
  have : Algebra.IsAlgebraic (Algebra.adjoin kk (Set.range x)) R := ⟨fun z => by
    have hz : z ∈ Algebra.adjoin kk (Set.range x) := by rw [hx]; trivial
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : Algebra.adjoin kk (Set.range x))⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := kk) (Set.range x)
  have h1 := hy.lift_cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg] at h1
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 h1
  have h2 : AlgebraicIndependent kk (((↑) : t → R) ∘ f) := ht.1.comp f f.injective
  choose τ hτ using fun i => hts (f i).2
  refine ⟨τ, ?_⟩
  have e : x ∘ τ = ((↑) : t → R) ∘ f := funext fun i => hτ i
  rw [e]
  exact h2

theorem evalMap_rename {m n : ℕ} (a : Fin m → K) (τ : Fin n → Fin m) (H : MvPolynomial (Fin n) kk) :
    evalMap g a (MvPolynomial.rename τ H) = evalMap g (a ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [evalMap_C, MvPolynomial.rename_C, evalMap_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.rename_X, evalMap_X, evalMap_X]; rfl

theorem exists_isResidueAlgIndependent_comp_of_mem_adjoin (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {m : ℕ} (a : Fin m → K)
    (ha : ∀ j, w (a j) ≤ 1) {n : ℕ} (W : Fin n → K) (hWA : ∀ i, W i ∈ Algebra.adjoin g.vE.integer (Set.range a))
    (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W) : ∃ τ : Fin n → Fin m, Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w (a ∘ τ) := by
  classical
  choose Q hQ using fun i => exists_areCloseModMaximalIdeal_evalMap w hw a ha (W i) (hWA i)
  have hW' : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w (fun i => evalMap g a (Q i)) := isResidueAlgIndependent_of_sub_lt_one w hw W _ hW fun i => (hQ i).2.2
  have := polynomialCenterIdeal_isPrime w hw a ha
  let I := polynomialCenterIdeal w hw a ha
  let mk : MvPolynomial (Fin m) kk →ₐ[kk] (MvPolynomial (Fin m) kk ⧸ I) := Ideal.Quotient.mkₐ kk I
  have hmk0 : ∀ P, mk P = 0 ↔ w (evalMap g a P) < 1 := fun P => by
    show Ideal.Quotient.mk I P = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact mem_polynomialCenterIdeal w hw a ha P
  have hy : AlgebraicIndependent kk (fun i => mk (Q i)) := by
    rw [algebraicIndependent_iff]
    intro H hH
    by_contra h0
    have e : MvPolynomial.aeval (fun i => mk (Q i)) H = mk (MvPolynomial.aeval Q H) :=
      (MvPolynomial.comp_aeval_apply Q mk H).symm
    rw [e, hmk0, evalMap_aeval, valuation_evalMap_eq_one_of_isResidueAlgIndependent w _ hW' H h0] at hH
    exact lt_irrefl _ hH
  have hx : Algebra.adjoin kk (Set.range fun j => mk (MvPolynomial.X j)) = ⊤ := by
    have e : (Set.range fun j => mk (MvPolynomial.X j)) =
        mk '' Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) kk) := by
      rw [← Set.range_comp]; rfl
    rw [e, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective kk I
  obtain ⟨τ, hτ⟩ := exists_algebraicIndependent_comp_of_adjoin_eq_top _ hx _ hy
  refine ⟨τ, isResidueAlgIndependent_of_map_algebraMap w hw _ (fun i => ha (τ i)) fun H hH => ?_⟩
  rw [algebraicIndependent_iff] at hτ
  have h1 : MvPolynomial.aeval ((fun j => mk (MvPolynomial.X j)) ∘ τ) H ≠ 0 := fun h => hH (hτ H h)
  have e : MvPolynomial.aeval ((fun j => mk (MvPolynomial.X j)) ∘ τ) H = mk (MvPolynomial.rename τ H) := by
    have e0 : ∀ P : MvPolynomial (Fin m) kk,
        mk P = MvPolynomial.aeval (fun j => mk (MvPolynomial.X j)) P := fun P => by
      conv_lhs => rw [← MvPolynomial.aeval_X_left_apply P]
      exact MvPolynomial.comp_aeval_apply _ mk P
    rw [e0, MvPolynomial.aeval_rename]
  rw [e, Ne, hmk0, evalMap_rename, not_lt] at h1
  exact le_antisymm (valuation_evalMap_le_one w hw _ (fun i => ha (τ i)) H) h1

end Desingularization.SemistableReduction.LevelSubrings.VertexValuationsFinite
