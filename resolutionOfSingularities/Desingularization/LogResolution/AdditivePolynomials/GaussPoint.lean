import Desingularization.LogResolution.AdditivePolynomials.UncountableCoefficientBound
open Cardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_mvPolynomial_fin_one_eval_eq (G : Polynomial P) : ∃ Gm : MvPolynomial (Fin 1) P, (∀ I, Gm.coeff I = G.coeff (I 0)) ∧
    ∀ z0 : P, MvPolynomial.eval (fun _ => z0) Gm = G.eval z0 := by
  classical
  refine ⟨∑ n ∈ G.support, MvPolynomial.monomial (Finsupp.single (0 : Fin 1) n) (G.coeff n), ?_, ?_⟩
  · intro I
    have hI : I = Finsupp.single 0 (I 0) := by
      refine Finsupp.ext fun j => ?_
      fin_cases j; simp
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single (I 0)]
    · rw [if_pos hI.symm]
    · intro n _ hn
      rw [if_neg]
      intro h; apply hn
      have := congrArg (fun J : Fin 1 →₀ ℕ => J 0) h
      simpa using this
    · intro h
      rw [Polynomial.notMem_support_iff.1 h]; simp
  · intro z0
    rw [map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_single_index (by simp)]

theorem hasGaussPoints_of_card_lt {k : Type u} [Field k] [Algebra k P] (N : Set P) (hk : ∀ c : k, algebraMap k P c ∈ N)
    (hN : Cardinal.mk N < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) : HasGaussPoints k N := by
  intro S hS
  set F : Subfield P := (IntermediateField.adjoin k S).toSubfield
  have hk' : Cardinal.mk k ≤ Cardinal.mk N :=
    mk_le_of_injective (f := fun c : k => (⟨algebraMap k P c, hk c⟩ : N))
      fun c c' h => (algebraMap k P).injective (congrArg (fun t : N => (t : P)) h)
  have hF : Cardinal.mk F < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    have h1 := IntermediateField.cardinalMk_adjoin_le (F := k) S
    exact lt_of_le_of_lt h1 (sup_lt_iff.2 ⟨sup_lt_iff.2 ⟨hk'.trans_lt hN,
      hS.trans_lt (add_lt_of_lt h0.le hN h0)⟩, h0⟩)
  obtain ⟨S', hunc, hn1, hg⟩ := exists_uncountable_set_norm_coeff_le_norm_eval F hF h0
  refine ⟨⟨S', hunc, fun r z hz hzS G hG => hg r z hz hzS G hG⟩, ?_⟩
  obtain ⟨z0, hz0⟩ : S'.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => hunc (h ▸ Set.countable_empty)
  refine ⟨z0, hn1 z0 hz0, fun G hG i => ?_⟩
  obtain ⟨Gm, hc, he⟩ := exists_mvPolynomial_fin_one_eval_eq G
  have := hg 1 (fun _ => z0) (fun a b _ => Subsingleton.elim a b) (fun _ => hz0) Gm
    (fun I => by rw [hc]; exact hG _) (Finsupp.single 0 i)
  rwa [hc, he, Finsupp.single_eq_same] at this

end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring
