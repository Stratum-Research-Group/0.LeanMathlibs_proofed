import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistable
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

private theorem aeval_injective_of_linearIndependent_monomials {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (x : σ → K)
    (h : LinearIndependent k (fun m : σ →₀ ℕ => m.prod fun i n => x i ^ n)) :
    Function.Injective (MvPolynomial.aeval x : MvPolynomial σ k →ₐ[k] K) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have e1 : MvPolynomial.aeval x p
      = ∑ m ∈ p.support, MvPolynomial.coeff m p • (m.prod fun i n => x i ^ n) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def]; rfl
  rw [e1] at hp
  have h0 := linearIndependent_iff'.1 h p.support (fun m => MvPolynomial.coeff m p) hp
  ext m
  by_cases hm : m ∈ p.support
  · simpa using h0 m hm
  · simpa [MvPolynomial.mem_support_iff] using hm

theorem genericFiberChartRingIsMvPolynomial : GenericFiberChartRingIsMvPolynomial.{u} := by
  intro k _ vk _ K _ _ c d y W hind
  let g : MvPolynomial (Fin c ⊕ Fin d) k →ₐ[k] K := MvPolynomial.aeval (Sum.elim y W)
  have hk : ∀ a : k, algebraMap k K a ∈
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W := fun a =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨(a, fun i => i.elim0), trivial, by simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]⟩))
  have hx : ∀ i, Sum.elim y W i ∈
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W := by
    rintro (j | l)
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  have hmem : ∀ p, g p ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [show g (MvPolynomial.C a) = algebraMap k K a from MvPolynomial.aeval_C _ a]; exact hk a
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, show g (MvPolynomial.X i) = Sum.elim y W i from MvPolynomial.aeval_X _ i]
      exact Subalgebra.mul_mem _ hp (hx i)
  have hinj : Function.Injective g := by
    refine aeval_injective_of_linearIndependent_monomials _ ?_
    have h1 := hind.comp (fun m : (Fin c ⊕ Fin d) →₀ ℕ => ((fun i => i.elim0 : Fin 0 → ℤ), m))
      (fun a b h => (Prod.ext_iff.1 h).2)
    have e2 : (fun m : (Fin c ⊕ Fin d) →₀ ℕ => m.prod fun i n => Sum.elim y W i ^ n) =
        (fun t : (Fin 0 → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) =>
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (fun i => i.elim0) t.1 * t.2.prod fun i n => Sum.elim y W i ^ n) ∘
          (fun m : (Fin c ⊕ Fin d) →₀ ℕ => ((fun i => i.elim0 : Fin 0 → ℤ), m)) := by
      funext m
      simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
    rw [e2]; exact h1
  have hsurj : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) Set.univ y W, ∃ p, g p = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨q, -, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩
      · exact ⟨MvPolynomial.C q.1, by
          rw [show g (MvPolynomial.C q.1) = algebraMap k K q.1 from MvPolynomial.aeval_C _ _]
          simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]⟩
      · exact ⟨MvPolynomial.X (Sum.inl j), MvPolynomial.aeval_X _ _⟩
      · exact ⟨MvPolynomial.X (Sum.inr l), MvPolynomial.aeval_X _ _⟩
    | algebraMap a => exact ⟨MvPolynomial.C a.1, MvPolynomial.aeval_C _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩
  refine ⟨⟨(g.toRingHom.codRestrict _ hmem).comp
    (MvPolynomial.renameEquiv k finSumFinEquiv.symm).toRingEquiv.toRingHom, ?_⟩, hk⟩
  rw [RingHom.coe_comp]
  refine Function.Bijective.comp ⟨fun a b h => hinj (congrArg Subtype.val h), fun z => ?_⟩
    (RingEquiv.bijective (MvPolynomial.renameEquiv k finSumFinEquiv.symm).toRingEquiv)
  obtain ⟨p, hp⟩ := hsurj z.1 z.2
  exact ⟨p, Subtype.ext hp⟩

end Desingularization.SemistableReduction.LevelIdeals
