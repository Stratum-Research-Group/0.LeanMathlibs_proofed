import Mathlib
import Foliation.AllRanks.Local.Uniformization.NilpotencyAndAdaptedBases
import Foliation.AllRanks.Local.GoodLocus.NonSGClosedSubset
import Foliation.AllRanks.Local.GoodLocus.IsotropyActionOnConormal

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section Local

variable {k : Type u} [Field k] {O : Type u} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem isInvariantCotangentElt_apply_of_isSingularDerivationIn_adaptedBasis {TT : Submodule O (Derivation k O O)} (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT)
    {t s : ℕ} (Y : Fin t → Derivation k O O) (X' : Fin s → Derivation k O O) (b : Fin t → O)
    (hYb : ∀ i l, Y i (b l) = if i = l then 1 else 0) (hX'b : ∀ j l, X' j (b l) = 0)
    (hsp : ∀ Z ∈ TT, ∃ e : Fin t ⊕ Fin s → O, Z = ∑ v, e v • Sum.elim Y X' v)
    (hX' : ∀ j, IsSingularDerivationIn TT (X' j)) (j : Fin s) (g : O) :
    IsInvariantCotangentElt TT (X' j g) := by
  classical
  refine ⟨(hX' j).2 g, fun Z hZ => ?_⟩
  have hbr : ⁅Z, X' j⁆ ∈ TT := hinv Z hZ _ (hX' j).1
  obtain ⟨e, he⟩ := hsp _ hbr

  have hcoef : ∀ i, e (.inl i) ∈ maximalIdeal O := by
    intro i
    have h1 : ⁅Z, X' j⁆ (b i) = e (.inl i) := by
      rw [he, sum_smul_derivation_apply, Fintype.sum_sum_type]
      simp [hYb, hX'b]
    have h2 : ⁅Z, X' j⁆ (b i) = - X' j (Z (b i)) := by
      rw [Derivation.commutator_apply, hX'b]; simp
    rw [← h1, h2]
    exact neg_mem ((hX' j).2 _)
  have h3 : Z (X' j g) = X' j (Z g) + ⁅Z, X' j⁆ g := by
    rw [Derivation.commutator_apply]; ring
  rw [h3]
  refine add_mem ((hX' j).2 _) ?_
  rw [he, sum_smul_derivation_apply, Fintype.sum_sum_type]
  refine add_mem (sum_mem fun i _ => Ideal.mul_mem_right _ _ (hcoef i))
    (sum_mem fun i _ => Ideal.mul_mem_left _ _ ?_)
  exact (hX' i).2 g

theorem exists_adaptedWitness_of_not_isStronglyGood [IsNoetherianRing O] [IsDomain O] (TT : Submodule O (Derivation k O O)) [Module.Free O TT]
    [Module.Finite O TT] (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) (hnSG : ¬ IsStronglyGood TT) :
    ∃ (s c r : ℕ) (X : Fin s → Derivation k O O) (f : Fin c → O) (u : Fin r → O) (a : Fin s → Fin c → Fin c → O)
      (γ : Fin s → Fin r → Fin c → O) (cv : Fin s → AlgebraicClosure (ResidueField O)),
      IsSingularDerivationBasis TT X ∧ (∀ i, f i ∈ maximalIdeal O) ∧ (∀ l, u l ∈ maximalIdeal O) ∧
      (∀ g ∈ maximalIdeal O, ∃ (α : Fin c → O) (β : Fin r → O),
        g - ∑ i, α i * f i - ∑ l, β l * u l ∈ maximalIdeal O ^ 2) ∧
      (∀ j i, X j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2) ∧
      (∀ j l, X j (u l) - ∑ i, γ j l i * f i ∈ maximalIdeal O ^ 2) ∧
      cv ≠ 0 ∧ IsNilpotent (∑ j, cv j • Matrix.of (fun i l : Fin c =>
        algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))) := by
  classical
  have hfg : TT.FG := Module.Finite.iff_fg.1 inferInstance
  obtain ⟨s, c, X0, f, a, hdat⟩ := exists_isotropyConormalData TT hfg hinv
  obtain ⟨t, Y, b, X', hY, -, hYb, hX', hX'b, ha', hsp, hli⟩ :=
    Uniformization.exists_adapted_basis (TT := TT) Set.univ (fun Z hZ g => hZ g trivial) hdat
  let W : Fin t ⊕ Fin s → Derivation k O O := Sum.elim Y X'
  have hspan : TT = Submodule.span O (Set.range W) := by
    apply le_antisymm
    · intro Z hZ
      obtain ⟨e, he⟩ := hsp Z hZ
      rw [he]
      exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      rcases v with i | j
      · exact hY i
      · exact (hX' j).1
  have hII : IsSingularDerivationBasis TT X' :=
    isSingularDerivationBasis_of_adapted_basis W hspan hli b (fun i l => hYb i l) (fun j l => hX'b j l)
      (fun j z => (hX' j).2 z)
  have hdat' : IsIsotropyConormalData TT X' f a := ⟨hII, hdat.2.1, ha'⟩
  have hNN : ¬ NoNilpotentIsotropyMatrix a := fun h => hnSG (isStronglyGood_of_noNilpotentIsotropyMatrix hdat' h)
  obtain ⟨cv, hcv, hnil⟩ : ∃ cv : Fin s → AlgebraicClosure (ResidueField O), cv ≠ 0 ∧
      IsNilpotent (∑ j, cv j • Matrix.of (fun i l : Fin c =>
        algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))) := by
    unfold NoNilpotentIsotropyMatrix at hNN; push_neg at hNN; exact hNN
  have hmm : maximalIdeal O • (maximalIdeal O : Submodule O O) ≤ conormalIdeal TT := by
    intro x hx
    rw [Ideal.smul_eq_mul, ← sq] at hx
    exact isInvariantCotangentElt_of_mem_sq _ hx
  obtain ⟨r, u, hu1, hu2, -⟩ := exists_basis_modulo_of_fg (maximalIdeal O : Submodule O O) (maximalIdeal O)
    (conormalIdeal TT) le_rfl hmm (IsNoetherian.noetherian _)
  have hf := hdat.2.1
  have hcc : ∀ j l, IsInvariantCotangentElt TT (X' j (u l)) := fun j l =>
    isInvariantCotangentElt_apply_of_isSingularDerivationIn_adaptedBasis hinv Y X' b hYb hX'b hsp hX' j (u l)
  choose γ hγ using fun j l => hf.2.1 _ (hcc j l)
  refine ⟨s, c, r, X', f, u, a, γ, cv, hII, fun i => (hf.1 i).1, hu1, fun g hg => ?_, ha', hγ, hcv, hnil⟩
  obtain ⟨β, hβ⟩ := hu2 g hg
  obtain ⟨α, hα⟩ := hf.2.1 _ hβ
  refine ⟨α, β, ?_⟩
  have e : g - ∑ i, α i * f i - ∑ l, β l * u l = g - ∑ l, β l • u l - ∑ i, α i * f i := by
    simp only [smul_eq_mul]; ring
  rw [e]; exact hα

end Local
end Foliation.AllRanks.Local.GoodLocus
