import Desingularization.SemistableReduction.OrthonormalFrames.RootExpansionApproximation
open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions

variable {E : Type*} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p]

lemma exists_isSeparable_pow_char_pow (R : Subfield E) (x : E) (hx : IsIntegral R x) : ∃ n, IsSeparable R (x ^ p ^ n) := by
  haveI : CharP R p := Subfield.charP R p
  haveI : ExpChar R p := ExpChar.prime (Fact.out)
  obtain ⟨g, hg, n, hgn⟩ := (minpoly.irreducible hx).hasSeparableContraction p
  refine ⟨n, ?_⟩
  have hroot : aeval (x ^ p ^ n) g = 0 := by rw [← expand_aeval, hgn, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd R _ hroot)

lemma isSeparable_pow_char_pow_of_le (R : Subfield E) (x : E) {n a : ℕ} (hna : n ≤ a) (h : IsSeparable R (x ^ p ^ n)) :
    IsSeparable R (x ^ p ^ a) := by
  have h1 : x ^ p ^ n ∈ separableClosure R E := (mem_separableClosure_iff).2 h
  have h2 := pow_mem h1 (p ^ (a - n))
  rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hna] at h2
  exact (mem_separableClosure_iff).1 h2

lemma aeval_mem_subfield_of_le (R T : Subfield E) (hLe : R ≤ T) {θ : E} (hθ : θ ∈ T) (P : R[X]) :
    aeval θ P ∈ T := by
  rw [aeval_eq_sum_range]
  refine T.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact T.mul_mem (hLe (P.coeff i).2) (T.pow_mem hθ _)

theorem exists_span_family_pow_mem_of_separable_mem (R F : Subfield E) (hRF : R ≤ F) {s : ℕ} (θs : Fin s → E)
    (hspan : ∀ y ∈ F, y ∈ Submodule.span R (Set.range θs)) :
    ∃ (D : ℕ) (f : Fin D → E) (a : ℕ) (θ : E), (∀ r, f r ∈ F) ∧
      (∀ y ∈ F, ∃ c : Fin D → E, (∀ r, c r ∈ R) ∧ y = ∑ r, c r * f r) ∧ IsSeparable R θ ∧
      ∀ T : Subfield E, R ≤ T → θ ∈ T → ∀ r, f r ^ (p ^ a) ∈ T := by
  classical
  let Fm : Submodule R E :=
    { carrier := F, add_mem' := F.add_mem, zero_mem' := F.zero_mem,
      smul_mem' := fun c y hy => by rw [Algebra.smul_def]; exact F.mul_mem (hRF c.2) hy }
  have hle : Fm ≤ Submodule.span R (Set.range θs) := fun y hy => hspan y hy
  haveI : FiniteDimensional R (Submodule.span R (Set.range θs)) :=
    FiniteDimensional.span_of_finite R (Set.finite_range θs)
  haveI : FiniteDimensional R Fm := Submodule.finiteDimensional_of_le hle
  let b := Module.finBasis R Fm
  let f : Fin (Module.finrank R Fm) → E := fun r => (b r : E)
  have hfF : ∀ r, f r ∈ F := fun r => (b r).2
  have hspanf : ∀ y ∈ F, ∃ c : Fin (Module.finrank R Fm) → E, (∀ r, c r ∈ R) ∧ y = ∑ r, c r * f r := by
    intro y hy
    refine ⟨fun r => (b.repr ⟨y, hy⟩ r : E), fun r => (b.repr ⟨y, hy⟩ r).2, ?_⟩
    have hsum := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
    rw [Submodule.coe_sum] at hsum
    refine Eq.trans hsum.symm (Finset.sum_congr rfl fun r _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def]; rfl
  let Fsa : Subalgebra R E := { F.toSubring with algebraMap_mem' := fun c => hRF c.2 }
  have hFG : (Subalgebra.toSubmodule Fsa).FG := by
    have heq : Subalgebra.toSubmodule Fsa = Fm := rfl
    rw [heq]; exact Module.Finite.iff_fg.1 inferInstance
  have hint : ∀ r, IsIntegral R (f r) := fun r => IsIntegral.of_mem_of_fg Fsa hFG _ (hfF r)
  choose n hn using fun r => exists_isSeparable_pow_char_pow (p := p) R (f r) (hint r)
  let a := Finset.univ.sup n
  have hsep : ∀ r, IsSeparable R (f r ^ p ^ a) := fun r =>
    isSeparable_pow_char_pow_of_le R (f r) (Finset.le_sup (f := n) (Finset.mem_univ r)) (hn r)
  let L := IntermediateField.adjoin R (Set.range fun r => f r ^ p ^ a)
  haveI : FiniteDimensional R L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨r, rfl⟩; exact (hsep r).isIntegral)
  haveI : Algebra.IsSeparable R L := (IntermediateField.isSeparable_adjoin_iff_isSeparable R E).2 (by
    rintro _ ⟨r, rfl⟩; exact hsep r)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element R L
  refine ⟨_, f, a, (α : E), hfF, hspanf, ?_, ?_⟩
  · have h1 := Algebra.IsSeparable.isSeparable R α
    unfold IsSeparable at h1 ⊢
    rwa [← minpoly.algHom_eq L.val Subtype.val_injective α] at h1
  · intro T hLe hθT r
    have hmem : (⟨f r ^ p ^ a, IntermediateField.subset_adjoin R _ ⟨r, rfl⟩⟩ : L) ∈
        IntermediateField.adjoin R ({α} : Set L) := by
      rw [hα]; trivial
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff R _).1 hmem
    have hv := congrArg L.val hPQ
    rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at hv
    simp only [IntermediateField.val_mk] at hv
    rw [hv]
    exact T.div_mem (aeval_mem_subfield_of_le R T hLe hθT P) (aeval_mem_subfield_of_le R T hLe hθT Q)

end Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
