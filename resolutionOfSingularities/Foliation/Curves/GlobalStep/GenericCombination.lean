import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.GlobalStep.NormOfGaloisStableIdeal

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Polynomial

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_scalar_sum_mul_pow_isUnitIn [Infinite k] (O : Subalgebra k L) [IsLocalRing O] {ι : Type*} [Finite ι] {m : ℕ}
    (u : ι → Fin m → L) (hu : ∀ σ i, u σ i ∈ O) (h1 : ∀ σ, ∃ i0, u σ i0 = 1) :
    ∃ c : k, ∀ σ, IsUnitIn O (∑ i, u σ i * algebraMap k L c ^ (i : ℕ)) := by
  classical
  let φ : k →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp (algebraMap k O)
  let ut : ι → Fin m → O := fun σ i => ⟨u σ i, hu σ i⟩
  let p : ι → Polynomial (IsLocalRing.ResidueField O) :=
    fun σ => ∑ i, C (IsLocalRing.residue O (ut σ i)) * X ^ (i : ℕ)
  have hp0 : ∀ σ, p σ ≠ 0 := by
    intro σ h
    obtain ⟨i0, hi0⟩ := h1 σ
    have hc := congrArg (fun q => Polynomial.coeff q (i0 : ℕ)) h
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i0 (fun b _ hb => by rw [if_neg (fun e => hb (Fin.ext e).symm)])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at hc
    have : ut σ i0 = 1 := Subtype.ext hi0
    rw [this, _root_.map_one] at hc
    exact one_ne_zero hc
  let B : ι → Set k := fun σ => {c | (p σ).eval (φ c) = 0}
  have hB : ∀ σ, (B σ).Finite := by
    intro σ
    refine Set.Finite.subset ((p σ).roots.toFinset.finite_toSet.preimage (φ.injective.injOn)) ?_
    intro c hc
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots (hp0 σ)).2 hc
  have hBU : (⋃ σ, B σ).Finite := Set.finite_iUnion hB
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset hBU.toFinset
  refine ⟨c, fun σ => ?_⟩
  have hcσ : c ∉ B σ := fun h => hc (hBU.mem_toFinset.2 (Set.mem_iUnion.2 ⟨σ, h⟩))
  have hev : (p σ).eval (φ c) = IsLocalRing.residue O (∑ i, ut σ i * algebraMap k O c ^ (i : ℕ)) := by
    simp [p, φ, Polynomial.eval_finsetSum, _root_.map_sum]
  have hne : IsLocalRing.residue O (∑ i, ut σ i * algebraMap k O c ^ (i : ℕ)) ≠ 0 := by
    rw [← hev]; exact hcσ
  have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hne
  have := (Localizations.isUnitIn_coe_iff (∑ i, ut σ i * algebraMap k O c ^ (i : ℕ))).2 hunit
  simpa [ut] using this

end Foliation.Curves.GlobalStep
