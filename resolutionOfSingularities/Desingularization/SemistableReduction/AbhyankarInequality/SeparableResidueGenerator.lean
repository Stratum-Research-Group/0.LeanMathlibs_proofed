import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.ResidueSubfield
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks Polynomial

theorem valuation_eq_one_of_algebraicIndependentResidues {S : ℕ} {W : Fin S → Ω} (hW : Desingularization.AlgebraicIndependentResidues k w W) (l : Fin S) : w (W l) = 1 := by
  have h := hW (MvPolynomial.X l) (MvPolynomial.X_ne_zero l)
  simpa using h

theorem essFiniteType_residueSubfield (hw : IsTrivialOnBase k Ω w) {R S : ℕ} {x : Fin R → Ω} {W : Fin S → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hW : Desingularization.AlgebraicIndependentResidues k w W) {K : IntermediateField k Ω} (hWK : ∀ l, W l ∈ K) {D : ℕ}
    (hbound : HasIndependenceBound x W K D) : Algebra.EssFiniteType k (residueSubfield hw K) := by
  classical
  have hW1 : ∀ l, w (W l) ≤ 1 := fun l => (valuation_eq_one_of_algebraicIndependentResidues hW l).le
  set Wb : Fin S → ResidueField hw := fun l => residue hw (W l)
  set E₀ := adjoin k (Set.range Wb)
  have hE : E₀ ≤ residueSubfield hw K := adjoin_le_iff.2 (by
    rintro _ ⟨l, rfl⟩; exact residue_mem_residueSubfield hw (hWK l) (hW1 l))
  set κ₁ := extendScalars hE
  have hmemE : ∀ Q : MvPolynomial (Fin S) k, MvPolynomial.aeval Wb Q ∈ E₀ := fun Q =>
    IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩)
  have hres : ∀ Q : MvPolynomial (Fin S) k, Q ≠ 0 → MvPolynomial.aeval Wb Q ≠ 0 := by
    intro Q hQ
    rw [← (residue_aeval hw W hW1 Q).2]
    exact residue_ne_zero hw (hW Q hQ)
  have hrank : Module.rank E₀ κ₁ ≤ D := by
    refine rank_le fun s hli => ?_
    set e := s.equivFin.symm
    have hli' := hli.comp e e.injective
    have hyK : ∀ i, ((e i : κ₁) : ResidueField hw) ∈ residueSubfield hw K := fun i =>
      (mem_extendScalars hE).1 (e i : κ₁).2
    choose a haK ha1 hay using hyK
    refine hbound s.card a haK (eq_zero_of_sum_evalNested_mul_of_residues_indep hx a fun Q hQ => ?_)
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin s.card)),
        w (MvPolynomial.aeval W (Q i) * a i) ≤ 1 := fun i _ => by
      rw [map_mul]; exact mul_le_one' (residue_aeval hw W hW1 (Q i)).1 (ha1 i)
    obtain ⟨h1, h2⟩ := residue_sum hw _ _ hterm
    refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
    rw [← residue_eq_zero_iff hw h1, h2] at hlt
    simp_rw [residue_mul hw (residue_aeval hw W hW1 _).1 (ha1 _), (residue_aeval hw W hW1 _).2, hay] at hlt
    obtain ⟨i0, hi0⟩ := hQ
    have := (Fintype.linearIndependent_iff.1 hli') (fun i => ⟨_, hmemE (Q i)⟩) (by
      apply Subtype.ext
      simpa [Algebra.smul_def] using hlt) i0
    exact hres _ hi0 (congrArg Subtype.val this)
  haveI : Module.Free E₀ κ₁ := Module.Free.of_divisionRing _ _
  haveI : FiniteDimensional E₀ κ₁ := Module.rank_lt_aleph0_iff.1
    (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0 (n := D)))
  set b := Module.finBasis E₀ κ₁
  set t : Finset (ResidueField hw) := Finset.univ.image Wb ∪ Finset.univ.image (fun i => ((b i : κ₁) : ResidueField hw))
  have ht : (t : Set (ResidueField hw)) = Set.range Wb ∪ Set.range (fun i => ((b i : κ₁) : ResidueField hw)) := by
    simp [t]
  refine IntermediateField.essFiniteType_iff.2 ⟨t, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff, ht]
    rintro _ (⟨l, rfl⟩ | ⟨i, rfl⟩)
    · exact hE (subset_adjoin k _ ⟨l, rfl⟩)
    · exact (mem_extendScalars hE).1 (b i).2
  · intro y hy
    have hE' : E₀ ≤ adjoin k (t : Set (ResidueField hw)) := by
      rw [ht]; exact adjoin_le_iff.2 fun z hz => subset_adjoin k _ (Or.inl hz)
    set y' : κ₁ := ⟨y, (mem_extendScalars hE).2 hy⟩
    have hsum := congrArg (fun z : κ₁ => (z : ResidueField hw)) (b.sum_repr y')
    simp only [y'] at hsum
    rw [← hsum]
    push_cast
    refine Subfield.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    refine mul_mem (hE' (b.repr y' i).2) (subset_adjoin k _ ?_)
    rw [ht]; exact Or.inr ⟨i, rfl⟩

theorem exists_separable_generator_residueSubfield (hw : IsTrivialOnBase k Ω w) [Desingularization.PerfectBaseField k] (K : IntermediateField k Ω)
    [Algebra.EssFiniteType k (residueSubfield hw K)] :
    ∃ (s : ℕ) (Wb : Fin s → residueSubfield hw K) (α : residueSubfield hw K), AlgebraicIndependent k Wb ∧
      IsSeparable (adjoin k (Set.range Wb)) α ∧
      (∀ y : residueSubfield hw K, ∃ h : Polynomial (adjoin k (Set.range Wb)), aeval α h = y) ∧
      ∀ y : residueSubfield hw K, IsAlgebraic (adjoin k (Set.range Wb)) y := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k (residueSubfield hw K)
  set e := s.equivFin.symm
  have hr : Set.range (fun i => ((e i : s) : residueSubfield hw K)) = (s : Set (residueSubfield hw K)) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hz; exact ⟨e.symm ⟨z, hz⟩, by simp⟩
  set E' := adjoin k (s : Set (residueSubfield hw K))
  haveI : Algebra.EssFiniteType E' (residueSubfield hw K) := Algebra.EssFiniteType.of_comp k E' (residueSubfield hw K)
  haveI : Algebra.IsAlgebraic E' (residueSubfield hw K) := Algebra.IsSeparable.isAlgebraic _ _
  haveI : FiniteDimensional E' (residueSubfield hw K) := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E' (residueSubfield hw K)
  refine ⟨s.card, fun i => (e i : residueSubfield hw K), α, hs.1.comp e e.injective, ?_, fun y => ?_,
    fun y => ?_⟩
  · rw [hr]; exact Algebra.IsSeparable.isSeparable E' α
  · rw [hr]
    have hy : y ∈ (E'⟮α⟯).toSubalgebra := by rw [hα]; trivial
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α),
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨h, rfl⟩ := hy
    exact ⟨h, rfl⟩
  · rw [hr]; exact Algebra.IsAlgebraic.isAlgebraic y

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound
