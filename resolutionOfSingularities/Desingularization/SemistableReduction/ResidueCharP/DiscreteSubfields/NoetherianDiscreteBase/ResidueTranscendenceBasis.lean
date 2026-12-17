import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DimensionFormulaOverDVR

namespace Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR

open MvPolynomial

section
variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] (𝔪 : Ideal O) (𝔭 : Ideal A) [𝔭.LiesOver 𝔪]

theorem quotientMk_aeval_eq {σ : Type*} (w : σ → A) (P : MvPolynomial σ O) :
    Ideal.Quotient.mk 𝔭 (aeval w P) =
      aeval (fun i => Ideal.Quotient.mk 𝔭 (w i)) (MvPolynomial.map (Ideal.Quotient.mk 𝔪) P) := by
  have h1 := MvPolynomial.aeval_algebraMap_apply (A := A) (B := A ⧸ 𝔭) w P
  have h2 := MvPolynomial.aeval_map_algebraMap (R := O) (O ⧸ 𝔪) (fun i => Ideal.Quotient.mk 𝔭 (w i)) P
  rw [Ideal.Quotient.algebraMap_eq] at h1 h2
  rw [h2, ← h1]
  rfl

end

theorem exists_residue_transcendence_basis {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A]
    [Algebra.FiniteType O A] (ϖ : O) (hϖ : Irreducible ϖ) (𝔭 : Ideal A) [h𝔭 : 𝔭.IsPrime]
    (hmem : algebraMap O A ϖ ∈ 𝔭) :
    ∃ (d : ℕ) (W : Fin d → A),
      (∀ P : MvPolynomial (Fin d) O, aeval W P ∈ 𝔭 → ∀ m, P.coeff m ∈ Ideal.span {ϖ}) ∧
      (∀ f : A, ∃ P : MvPolynomial (Option (Fin d)) O, (∃ m, P.coeff m ∉ Ideal.span {ϖ}) ∧
        aeval (fun o => Option.elim o f W) P ∈ 𝔭) ∧
      (∀ 𝔭' : Ideal A, 𝔭'.IsPrime → 𝔭 ≤ 𝔭' →
        (∀ P : MvPolynomial (Fin d) O, aeval W P ∈ 𝔭' → aeval W P ∈ 𝔭) → 𝔭' ≤ 𝔭) := by
  classical
  set 𝔪 : Ideal O := Ideal.span {ϖ} with h𝔪
  have hmax : 𝔪.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  have hlo : 𝔭.LiesOver 𝔪 := by
    refine ⟨hmax.eq_of_le ?_ ?_⟩
    · exact (Ideal.IsPrime.under O 𝔭).ne_top
    · rw [h𝔪, Ideal.span_le, Set.singleton_subset_iff]
      exact hmem
  have : FaithfulSMul (O ⧸ 𝔪) (A ⧸ 𝔭) := by
    let := Ideal.Quotient.field 𝔪
    exact (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (O ⧸ 𝔪) (A ⧸ 𝔭)).injective
  have : Algebra.FiniteType (O ⧸ 𝔪) (A ⧸ 𝔭) :=
    Algebra.FiniteType.of_restrictScalars_finiteType O (O ⧸ 𝔪) (A ⧸ 𝔭)
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (O ⧸ 𝔪) (A ⧸ 𝔭)).FG)
  have : Algebra.IsAlgebraic (Algebra.adjoin (O ⧸ 𝔪) (t : Set (A ⧸ 𝔭))) (A ⧸ 𝔭) := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ Algebra.adjoin (O ⧸ 𝔪) (t : Set (A ⧸ 𝔭)) := by rw [ht]; trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin (O ⧸ 𝔪) (t : Set (A ⧸ 𝔭)))
  obtain ⟨u, hut, hu⟩ := exists_isTranscendenceBasis_subset (R := O ⧸ 𝔪) (t : Set (A ⧸ 𝔭))
  have : Finite u := (t.finite_toSet.subset hut).to_subtype
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin u
  have hV : IsTranscendenceBasis (O ⧸ 𝔪) (fun i : Fin d => ((e.symm i : u) : A ⧸ 𝔭)) :=
    hu.comp_equiv e.symm
  choose W hW using fun i : Fin d => Ideal.Quotient.mk_surjective ((e.symm i : u) : A ⧸ 𝔭)
  have hV' : IsTranscendenceBasis (O ⧸ 𝔪) (fun i : Fin d => Ideal.Quotient.mk 𝔭 (W i)) := by
    simpa only [hW] using hV
  have hind := hV'.1
  have hi : ∀ P : MvPolynomial (Fin d) O, aeval W P ∈ 𝔭 → MvPolynomial.map (Ideal.Quotient.mk 𝔪) P = 0 := by
    intro P hP
    rw [← Ideal.Quotient.eq_zero_iff_mem, quotientMk_aeval_eq 𝔪 𝔭] at hP
    exact (algebraicIndependent_iff.mp hind) _ hP
  refine ⟨d, W, ?_, ?_, ?_⟩
  · intro P hP m
    have := congrArg (MvPolynomial.coeff m) (hi P hP)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  · intro f
    have halg : IsAlgebraic (Algebra.adjoin (O ⧸ 𝔪) (Set.range fun i : Fin d => Ideal.Quotient.mk 𝔭 (W i)))
        (Ideal.Quotient.mk 𝔭 f) := hV'.isAlgebraic.isAlgebraic _
    have hnot : ¬ AlgebraicIndependent (O ⧸ 𝔪)
        (fun o : Option (Fin d) => o.elim (Ideal.Quotient.mk 𝔭 f) fun i => Ideal.Quotient.mk 𝔭 (W i)) := by
      rw [hind.option_iff_transcendental]
      exact fun h => h halg
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨Pb, hPb, hne⟩ := hnot
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective Pb
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hne
    refine ⟨P, ⟨m, ?_⟩, ?_⟩
    · rw [MvPolynomial.coeff_map] at hm
      exact fun h => hm (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    · rw [← Ideal.Quotient.eq_zero_iff_mem, quotientMk_aeval_eq 𝔪 𝔭, ← hPb]
      congr 2
      funext o
      cases o <;> rfl
  · intro 𝔭' h𝔭' hle hcomap f hf
    by_contra hfn
    have hf0 : Ideal.Quotient.mk 𝔭 f ≠ 0 := fun h => hfn (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have halg : IsAlgebraic (Algebra.adjoin (O ⧸ 𝔪) (Set.range fun i : Fin d => Ideal.Quotient.mk 𝔭 (W i)))
        (Ideal.Quotient.mk 𝔭 f) := hV'.isAlgebraic.isAlgebraic _
    have hne := Ideal.comap_ne_bot_of_algebraic_mem (I := 𝔭'.map (Ideal.Quotient.mk 𝔭)) hf0
      (Ideal.mem_map_of_mem _ hf) halg
    obtain ⟨⟨y, hy⟩, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Pb, rfl⟩ := hy
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective Pb
    apply hy0
    have hyI' : Ideal.Quotient.mk 𝔭 (aeval W P) ∈ 𝔭'.map (Ideal.Quotient.mk 𝔭) := by
      rw [quotientMk_aeval_eq 𝔪 𝔭]
      exact hyI
    have h3 : aeval W P ∈ 𝔭' := by
      have := Ideal.mem_comap.mpr hyI'
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hle] at this
      exact this
    have h4 := hi P (hcomap P h3)
    ext
    simp [h4]

end Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR
