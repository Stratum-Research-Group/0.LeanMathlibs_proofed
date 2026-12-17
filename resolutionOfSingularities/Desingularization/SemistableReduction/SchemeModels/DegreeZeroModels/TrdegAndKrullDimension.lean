import Mathlib
import Desingularization.Statements
namespace Desingularization.SemistableReduction.SchemeModels
namespace DegreeZeroModels
universe u

theorem ringKrullDim_le_of_isIntegral (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] [FaithfulSMul R A] : ringKrullDim R ≤ ringKrullDim A := by
  have hinj : Function.Injective (algebraMap R A) := FaithfulSMul.algebraMap_injective R A
  have key : ∀ p : LTSeries (PrimeSpectrum R), ∃ q : LTSeries (PrimeSpectrum A),
      q.length = p.length ∧ Ideal.comap (algebraMap R A) q.last.asIdeal = p.last.asIdeal := by
    intro p
    induction p using RelSeries.inductionOn' with
    | singleton x =>
      obtain ⟨Q, -, hQ, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal (⊥ : Ideal A)
        (by change Ideal.comap (algebraMap R A) ⊥ ≤ x.asIdeal; rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
      exact ⟨RelSeries.singleton _ ⟨Q, hQ⟩, rfl, hc⟩
    | snoc p x hx ih =>
      obtain ⟨q, hl, hc⟩ := ih
      have hx' : p.last < x := hx
      obtain ⟨Q, hle, hQ, hc'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal q.last.asIdeal
        (by change Ideal.comap (algebraMap R A) q.last.asIdeal ≤ x.asIdeal; rw [hc]; exact le_of_lt hx')
      have hlt : q.last < (⟨Q, hQ⟩ : PrimeSpectrum A) := by
        refine lt_of_le_of_ne (show q.last.asIdeal ≤ Q from hle) ?_
        intro heq
        have : p.last = x := by
          ext1
          rw [← hc, ← hc', heq]
        exact (ne_of_lt hx') this
      exact ⟨q.snoc ⟨Q, hQ⟩ hlt, by simp [hl], by simpa using hc'⟩
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨q, hl, -⟩ := key p
  rw [← hl]
  exact le_iSup (fun q : LTSeries (PrimeSpectrum A) => (q.length : WithBot ℕ∞)) q

theorem exists_trdeg_eq_le_ringKrullDim (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ s : ℕ, Algebra.trdeg k A = s ∧ (s : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  letI : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  haveI : Module.Finite (MvPolynomial (Fin s) k) A := hfin
  haveI : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  refine ⟨s, ?_, ?_⟩
  · classical
    let x : ULift.{u} (Fin s) → A := fun i => g (MvPolynomial.X i.down)
    have hind : AlgebraicIndependent k x :=
      ((MvPolynomial.algebraicIndependent_X (Fin s) k).map' hg).comp ULift.down ULift.down_injective
    have hS : ∀ f : MvPolynomial (Fin s) k, g f ∈ Algebra.adjoin k (Set.range x) := by
      have h : Algebra.adjoin k (Set.range (MvPolynomial.X : Fin s → MvPolynomial (Fin s) k)) ≤
          (Algebra.adjoin k (Set.range x)).comap g :=
        Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨ULift.up i, rfl⟩)
      rw [MvPolynomial.adjoin_range_X] at h
      intro f
      exact h (Algebra.mem_top : f ∈ (⊤ : Subalgebra k (MvPolynomial (Fin s) k)))
    letI : Algebra (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range x)) :=
      (g.codRestrict _ hS).toRingHom.toAlgebra
    haveI : IsScalarTower (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range x)) A :=
      IsScalarTower.of_algebraMap_eq (fun f => rfl)
    have hbasis : IsTranscendenceBasis k x := by
      rw [hind.isTranscendenceBasis_iff_isAlgebraic]
      haveI : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) A :=
        ⟨fun a => (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) a).tower_top⟩
      exact Algebra.IsIntegral.isAlgebraic
    rw [← hbasis.cardinalMk_eq_trdeg]
    simp
  · have h1 := ringKrullDim_le_of_isIntegral (MvPolynomial (Fin s) k) A
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, zero_add] at h1
    exact h1

end DegreeZeroModels
end Desingularization.SemistableReduction.SchemeModels
