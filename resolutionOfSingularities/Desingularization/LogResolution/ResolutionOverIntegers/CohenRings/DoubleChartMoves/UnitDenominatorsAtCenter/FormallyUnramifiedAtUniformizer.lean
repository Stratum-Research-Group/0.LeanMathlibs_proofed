import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.QuotientDerivation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.FormallyUnramifiedAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusFiniteEssFiniteType
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnramifiedAtUniformizer

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

theorem finite_kaehlerDifferential_of_finite_frobenius {P A : Type*} [CommRing P] [CommRing A] [Algebra P A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (h : (frobenius A p).Finite) : Module.Finite A Ω[A⁄P] := by
  classical
  obtain ⟨S, hS⟩ := @Module.Finite.fg_top A A _ _ (frobenius A p).toAlgebra.toModule h
  refine ⟨⟨S.image (KaehlerDifferential.D P A), ?_⟩⟩
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ @Submodule.span A A _ _ (frobenius A p).toAlgebra.toModule (S : Set A) := by rw [hS]; trivial
  refine @Submodule.span_induction A A _ _ (frobenius A p).toAlgebra.toModule _
    (fun x _ => KaehlerDifferential.D P A x ∈ Submodule.span A (S.image (KaehlerDifferential.D P A) : Set Ω[A⁄P]))
    (fun x hx => Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)) (by simp) (fun x y _ _ hx hy => by
      rw [map_add]; exact Submodule.add_mem _ hx hy) (fun c x _ hx => ?_) a ha
  change KaehlerDifferential.D P A (c ^ p * x) ∈ _
  rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul, smul_zero,
    add_zero]
  exact Submodule.smul_mem _ _ hx

theorem formallyUnramifiedAtUniformizer : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.FormallyUnramifiedAtUniformizerPrimes.{u} := by
  intro kb _ _ A _ _ _ π r M Eω nB E _ _ _ e τ X θB ω bix s sb sb' hπ hs hsbω hsb' hsb'b hsb's hC _ hX hθ hloc Q _ hπQ
  letI : Algebra (MvPolynomial (Fin r ⊕ (Fin M ⊕ Fin Eω)) ℤ) A :=
    (MvPolynomial.aeval (R := ℤ) (Sum.elim X (Sum.elim θB ω))).toRingHom.toAlgebra
  obtain ⟨hp, _⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt kb (Desingularization.LogResolution.FFiniteCharPos.pos (k := kb))
  have : Fact (ringExpChar kb).Prime := ⟨hp⟩
  have : Nontrivial A := ⟨⟨0, 1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one Q).2 (h ▸ Q.zero_mem))⟩⟩
  have : CharP A (ringExpChar kb) := charP_of_injective_algebraMap (algebraMap kb A).injective _
  have : Module.Finite A Ω[A⁄MvPolynomial (Fin r ⊕ (Fin M ⊕ Fin Eω)) ℤ] :=
    finite_kaehlerDifferential_of_finite_frobenius _ (GeometricallyRegularFibers.RegularLocusOpen.frobenius_finite_of_essFiniteType kb A (Desingularization.LogResolution.FrobeniusFinite.finite_frobenius_of_charP kb (ringExpChar kb)))
  have hπ' : ∃ p, MvPolynomial.aeval (R := ℤ) (Sum.elim X (Sum.elim θB ω)) p = π := by
    refine Subring.closure_le (t := (MvPolynomial.aeval (R := ℤ) (Sum.elim X (Sum.elim θB ω))).toRingHom.range) |>.2 ?_ hπ
    rintro _ ⟨a, rfl⟩
    exact ⟨MvPolynomial.X (Sum.inl a), by simp⟩
  set P := MvPolynomial (Fin r ⊕ (Fin M ⊕ Fin Eω)) ℤ
  set S := (Ideal.span {π} : Ideal A) • (⊤ : Submodule A Ω[A⁄P])
  have hN : ∀ n : Ω[A⁄P] ⧸ S, π • n = 0 := by
    intro n
    induction n using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π) Submodule.mem_top
  let D' : A →+ Ω[A⁄P] ⧸ S := AddMonoidHom.mk' (fun a => S.mkQ (KaehlerDifferential.D P A a)) (by intros; simp)
  have hL : ∀ a b, D' (a * b) = a • D' b + b • D' a := by
    intro a b
    simp [D', Derivation.leibniz]
  have hP : ∀ p, D' (MvPolynomial.aeval (R := ℤ) (Sum.elim X (Sum.elim θB ω)) p) = 0 := by
    intro p
    show S.mkQ (KaehlerDifferential.D P A (algebraMap P A p)) = 0
    rw [Derivation.map_algebraMap, map_zero]
  have hd : ∀ a : A, KaehlerDifferential.D P A a ∈ S := by
    intro a
    rw [← Submodule.Quotient.mk_eq_zero]
    exact map_eq_zero_of_formallyUnramified hsbω hsb' hsb'b hsb's hC hX hθ hloc hN D' hL hP hπ' a
  exact formallyUnramified_atPrime_of_d_mem_span π hd Q hπQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnramifiedAtUniformizer
