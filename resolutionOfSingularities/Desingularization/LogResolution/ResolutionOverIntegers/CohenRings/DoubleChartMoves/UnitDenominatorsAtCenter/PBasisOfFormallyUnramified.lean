import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.EvaluationModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.PBasisOfUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.RationalFunctionFieldCounterexample
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PBasisOfFormallyUnramified

open KaehlerDifferential Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler

theorem frobenius_finite_of_finiteType (p : ℕ) [hp : Fact p.Prime] {R B : Type u} [CommRing R] [CommRing B] [CharP R p]
    [CharP B p] (φ : R →+* B) (hφ : φ.FiniteType) (h : (frobenius R p).Finite) :
    (frobenius B p).Finite := by
  have h1 : ((frobenius B p).comp φ).FiniteType := by
    have e : (frobenius B p).comp φ = φ.comp (frobenius R p) := by
      ext x
      simp [frobenius_def]
    rw [e]
    exact hφ.comp h.finiteType
  exact RingHom.IsIntegral.to_finite
    (fun x => ⟨Polynomial.X ^ p - Polynomial.C x,
      Polynomial.monic_X_pow_sub_C x hp.out.ne_zero, by simp [frobenius_def]⟩)
    (RingHom.FiniteType.of_comp_finiteType h1)

theorem isPBasisOfRing_of_formallyUnramified (p : ℕ) [Fact p.Prime] {A K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CharP A p] [CharP K p] {d : ℕ} (z : Fin d → A)
    (hF : (frobenius A p).Finite)
    (hunr : (MvPolynomial.aeval (R := ℤ) z).toRingHom.FormallyUnramified) (z₀ : Fin d → K)
    (hz₀ : IsPBasisOfRing p z₀) :
    IsPBasisOfRing p z := by
  have hsp := TiltFrameReduction.span_range_D_eq_top_of_formallyUnramified z hunr
  have hK : (MvPolynomial.aeval (R := ℤ)
      (fun i => algebraMap A K (z i))).toRingHom.FormallyUnramified := by
    have e : (MvPolynomial.aeval (R := ℤ) (fun i => algebraMap A K (z i))).toRingHom =
        (algebraMap A K).comp (MvPolynomial.aeval (R := ℤ) z).toRingHom :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)
    rw [e]
    exact hunr.comp (RingHom.formallyUnramified_algebraMap.2
      (Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A)))
  obtain ⟨b₀, -⟩ := exists_basis_kaehlerDifferential_of_isPBasisOfRing _ z₀ hz₀
  have hliK : LinearIndependent K (fun i => D ℤ K (algebraMap A K (z i))) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (TiltFrameReduction.span_range_D_eq_top_of_formallyUnramified _ hK).ge
      (by rw [Module.finrank_eq_card_basis b₀])
  have hli : LinearIndependent A (fun i => D ℤ A (z i)) := by
    refine LinearIndependent.of_comp (KaehlerDifferential.map ℤ ℤ A K) ?_
    have := hliK.restrict_scalars' A
    convert this using 1
    funext i
    simp [KaehlerDifferential.map_D]
  exact isPBasisOfRing_of_basis_kaehlerDifferential _ z hF (Module.Basis.mk hli hsp.ge) (fun i => by simp)

theorem isPBasisOfRing_and_algebraMap_of_finiteType (p : ℕ) [Fact p.Prime] (kb : Type u) {A K : Type u} [Field kb] [CharP kb p]
    [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Algebra kb A] [Algebra kb K]
    (hk : (frobenius kb p).Finite)
    (hft : Algebra.FiniteType kb A) {d : ℕ} (z : Fin d → A)
    (hunr : (MvPolynomial.aeval (R := ℤ) z).toRingHom.FormallyUnramified) (z₀ : Fin d → K)
    (hz₀ : IsPBasisOfRing p z₀) :
    IsPBasisOfRing p z ∧ IsPBasisOfRing p (fun i => algebraMap A K (z i)) := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap kb K).injective _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap kb A).injective _
  have hA := isPBasisOfRing_of_formallyUnramified p z (frobenius_finite_of_finiteType p (algebraMap kb A) (RingHom.finiteType_algebraMap.2 hft) hk)
    hunr z₀ hz₀
  exact ⟨hA, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PBasisExamples.isPBasisOfRing_algebraMap_fractionRing hA⟩

theorem isPBasisOfFormallyUnramified : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsPBasisOfFormallyUnramified.{u} := by
  intro kb K _ _ _ _ A d z hfr hunr hfg hz
  obtain ⟨z₀, hz₀⟩ := hz
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt kb (Desingularization.LogResolution.FFiniteCharPos.pos (k := kb))
  haveI : Fact (ringExpChar kb).Prime := ⟨hp⟩
  haveI : IsFractionRing A K := IsFractionRing.of_field A K fun x => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have hk : (frobenius kb (ringExpChar kb)).Finite := by
    have := Desingularization.LogResolution.FrobeniusFinite.finite (k := kb)
    rwa [Desingularization.LogResolution.frobenius_congr_expChar kb rfl] at this
  exact isPBasisOfRing_and_algebraMap_of_finiteType _ kb hk ((Subalgebra.fg_iff_finiteType A).1 hfg) z hunr z₀ hz₀

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PBasisOfFormallyUnramified
