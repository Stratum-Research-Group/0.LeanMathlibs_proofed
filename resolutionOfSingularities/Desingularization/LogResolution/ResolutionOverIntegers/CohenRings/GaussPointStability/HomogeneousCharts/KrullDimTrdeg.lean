import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.DimensionInequality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.KunzRegularityLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.CountableTranscendenceDegree
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

namespace KrullDimTrdegBound
open MvPolynomial

theorem ringKrullDim_le_add_trdeg {Λ L K R : Type u} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [Field L] [Algebra Λ L]
    [IsFractionRing Λ L] [Field K] [Algebra L K] [CommRing R] [IsLocalRing R] [Algebra Λ R] (ι : R →+* K)
    (hι : Function.Injective ι) (hc : ∀ c, ι (algebraMap Λ R c) = algebraMap L K (algebraMap Λ L c))
    (hK : ∀ x : K, ∃ a b, ι b ≠ 0 ∧ x * ι b = ι a) {n : ℕ} (ψ : MvPolynomial (Fin n) Λ →ₐ[Λ] R)
    (hψ : ∀ r : R, ∃ a b, IsUnit (ψ b) ∧ r * ψ b = ψ a) :
    ∃ g : ℕ, Algebra.trdeg L K = g ∧ ringKrullDim R ≤ ringKrullDim Λ + g := by
  let P : Ideal (MvPolynomial (Fin n) Λ) := (maximalIdeal R).comap ψ
  let fg : MvPolynomial (Fin n) L →ₐ[L] K := aeval fun i => ι (ψ (X i))
  have hfg : ∀ a, fg (map (algebraMap Λ L) a) = ι (ψ a) := fun a => by
    have : fg.toRingHom.comp (map (algebraMap Λ L)) = ι.comp ψ.toRingHom := by
      refine ringHom_ext (fun c => ?_) fun i => by simp [fg]
      simp only [fg, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [← algebraMap_eq, ψ.commutes, hc]
    exact RingHom.congr_fun this a
  obtain ⟨h₂, g, e₂, hg, s₂⟩ := LogPrincipalizationOfFrames.DepthDimension.exists_height_ker_add_trdeg_eq fg fun x => by
    obtain ⟨r, r', hr', e⟩ := hK x
    obtain ⟨a, b, hb, ea⟩ := hψ r
    obtain ⟨a', b', hb', ea'⟩ := hψ r'
    refine ⟨map (algebraMap Λ L) (a * b'), map (algebraMap Λ L) (a' * b), ?_, ?_⟩
    · rw [hfg, map_mul, ← ea', map_mul, map_mul]
      exact mul_ne_zero (mul_ne_zero hr' (hb'.map ι).ne_zero) (hb.map ι).ne_zero
    · rw [hfg, hfg, map_mul ψ, map_mul ψ, ← ea, ← ea']
      simp only [map_mul]; rw [← e]; ring
  let F : Localization.AtPrime P →+* R := IsLocalization.lift (M := P.primeCompl) (g := ψ.toRingHom) fun y => by
    by_contra hn; exact y.2 hn
  have hF : ∀ a, F (algebraMap _ _ a) = ψ a := fun a => IsLocalization.lift_eq _ a
  have hFs : Function.Surjective F := fun r => by
    obtain ⟨a, b, hb, e⟩ := hψ r
    have hbP : b ∈ P.primeCompl := fun h => h hb
    refine ⟨IsLocalization.mk' _ a ⟨b, hbP⟩, hb.mul_right_cancel ?_⟩
    rw [e, ← hF b, ← map_mul, IsLocalization.mk'_spec _ a ⟨b, hbP⟩, hF]
  have : IsDomain R := hι.isDomain ι
  have : (RingHom.ker F).IsPrime := RingHom.ker_isPrime F
  have hcat := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.height_add_ringKrullDim_quotient_le (RingHom.ker F)
  let _ : Algebra (MvPolynomial (Fin n) Λ) (MvPolynomial (Fin n) L) := algebraMvPolynomial
  have hI : (RingHom.ker F).height = h₂ := by
    rw [← IsLocalization.height_under P.primeCompl (RingHom.ker F), ← e₂,
      ← IsLocalization.height_under ((nonZeroDivisors Λ).map (C (σ := Fin n))) (RingHom.ker fg)]
    congr 1
    ext a
    show F (algebraMap _ _ a) = 0 ↔ fg (map (algebraMap Λ L) a) = 0
    rw [hF, hfg, map_eq_zero_iff ι hι]
  rw [hI, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hFs),
    IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)] at hcat
  have hP : ((P.height : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim Λ + (n : ℕ) := by
    have := MvPolynomial.ringKrullDim_of_isNoetherianRing (R := Λ) (ι := Fin n)
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin, WithBot.coe_natCast] at this
    rw [← this]
    exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  refine ⟨g, hg, ?_⟩
  have h3 : (h₂ : WithBot ℕ∞) + ringKrullDim R ≤ (h₂ : WithBot ℕ∞) + (ringKrullDim Λ + (g : ℕ)) := by
    calc (h₂ : WithBot ℕ∞) + ringKrullDim R = ((h₂ : ℕ∞) : WithBot ℕ∞) + ringKrullDim R := rfl
      _ ≤ _ := hcat
      _ ≤ ringKrullDim Λ + (n : ℕ) := hP
      _ = (h₂ : WithBot ℕ∞) + (ringKrullDim Λ + (g : ℕ)) := by
        rw [← s₂, Nat.cast_add, add_comm (ringKrullDim Λ), add_assoc, add_comm (g : WithBot ℕ∞)]
  exact ENat.WithBot.add_le_add_natCast_left_iff.1 h3

end KrullDimTrdegBound

theorem dimensionInequality (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : DimensionInequality Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A P hP hAfg hAfr
  have := hB.isNoetherianRing_of_frobeniusLiftBase
  have := hB.isDomain
  have hb := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  let _ := FractionRing.liftAlgebra Λ K
  have htr : Algebra.trdeg Λ K = Algebra.trdeg (FractionRing Λ) K := by
    have : Algebra.IsAlgebraic Λ (FractionRing Λ) := IsLocalization.isAlgebraic _ (nonZeroDivisors Λ)
    rw [← trdeg_add_eq Λ (FractionRing Λ) (A := K), trdeg_eq_zero, zero_add]
  set R := localizationAt A P with hRdef
  have hRA : R ∈ spec A := ⟨P, hP, rfl⟩
  obtain ⟨hl, hAR, hloc⟩ := hb.spec_iff.1 hRA
  have : IsLocalRing R := hb.loc_iff.1 hl
  obtain ⟨σ, hσ⟩ := hAfg
  let g : Fin σ.card → R := fun i => ⟨σ.equivFin.symm i, hAR (hσ ▸ Algebra.subset_adjoin (σ.equivFin.symm i).2)⟩
  let ψ : MvPolynomial (Fin σ.card) Λ →ₐ[Λ] R := MvPolynomial.aeval g
  have hψA : ∀ a ∈ A, ∃ q, (ψ q : K) = a := fun a ha => by
    have : A ≤ (R.val.comp ψ).range := by
      rw [← hσ]
      exact Algebra.adjoin_le fun x hx => ⟨MvPolynomial.X (σ.equivFin ⟨x, hx⟩), by simp [ψ, g]⟩
    exact this ha
  have hψ : ∀ r : R, ∃ a b, IsUnit (ψ b) ∧ r * ψ b = ψ a := fun r => by
    obtain ⟨a, ha, b, hb', hu, er⟩ := hloc r r.2
    obtain ⟨qa, rfl⟩ := hψA a ha
    obtain ⟨qb, rfl⟩ := hψA b hb'
    exact ⟨qa, qb, (hb.isU_iff _).1 hu, Subtype.ext (by push_cast; rw [er, div_mul_cancel₀ _ hu.2.1])⟩
  obtain ⟨gg, hg, hdim⟩ := KrullDimTrdegBound.ringKrullDim_le_add_trdeg (L := FractionRing Λ) R.val.toRingHom Subtype.val_injective
    (fun c => IsScalarTower.algebraMap_apply Λ (FractionRing Λ) K c) (fun x => by
      obtain ⟨a, ha, b, hb', h0, rfl⟩ := hAfr x
      exact ⟨⟨a, hAR ha⟩, ⟨b, hAR hb'⟩, h0, div_mul_cancel₀ _ h0⟩) ψ hψ
  refine ⟨gg, htr.trans hg, ?_⟩
  rw [hB.dim, ← Nat.cast_add] at hdim
  refine hdim.trans_eq ?_
  congr 1; omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
