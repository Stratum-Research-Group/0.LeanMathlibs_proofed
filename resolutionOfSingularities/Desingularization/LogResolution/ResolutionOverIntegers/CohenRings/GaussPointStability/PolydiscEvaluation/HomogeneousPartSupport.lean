import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TwistedEvalLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.HomogeneousTerms
import Mathlib.RingTheory.Valuation.LocalSubring
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t₀ : Fin m → k}

namespace LaurentPresentationAt
variable {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀} {l : ℕ} (D : LaurentPresentationAt K P l)

theorem toLaurent_homogeneousPart (hinj : Function.Injective (laurentEval (comapBase (K := K) P.R) D.v D.hv)) (a : D.A) (d : Fin l →₀ ℤ) :
    D.pre ⟨D.homogeneousPart a d, D.hterm a d⟩ = AddMonoidAlgebra.single d ((D.pre a).coeff d) :=
  hinj (by rw [D.hpre]; rfl)

theorem twistedEval_homogeneousPart (hinj : Function.Injective (laurentEval (comapBase (K := K) P.R) D.v D.hv)) (γ : Fin l → (UntiltField V P.ξ)ˣ)
    (a : D.A) (d : Fin l →₀ ℤ) :
    D.twistedEval γ ⟨D.homogeneousPart a d, D.hterm a d⟩ = P.η ⟨D.homogeneousPart a d, D.subalgebra_le_supportRing (D.hterm a d)⟩ *
      ((∏ i, γ i ^ d i : (UntiltField V P.ξ)ˣ) : UntiltField V P.ξ) := by
  rw [twistedEval, RingHom.comp_apply, toLaurent_homogeneousPart D hinj, laurentLift_mul_single, laurentLift_eq_eval_of_laurentEval_mem D _ (D.subalgebra_le_supportRing (D.hterm a d))]
  rfl

theorem exists_eval_homogeneousPart_ne_zero_of_twistedEval_ne_zero (γ : Fin l → (UntiltField V P.ξ)ˣ) (b : D.A) (hb : D.twistedEval γ b ≠ 0) :
    ∃ d, P.η ⟨D.homogeneousPart b d, D.subalgebra_le_supportRing (D.hterm b d)⟩ ≠ 0 := by
  by_contra h
  push_neg at h
  apply hb
  rw [twistedEval_eq_sum]
  exact Finset.sum_eq_zero fun d _ => by rw [h d, zero_mul]

theorem mul_homogeneousPart_eq_homogeneousPart_add (G : TorusGrading k K' l) (hdeg : ∀ i, D.v i ∈ G.pc (Pi.single i 1))
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (f : K) (e : Fin l →₀ ℤ) (a b : D.A)
    (h : algebraMap K K' f * laurentMonomial D.v e * b = a) (d : Fin l →₀ ℤ) :
    algebraMap K K' f * laurentMonomial D.v e * D.homogeneousPart b d = D.homogeneousPart a (e + d) := by
  have h1 : algebraMap K K' f * laurentEval (comapBase (K := K) P.R) D.v D.hv
      (AddMonoidAlgebra.single e 1 * D.pre b) = laurentEval (comapBase (K := K) P.R) D.v D.hv (D.pre a) := by
    rw [map_mul, laurentEval_single, D.hpre, D.hpre, ← h]
    simp only [OneMemClass.coe_one, map_one, one_mul]
    ring
  have h2 := mul_laurentEval_single_coeff_of_mul_laurentEval_eq G _ D.hv hdeg hK f _ _ h1 (e + d)
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at h2
  rw [homogeneousPart, homogeneousPart, laurentEval_single]
  rw [laurentEval_single, laurentMonomial_add D.hv] at h2
  rw [laurentEval_single] at h2 ⊢
  simp only [neg_add_cancel_left] at h2
  linear_combination h2

theorem exists_homogeneous_fraction_of_mem_localizationAt [FaithfulSMul k K'] (hC : UntiltFieldIsValued V) (G : TorusGrading k K' l) (hdeg : ∀ i, D.v i ∈ G.pc (Pi.single i 1))
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hinj : Function.Injective (laurentEval (comapBase (K := K) P.R) D.v D.hv))
    (f : K) (e : Fin l →₀ ℤ) {x : K'} (hx : x = algebraMap K K' f * laurentMonomial D.v e) (γ γ' : Fin l → (UntiltField V P.ξ)ˣ)
    (hxγ : x ∈ localizationAt D.A (RingHom.ker (D.twistedEval γ))) :
    ∃ (a' b' : D.A) (d : Fin l →₀ ℤ), x * b' = a' ∧ P.η ⟨b', D.subalgebra_le_supportRing b'.2⟩ ≠ 0 ∧
      D.twistedEval γ' b' = P.η ⟨b', D.subalgebra_le_supportRing b'.2⟩ * ((∏ i, γ' i ^ d i : (UntiltField V P.ξ)ˣ) : UntiltField V P.ξ) ∧
      D.twistedEval γ' a' = P.η ⟨a', D.subalgebra_le_supportRing a'.2⟩ * ((∏ i, γ' i ^ (e + d) i : (UntiltField V P.ξ)ˣ) : UntiltField V P.ξ) := by
  haveI := (hC P.ξ P.dist).2.1
  obtain ⟨a, b, hb, hxab⟩ := (mem_localizationAt (RingHom.ker_isPrime (D.twistedEval γ))).1 hxγ
  have hb' : D.twistedEval γ b ≠ 0 := fun h => hb (RingHom.mem_ker.2 h)
  obtain ⟨d, hd⟩ := exists_eval_homogeneousPart_ne_zero_of_twistedEval_ne_zero D γ b hb'
  have hb0 : (b : K') ≠ 0 := by
    intro h0
    apply hb'
    have : b = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hrel : algebraMap K K' f * laurentMonomial D.v e * b = a := by
    rw [← hx, hxab, div_mul_cancel₀ _ hb0]
  refine ⟨⟨D.homogeneousPart a (e + d), D.hterm a (e + d)⟩, ⟨D.homogeneousPart b d, D.hterm b d⟩, d, ?_, hd,
    twistedEval_homogeneousPart D hinj γ' b d, twistedEval_homogeneousPart D hinj γ' a (e + d)⟩
  show x * D.homogeneousPart b d = D.homogeneousPart a (e + d)
  rw [hx, mul_homogeneousPart_eq_homogeneousPart_add D G hdeg hK f e a b hrel d]

theorem support_eq_localizationAt_ker_twistedEval_one [FaithfulSMul k K'] (hC : UntiltFieldIsValued V) {X : PointSpace k K'} (hX : IsNormalVariety X) (hPX : P.R ∈ X)
    (hAX : spec D.A ⊆ X) [IsLocalRing P.R] : P.R = localizationAt D.A (RingHom.ker (D.twistedEval 1)) := by
  haveI := (hC P.ξ P.dist).2.1
  have hq := RingHom.ker_isPrime (D.twistedEval 1)
  set R₀ := localizationAt D.A (RingHom.ker (D.twistedEval 1))
  have hR₀ : R₀ ∈ X := hAX ⟨_, hq, rfl⟩
  have hle : R₀ ≤ P.R := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact D.subalgebra_le_supportRing hx
    · have hb' : P.η ⟨b, D.subalgebra_le_supportRing b.2⟩ ≠ 0 := by
        rw [← twistedEval_one]; exact fun h => hb (RingHom.mem_ker.2 h)
      exact (not_not.1 (mt (P.ker ⟨b, D.subalgebra_le_supportRing b.2⟩).2 hb')).2.2
  have hdom : Dominates P.R R₀ := by
    refine ⟨hle, fun x ⟨hxR, hxn⟩ => ⟨hle hxR, fun hU => ?_⟩⟩
    obtain ⟨a, b, hb, hxab⟩ := (mem_localizationAt hq).1 hxR
    have hb' : P.η ⟨b, D.subalgebra_le_supportRing b.2⟩ ≠ 0 := by
      rw [← twistedEval_one]; exact fun h => hb (RingHom.mem_ker.2 h)
    have hb0 : (b : K') ≠ 0 := by
      intro h0; apply hb'
      have : (⟨b, D.subalgebra_le_supportRing b.2⟩ : P.R) = 0 := Subtype.ext h0
      rw [this, map_zero]
    have ha : a ∈ RingHom.ker (D.twistedEval 1) := by
      by_contra ha
      exact hxn (by rw [hxab]; exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isUnitIn_div_iff (isUnitIn_localizationAt hb) |>.2 (isUnitIn_localizationAt ha))
    have hxη : P.η ⟨x, hle hxR⟩ * P.η ⟨b, D.subalgebra_le_supportRing b.2⟩ = P.η ⟨a, D.subalgebra_le_supportRing a.2⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext (by show x * b = a; rw [hxab, div_mul_cancel₀ _ hb0])
    rw [← twistedEval_one D a, RingHom.mem_ker.1 ha] at hxη
    have hx0 : P.η ⟨x, hle hxR⟩ = 0 := by
      rcases mul_eq_zero.1 hxη with h | h
      · exact h
      · exact absurd h hb'
    exact (P.ker _).1 hx0 hU
  obtain ⟨W, hW, hWd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_valuationSubalgebra_dominates P.R
  exact (hX.2 _ hR₀ _ hPX W hW ⟨hdom.1.trans hWd.1, hdom.2.trans hWd.2⟩ hWd).symm
end LaurentPresentationAt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
