import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.LiftAndTwistedEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.HomogeneousTerms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib.RingTheory.Valuation.LocalSubring
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.HomogeneousTermsSupplement
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

section
variable {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {l : ℕ} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation K P l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.toLaurent_homogeneousTerm (hinj : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) D.v D.hv)) (a : D.A) (d : Fin l →₀ ℤ) :
    D.pre ⟨D.homogeneousTerm a d, D.hterm a d⟩ = AddMonoidAlgebra.single d ((D.pre a).coeff d) :=
  hinj (by rw [D.hpre]; rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_homogeneousTerm (hinj : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) D.v D.hv)) (γ : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ)
    (a : D.A) (d : Fin l →₀ ℤ) :
    D.twistedEval γ ⟨D.homogeneousTerm a d, D.hterm a d⟩ = P.η ⟨D.homogeneousTerm a d, D.subalgebra_le_support (D.hterm a d)⟩ *
      ((∏ i, γ i ^ d i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.toLaurent_homogeneousTerm D hinj, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentLift_mul_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.laurentLift_eq_eval_of_mem D _ (D.subalgebra_le_support (D.hterm a d))]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_eval_homogeneousTerm_ne_zero (γ : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) (b : D.A) (hb : D.twistedEval γ b ≠ 0) :
    ∃ d, P.η ⟨D.homogeneousTerm b d, D.subalgebra_le_support (D.hterm b d)⟩ ≠ 0 := by
  by_contra h
  push_neg at h
  apply hb
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_eq_sum]
  exact Finset.sum_eq_zero fun d _ => by rw [h d, zero_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mul_homogeneousTerm_eq_homogeneousTerm_add (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l) (hdeg : ∀ i, D.v i ∈ G.pc (Pi.single i 1))
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (f : K) (e : Fin l →₀ ℤ) (a b : D.A)
    (h : algebraMap K K' f * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial D.v e * b = a) (d : Fin l →₀ ℤ) :
    algebraMap K K' f * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial D.v e * D.homogeneousTerm b d = D.homogeneousTerm a (e + d) := by
  have h1 : algebraMap K K' f * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) D.v D.hv
      (AddMonoidAlgebra.single e 1 * D.pre b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) D.v D.hv (D.pre a) := by
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval_single, D.hpre, D.hpre, ← h]
    simp only [OneMemClass.coe_one, map_one, one_mul]
    ring
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.mul_laurentEval_single_coeff_of_mul_laurentEval_eq G _ D.hv hdeg hK f _ _ h1 (e + d)
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at h2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.homogeneousTerm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.homogeneousTerm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval_single]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial_add D.hv] at h2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval_single] at h2 ⊢
  simp only [neg_add_cancel_left] at h2
  linear_combination h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_twistedEval_homogeneous_of_mem_localizationAt [FaithfulSMul k K'] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l) (hdeg : ∀ i, D.v i ∈ G.pc (Pi.single i 1))
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hinj : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) D.v D.hv))
    (f : K) (e : Fin l →₀ ℤ) {x : K'} (hx : x = algebraMap K K' f * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial D.v e) (γ γ' : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ)
    (hxγ : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker (D.twistedEval γ))) :
    ∃ (a' b' : D.A) (d : Fin l →₀ ℤ), x * b' = a' ∧ P.η ⟨b', D.subalgebra_le_support b'.2⟩ ≠ 0 ∧
      D.twistedEval γ' b' = P.η ⟨b', D.subalgebra_le_support b'.2⟩ * ((∏ i, γ' i ^ d i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) ∧
      D.twistedEval γ' a' = P.η ⟨a', D.subalgebra_le_support a'.2⟩ * ((∏ i, γ' i ^ (e + d) i : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) := by
  haveI := (hC P.ξ P.dist).2.1
  obtain ⟨a, b, hb, hxab⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt (RingHom.ker_isPrime (D.twistedEval γ))).1 hxγ
  have hb' : D.twistedEval γ b ≠ 0 := fun h => hb (RingHom.mem_ker.2 h)
  obtain ⟨d, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_eval_homogeneousTerm_ne_zero D γ b hb'
  have hb0 : (b : K') ≠ 0 := by
    intro h0
    apply hb'
    have : b = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hrel : algebraMap K K' f * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial D.v e * b = a := by
    rw [← hx, hxab, div_mul_cancel₀ _ hb0]
  refine ⟨⟨D.homogeneousTerm a (e + d), D.hterm a (e + d)⟩, ⟨D.homogeneousTerm b d, D.hterm b d⟩, d, ?_, hd,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_homogeneousTerm D hinj γ' b d, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_homogeneousTerm D hinj γ' a (e + d)⟩
  show x * D.homogeneousTerm b d = D.homogeneousTerm a (e + d)
  rw [hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mul_homogeneousTerm_eq_homogeneousTerm_add D G hdeg hK f e a b hrel d]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.support_eq_localizationAt_ker_twistedEval_one [FaithfulSMul k K'] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X) (hPX : P.R ∈ X)
    (hAX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.A ⊆ X) [IsLocalRing P.R] : P.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker (D.twistedEval 1)) := by
  haveI := (hC P.ξ P.dist).2.1
  have hq := RingHom.ker_isPrime (D.twistedEval 1)
  set R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker (D.twistedEval 1))
  have hR₀ : R₀ ∈ X := hAX ⟨_, hq, rfl⟩
  have hle : R₀ ≤ P.R := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact D.subalgebra_le_support hx
    · have hb' : P.η ⟨b, D.subalgebra_le_support b.2⟩ ≠ 0 := by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_one]; exact fun h => hb (RingHom.mem_ker.2 h)
      exact (not_not.1 (mt (P.ker ⟨b, D.subalgebra_le_support b.2⟩).2 hb')).2.2
  have hdom : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates P.R R₀ := by
    refine ⟨hle, fun x ⟨hxR, hxn⟩ => ⟨hle hxR, fun hU => ?_⟩⟩
    obtain ⟨a, b, hb, hxab⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hq).1 hxR
    have hb' : P.η ⟨b, D.subalgebra_le_support b.2⟩ ≠ 0 := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_one]; exact fun h => hb (RingHom.mem_ker.2 h)
    have hb0 : (b : K') ≠ 0 := by
      intro h0; apply hb'
      have : (⟨b, D.subalgebra_le_support b.2⟩ : P.R) = 0 := Subtype.ext h0
      rw [this, map_zero]
    have ha : a ∈ RingHom.ker (D.twistedEval 1) := by
      by_contra ha
      exact hxn (by rw [hxab]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isUnitIn_div_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hb) |>.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt ha))
    have hxη : P.η ⟨x, hle hxR⟩ * P.η ⟨b, D.subalgebra_le_support b.2⟩ = P.η ⟨a, D.subalgebra_le_support a.2⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext (by show x * b = a; rw [hxab, div_mul_cancel₀ _ hb0])
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_one D a, RingHom.mem_ker.1 ha] at hxη
    have hx0 : P.η ⟨x, hle hxR⟩ = 0 := by
      rcases mul_eq_zero.1 hxη with h | h
      · exact h
      · exact absurd h hb'
    exact (P.ker _).1 hx0 hU
  obtain ⟨W, hW, hWd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_valuationSubalgebra_dominates P.R
  exact (hX.2 _ hR₀ _ hPX W hW ⟨hdom.1.trans hWd.1, hdom.2.trans hWd.2⟩ hWd).symm
end
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.HomogeneousTermsSupplement
