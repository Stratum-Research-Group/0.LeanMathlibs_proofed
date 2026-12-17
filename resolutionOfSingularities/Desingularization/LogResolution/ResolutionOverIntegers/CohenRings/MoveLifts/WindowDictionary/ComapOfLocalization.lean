import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousComponentNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitFace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LiftedUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh]

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct in
theorem comapBase_localizationAt_mem_spec (A : Subalgebra Λ K) {n : ℕ} (z : Fin n → Kh) (hz : AlgebraicIndependent K z)
    {B : Subalgebra Λ Kh} {Q : Ideal B} (hQ : Q.IsPrime) (hAdjoinLe : adjoinCoords A z ≤ B)
    (hrep : ∀ f ∈ localizationAt B Q, ∃ mb mc : MvPolynomial (Fin n) A, mvPolynomialEvalCoords A z mb = f * mvPolynomialEvalCoords A z mc ∧
      IsUnitIn (localizationAt B Q) (mvPolynomialEvalCoords A z mc)) :
    (comapBase (localizationAt B Q) : Subalgebra Λ K) ∈ spec A := by
  classical
  have hAL : ∀ a : A, algebraMap K Kh (a : K) ∈ adjoinCoords A z := fun a =>
    Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.mpr ⟨a, a.2, rfl⟩))
  have hzB : ∀ i, z i ∈ B := fun i => hAdjoinLe (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  let g : A →+* B :=
    { toFun := fun a => ⟨algebraMap K Kh a, hAdjoinLe (hAL a)⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let q : Ideal A := Q.comap g
  have hq : q.IsPrime := Ideal.comap_isPrime g Q
  refine ⟨q, hq, ?_⟩
  ext x
  rw [mem_downK]
  constructor
  · intro hx
    obtain ⟨mb, mc, he, hU⟩ := hrep _ hx
    have hcB : mvPolynomialEvalCoords A z mc ∈ B := hAdjoinLe (mvPolynomialEvalCoords_mem_adjoinCoords A z mc)
    have hnQ : (⟨mvPolynomialEvalCoords A z mc, hcB⟩ : B) ∉ Q := (ToricChart.UnitFace.isUnitIn_localizationAt_iff hQ ⟨_, hcB⟩).1 hU
    have hex : ∃ d, mc.coeff d ∉ q := by
      by_contra hall
      push Not at hall
      apply hnQ
      have e : (⟨mvPolynomialEvalCoords A z mc, hcB⟩ : B) = ∑ d ∈ mc.support, g (mc.coeff d) *
          ∏ i ∈ d.support, (⟨z i, hzB i⟩ : B) ^ d i := by
        apply Subtype.ext
        simp only [mvPolynomialEvalCoords, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
        push_cast
        rfl
      rw [e]
      exact Ideal.sum_mem _ fun d _ => Ideal.mul_mem_right _ _ (hall d)
    obtain ⟨d, hd⟩ := hex
    have hc0 : ((mc.coeff d : A) : K) ≠ 0 := fun h0 => hd (by
      have : mc.coeff d = 0 := Subtype.ext h0
      rw [this]; exact q.zero_mem)
    have hK : MvPolynomial.map A.val.toRingHom mb = MvPolynomial.C x * MvPolynomial.map A.val.toRingHom mc := by
      apply hz
      rw [map_mul, MvPolynomial.aeval_C, ← mvPolynomialEvalCoords_eq_aeval A z mb, ← mvPolynomialEvalCoords_eq_aeval A z mc]
      exact he
    have hcoef := congrArg (MvPolynomial.coeff d) hK
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hcoef
    have hcoef' : ((mb.coeff d : A) : K) = x * ((mc.coeff d : A) : K) := hcoef
    exact (NormalizedBlowupLocalization.mem_localizationAt_iff hq).2 ⟨mb.coeff d, mc.coeff d, hd, by
      rw [hcoef', mul_div_assoc, div_self hc0, mul_one]⟩
  · intro hx
    obtain ⟨a, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hq).1 hx
    have h1 : algebraMap K Kh (a : K) ∈ localizationAt B Q := le_localizationAt B Q (hAdjoinLe (hAL a))
    have h2 : (algebraMap K Kh (b : K))⁻¹ ∈ localizationAt B Q := ((ToricChart.UnitFace.isUnitIn_localizationAt_iff hQ (g b)).2 hb).2.2
    rw [map_div₀, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ h1 h2

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
