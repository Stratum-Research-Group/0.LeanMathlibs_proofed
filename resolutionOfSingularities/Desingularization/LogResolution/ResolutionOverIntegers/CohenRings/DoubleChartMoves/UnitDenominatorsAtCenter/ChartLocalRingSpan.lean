import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartBasisConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartLocalRing

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (Q : Ideal A) : A ≤ localizationAt A Q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isLocalization_localizationAt (A : Subalgebra k K) (Q : Ideal A) [hQ : Q.IsPrime] :
    @IsLocalization A _ Q.primeCompl (localizationAt A Q) _ (Subalgebra.inclusion (le_localizationAt A Q)).toRingHom.toAlgebra := by
  let _ : Algebra A (localizationAt A Q) := (Subalgebra.inclusion (le_localizationAt A Q)).toRingHom.toAlgebra
  have ne0 : ∀ b : A, b ∉ Q → (b : K) ≠ 0 := fun b hb h =>
    hb (by rw [show b = 0 from Subtype.ext h]; exact Q.zero_mem)
  have one : (1 : A) ∉ Q := (Ideal.ne_top_iff_one Q).1 hQ.ne_top
  refine ⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩
  · have hinv : ((y : A) : K)⁻¹ ∈ localizationAt A Q := Algebra.subset_adjoin (Or.inr ⟨y, y.2, rfl⟩)
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ (ne0 _ y.2)))
  · have key : ∀ x (hx : x ∈ localizationAt A Q), ∃ a b : A, b ∉ Q ∧ x * b = a := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | ⟨b, hb, rfl⟩
        · exact ⟨⟨x, hx⟩, 1, one, by simp⟩
        · exact ⟨1, b, hb, by simp [inv_mul_cancel₀ (ne0 b hb)]⟩
      | algebraMap r => exact ⟨algebraMap k A r, 1, one, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, b, hb, e⟩ := hx
        obtain ⟨c, d, hd, e'⟩ := hy
        refine ⟨a * d + c * b, b * d, fun h => (hQ.mem_or_mem h).elim hb hd, ?_⟩
        push_cast; rw [← e, ← e']; ring
      | mul x y _ _ hx hy =>
        obtain ⟨a, b, hb, e⟩ := hx
        obtain ⟨c, d, hd, e'⟩ := hy
        refine ⟨a * c, b * d, fun h => (hQ.mem_or_mem h).elim hb hd, ?_⟩
        push_cast; rw [← e, ← e']; ring
    obtain ⟨a, b, hb, e⟩ := key z z.2
    exact ⟨(a, ⟨b, hb⟩), Subtype.ext e⟩
  · have : (a : K) = b := congrArg (fun x : localizationAt A Q => (x : K)) e
    simp [Subtype.ext this]

theorem essFiniteType_localizationAt (A : Subalgebra k K) (hA : A.FG) (Q : Ideal A) [Q.IsPrime] :
    Algebra.EssFiniteType k (localizationAt A Q) := by
  let _ : Algebra A (localizationAt A Q) := (Subalgebra.inclusion (le_localizationAt A Q)).toRingHom.toAlgebra
  have : IsScalarTower k A (localizationAt A Q) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsLocalization Q.primeCompl (localizationAt A Q) := isLocalization_localizationAt A Q
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  have : Algebra.EssFiniteType A (localizationAt A Q) := Algebra.EssFiniteType.of_isLocalization _ Q.primeCompl
  exact Algebra.EssFiniteType.comp k A _

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem memSpanOfPointsOnChartLocalRing_of_identityPrinciple (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (kb : Type u) [Field kb] [CharP kb p]
    (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.IdentityPrincipleOnDVRLikePoints.{u, u} Vp kb) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension.MemSpanOfPointsOnChartLocalRing Vp kb := by
  intro KY _ _ A R hA hRs ι _ x α hx c hc
  obtain ⟨P, hP, rfl⟩ := hRs
  have : Algebra.EssFiniteType kb (localizationAt A P) := essFiniteType_localizationAt A hA.1 P
  have hne : (∏ i, x i ^ α i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((hx i).elim Prime.ne_zero IsUnit.ne_zero)
  exact hR hS (localizationAt A P) x α hx hne c hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartLocalRing
