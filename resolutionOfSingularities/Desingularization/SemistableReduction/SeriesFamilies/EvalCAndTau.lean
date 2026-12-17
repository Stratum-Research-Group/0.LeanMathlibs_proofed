import Desingularization.SemistableReduction.SeriesFamilies.AdjoinCAndTau
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : LocalPresentation k K} {A A₀ : Subalgebra k K}

theorem evalCAndTau_isStructureMapVia (hA : CoeffSpanProperties k) (hTA : p.T ∈ A) (hA0A : A₀ ≤ A) (hKeep : PreservesCoeffs p.τ A) :
    IsStructureMapVia (fun f => C f) A (adjoinCAndTau p A A₀) (evalCAndTau p A A₀) := by
  refine ⟨?_, evalCAndTau_X p A A₀, evalCAndTau_C p A A₀⟩
  have hle : adjoinCAndTau p A A₀ ≤ coeffSubalgebra A := by
    rw [Algebra.adjoin_le_iff]
    rintro g (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact C_mem_coeffSubalgebra ha
    · exact X_mem_coeffSubalgebra A i
    · exact invOnePlusMulX_mem_coeffSubalgebra hA hTA i
    · exact hKeep a (hA0A ha)
  exact fun b hb => hle hb

variable {P : Subalgebra k K} (hA0A : A₀ ≤ A) (hTA : p.T ∈ A) (hPA : P ≤ A₀)
  (x : Fin p.N → K) (hT : TranslatesCoords p.τ x p.ε X p.T) (hx : ∀ i, p.ε i = true → x i ≠ 0)
  (S : Set K) (hPS : P = Algebra.adjoin k S) (hS : IsMonomialGenerators p x S)
include hA0A hTA x hT hx S hPS hS

theorem evalCAndTau_formallyUnramified (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified) :
    (evalCAndTau p A A₀).FormallyUnramified :=
  formallyUnramified_of_closure_eq_top _ _ (tauToAdjoinCAndTau p A A₀) (invFactorsCAndTau p A A₀) hFU (exists_evalCAndTau_mul_eq_one p A A₀ hTA)
    (tauToAdjoinCAndTau_mem_closure_of_isMonomialGenerators hA0A hTA hPA x hT hx S hPS hS) (mem_closure_range_evalCAndTau_union p A A₀)

theorem evalCAndTau_finiteType (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType) :
    (evalCAndTau p A A₀).FiniteType :=
  finiteType_of_closure_eq_top _ _ (tauToAdjoinCAndTau p A A₀) (invFactorsCAndTau p A A₀) hFT (Set.finite_range _)
    (tauToAdjoinCAndTau_mem_closure_of_isMonomialGenerators hA0A hTA hPA x hT hx S hPS hS) (mem_closure_range_evalCAndTau_union p A A₀)

theorem evalCAndTau_affineAwayFromUnitSection (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified)
    (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType) :
    AffineAwayFromUnitSection p.T A (adjoinCAndTau p A A₀) (evalCAndTau p A A₀) := by
  have hC : ∀ a ∈ A₀, C a ∈ adjoinCAndTau p A A₀ := fun a ha => C_mem_adjoinCAndTau p A A₀ (hA0A ha)
  have hCT : C p.T ∈ adjoinCAndTau p A A₀ := C_mem_adjoinCAndTau p A A₀ hTA
  obtain ⟨h, hh1, hh⟩ := exists_constantCoeff_eq_one_expand_sub_C_mem_prime p (adjoinCAndTau p A A₀) hPA hFU hFT hC (fun a ha => expand_mem_adjoinCAndTau p A A₀ ha) hCT
    (exists_expand_sub_C_eq_C_mul p _ hPA hC (fun a ha => expand_mem_adjoinCAndTau p A A₀ ha) (X_mem_adjoinCAndTau p A A₀) (invOnePlusMulX_mem_adjoinCAndTau p A A₀) hCT x hT hx S hPS hS)
  refine affineAwayFromUnitSection_adjoin_of_generators p.T A (genSetCAndTau p A A₀) (evalCAndTau p A A₀) (fun c => ⟨_, evalCAndTau_algebraMap p A A₀ c⟩) h hh1 ?_
  intro q hq hhq hTq g hg
  rcases id hg with ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
  · refine ⟨MvPolynomial.C ⟨a, ha⟩, ?_⟩
    have e : evalCAndTau p A A₀ (MvPolynomial.C ⟨a, ha⟩) = ⟨C a, Algebra.subset_adjoin hg⟩ :=
      Subtype.ext (evalCAndTau_C p A A₀ ⟨a, ha⟩)
    rw [e, sub_self]; exact q.zero_mem
  · refine ⟨MvPolynomial.X i, ?_⟩
    have e : evalCAndTau p A A₀ (MvPolynomial.X i) = ⟨X i, Algebra.subset_adjoin hg⟩ :=
      Subtype.ext (evalCAndTau_X p A A₀ i)
    rw [e, sub_self]; exact q.zero_mem
  · refine ⟨1, ?_⟩
    have e : (⟨invOnePlusMulX p.T i, Algebra.subset_adjoin hg⟩ : adjoinCAndTau p A A₀) - evalCAndTau p A A₀ 1 =
        ⟨C p.T, hCT⟩ * ⟨-(X i * invOnePlusMulX p.T i), (adjoinCAndTau p A A₀).neg_mem
          ((adjoinCAndTau p A A₀).mul_mem (X_mem_adjoinCAndTau p A A₀ i) (invOnePlusMulX_mem_adjoinCAndTau p A A₀ i))⟩ := by
      apply Subtype.ext; rw [map_one]; push_cast; exact invOnePlusMulX_sub_one p.T i
    rw [e]; exact q.mul_mem_right _ (hTq _ rfl)
  · refine ⟨MvPolynomial.C ⟨a, hA0A ha⟩, ?_⟩
    have e : evalCAndTau p A A₀ (MvPolynomial.C ⟨a, hA0A ha⟩) = ⟨C a, hC a ha⟩ :=
      Subtype.ext (evalCAndTau_C p A A₀ _)
    rw [e]; exact hh q hq hhq hTq a ha

end Desingularization.SemistableReduction.BallFamilies.CarrierOfBall
