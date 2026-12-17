import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallGeneratorsConstantRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {p : LocalPresentation vk K} {A A₀ : Subalgebra vk.integer K}

theorem isStructureMapThrough_polyToAdjoinConstTau (hA : CoeffSpanProperties vk) (hTA : p.T ∈ A) (hA0A : A₀ ≤ A) (hKeep : MapsCoeffsInto p.τ A) :
    IsStructureMapThrough (fun f => C f) A (adjoinGensConstTau p A A₀) (polyToAdjoinConstTau p A A₀) := by
  refine ⟨?_, polyToAdjoinConstTau_X p A A₀, polyToAdjoinConstTau_C p A A₀⟩
  have : adjoinGensConstTau p A A₀ ≤ coeffsIn A := by
    rw [Algebra.adjoin_le_iff]
    rintro g (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact C_mem_coeffsIn ha
    · exact X_mem_coeffsIn A i
    · exact invOnePlusMulX_mem_coeffsIn hA hTA i
    · exact hKeep a (hA0A ha)
  exact fun b hb => this hb

variable {P : Subalgebra vk.integer K} (hA0A : A₀ ≤ A) (hTA : p.T ∈ A) (hPA : P ≤ A₀)
  (x : Fin p.N → K) (hT : IsTranslationBy p.τ x p.ε X p.T) (hx : ∀ i, p.ε i = true → x i ≠ 0)
  (S : Set K) (hPS : P = Algebra.adjoin vk.integer S) (hS : IsMonomialGeneratingSet p x S)
include hA0A hTA x hT hx S hPS hS

theorem formallyUnramified_polyToAdjoinConstTau (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified) :
    (polyToAdjoinConstTau p A A₀).FormallyUnramified :=
  formallyUnramified_of_closure_eq_top _ _ (tauToAdjoinConstTau p A A₀) (invElemsConstTau p A A₀) hFU (exists_polyToAdjoinConstTau_mul_eq_one p A A₀ hTA)
    (tauToAdjoinConstTau_mem_closure_polyToAdjoinConstTau hA0A hTA hPA x hT hx S hPS hS) (forall_mem_closure_polyToAdjoinConstTau p A A₀)

theorem finiteType_polyToAdjoinConstTau (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType) :
    (polyToAdjoinConstTau p A A₀).FiniteType :=
  finiteType_of_closure_eq_top _ _ (tauToAdjoinConstTau p A A₀) (invElemsConstTau p A A₀) hFT (Set.finite_range _)
    (tauToAdjoinConstTau_mem_closure_polyToAdjoinConstTau hA0A hTA hPA x hT hx S hPS hS) (forall_mem_closure_polyToAdjoinConstTau p A A₀)

theorem isAffineAwayFromSeries_polyToAdjoinConstTau (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified)
    (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType) :
    IsAffineAwayFromSeries p.T A (adjoinGensConstTau p A A₀) (polyToAdjoinConstTau p A A₀) := by
  have hC : ∀ a ∈ A₀, C a ∈ adjoinGensConstTau p A A₀ := fun a ha => C_mem_adjoinGensConstTau p A A₀ (hA0A ha)
  have hCT : C p.T ∈ adjoinGensConstTau p A A₀ := C_mem_adjoinGensConstTau p A A₀ hTA
  obtain ⟨h, hh1, hh⟩ := exists_constantCoeff_eq_one_expansion_sub_C_mem p (adjoinGensConstTau p A A₀) hPA hFU hFT hC (fun a ha => expansion_mem_adjoinGensConstTau p A A₀ ha) hCT
    (exists_expansion_sub_C_eq_C_radius_mul p _ hPA hC (fun a ha => expansion_mem_adjoinGensConstTau p A A₀ ha) (X_mem_adjoinGensConstTau p A A₀) (invOnePlusMulX_mem_adjoinGensConstTau p A A₀) hCT x hT hx S hPS hS)
  refine isAffineAwayFromSeries_of_gens p.T A (gensConstTau p A A₀) (polyToAdjoinConstTau p A A₀) (fun c => ⟨_, polyToAdjoinConstTau_algebraMap p A A₀ c⟩) h hh1 ?_
  intro q hq hhq hTq g hg
  rcases id hg with ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
  · refine ⟨MvPolynomial.C ⟨a, ha⟩, ?_⟩
    have : polyToAdjoinConstTau p A A₀ (MvPolynomial.C ⟨a, ha⟩) = ⟨C a, Algebra.subset_adjoin hg⟩ :=
      Subtype.ext (polyToAdjoinConstTau_C p A A₀ ⟨a, ha⟩)
    rw [this, sub_self]; exact q.zero_mem
  · refine ⟨MvPolynomial.X i, ?_⟩
    have : polyToAdjoinConstTau p A A₀ (MvPolynomial.X i) = ⟨X i, Algebra.subset_adjoin hg⟩ :=
      Subtype.ext (polyToAdjoinConstTau_X p A A₀ i)
    rw [this, sub_self]; exact q.zero_mem
  · refine ⟨1, ?_⟩
    have : (⟨invOnePlusMulX p.T i, Algebra.subset_adjoin hg⟩ : adjoinGensConstTau p A A₀) - polyToAdjoinConstTau p A A₀ 1 =
        ⟨C p.T, hCT⟩ * ⟨-(X i * invOnePlusMulX p.T i), (adjoinGensConstTau p A A₀).neg_mem
          ((adjoinGensConstTau p A A₀).mul_mem (X_mem_adjoinGensConstTau p A A₀ i) (invOnePlusMulX_mem_adjoinGensConstTau p A A₀ i))⟩ := by
      apply Subtype.ext; rw [map_one]; push_cast; exact invOnePlusMulX_sub_one p.T i
    rw [this]; exact q.mul_mem_right _ (hTq _ rfl)
  · refine ⟨MvPolynomial.C ⟨a, hA0A ha⟩, ?_⟩
    have : polyToAdjoinConstTau p A A₀ (MvPolynomial.C ⟨a, hA0A ha⟩) = ⟨C a, hC a ha⟩ := Subtype.ext (polyToAdjoinConstTau_C p A A₀ _)
    rw [this]; exact hh q hq hhq hTq a ha

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
