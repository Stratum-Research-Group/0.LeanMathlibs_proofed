import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AffineAwayFromSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (p : LocalPresentation vk K) (A A₀ : Subalgebra vk.integer K)

noncomputable def gensConstTau : Set (MvPowerSeries (Fin p.N) K) :=
  (C '' (A : Set K)) ∪ Set.range (X : Fin p.N → MvPowerSeries (Fin p.N) K) ∪ Set.range (invOnePlusMulX p.T) ∪
    (p.τ '' (A₀ : Set K))

noncomputable abbrev adjoinGensConstTau : Subalgebra vk.integer (MvPowerSeries (Fin p.N) K) := Algebra.adjoin vk.integer (gensConstTau p A A₀)

theorem C_mem_adjoinGensConstTau {a : K} (ha : a ∈ A) : C a ∈ adjoinGensConstTau p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

theorem X_mem_adjoinGensConstTau (i : Fin p.N) : X i ∈ adjoinGensConstTau p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem invOnePlusMulX_mem_adjoinGensConstTau (i : Fin p.N) : invOnePlusMulX p.T i ∈ adjoinGensConstTau p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem expansion_mem_adjoinGensConstTau {a : K} (ha : a ∈ A₀) : p.τ a ∈ adjoinGensConstTau p A A₀ :=
  Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

noncomputable def polyToAdjoinConstTau : MvPolynomial (Fin p.N) A →+* adjoinGensConstTau p A A₀ :=
  MvPolynomial.eval₂Hom (((C : K →+* MvPowerSeries (Fin p.N) K).comp A.val.toRingHom).codRestrict _
    (fun a => C_mem_adjoinGensConstTau p A A₀ a.2)) (fun i => ⟨X i, X_mem_adjoinGensConstTau p A A₀ i⟩)

theorem polyToAdjoinConstTau_C (a : A) : (polyToAdjoinConstTau p A A₀ (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K) :=
  congrArg Subtype.val (MvPolynomial.eval₂Hom_C _ _ a)

theorem polyToAdjoinConstTau_X (i : Fin p.N) : (polyToAdjoinConstTau p A A₀ (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i :=
  congrArg Subtype.val (MvPolynomial.eval₂Hom_X' _ _ i)

theorem polyToAdjoinConstTau_algebraMap (c : vk.integer) : polyToAdjoinConstTau p A A₀ (MvPolynomial.C (algebraMap vk.integer A c)) = algebraMap vk.integer _ c := by
  apply Subtype.ext
  rw [polyToAdjoinConstTau_C]
  exact (MvPowerSeries.algebraMap_apply (σ := Fin p.N) (A := K) (r := c)).symm

noncomputable def invElemsConstTau : Set (adjoinGensConstTau p A A₀) := Set.range fun i => (⟨invOnePlusMulX p.T i, invOnePlusMulX_mem_adjoinGensConstTau p A A₀ i⟩ : adjoinGensConstTau p A A₀)

noncomputable def tauToAdjoinConstTau : A₀ →+* adjoinGensConstTau p A A₀ :=
  (p.τ.toRingHom.comp A₀.val.toRingHom).codRestrict _ (fun a => expansion_mem_adjoinGensConstTau p A A₀ a.2)

theorem exists_polyToAdjoinConstTau_mul_eq_one (hTA : p.T ∈ A) : ∀ w ∈ invElemsConstTau p A A₀, ∃ e, polyToAdjoinConstTau p A A₀ e * w = 1 := by
  rintro _ ⟨i, rfl⟩
  refine ⟨1 + MvPolynomial.C ⟨p.T, hTA⟩ * MvPolynomial.X i, ?_⟩
  apply Subtype.ext
  rw [RingHom.map_add, map_one, map_mul]
  push_cast
  rw [polyToAdjoinConstTau_C, polyToAdjoinConstTau_X]
  exact one_add_C_mul_X_mul_invOnePlusMulX p.T i

theorem forall_mem_closure_polyToAdjoinConstTau : ∀ b, b ∈ Subring.closure (Set.range (polyToAdjoinConstTau p A A₀) ∪ invElemsConstTau p A A₀ ∪ Set.range (tauToAdjoinConstTau p A A₀)) := by
  apply forall_mem_of_algebraMap_mem_of_gen_mem
  · intro c
    rw [← polyToAdjoinConstTau_algebraMap]
    exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
  · intro g hg
    rcases id hg with ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
    · have : (⟨C a, Algebra.subset_adjoin hg⟩ : adjoinGensConstTau p A A₀) = polyToAdjoinConstTau p A A₀ (MvPolynomial.C ⟨a, ha⟩) :=
        Subtype.ext (polyToAdjoinConstTau_C p A A₀ ⟨a, ha⟩).symm
      rw [this]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · have : (⟨X i, Algebra.subset_adjoin hg⟩ : adjoinGensConstTau p A A₀) = polyToAdjoinConstTau p A A₀ (MvPolynomial.X i) :=
        Subtype.ext (polyToAdjoinConstTau_X p A A₀ i).symm
      rw [this]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · exact Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)

variable {p A A₀}

theorem tauToAdjoinConstTau_mem_closure_polyToAdjoinConstTau (hA0A : A₀ ≤ A) (hTA : p.T ∈ A) {P : Subalgebra vk.integer K} (hPA : P ≤ A₀)
    (x : Fin p.N → K) (hT : IsTranslationBy p.τ x p.ε X p.T) (hx : ∀ i, p.ε i = true → x i ≠ 0)
    (S : Set K) (hPS : P = Algebra.adjoin vk.integer S) (hS : IsMonomialGeneratingSet p x S) :
    ∀ p', tauToAdjoinConstTau p A A₀ ((Subalgebra.inclusion hPA).toRingHom p') ∈
      Subring.closure (Set.range (polyToAdjoinConstTau p A A₀) ∪ invElemsConstTau p A A₀) := by
  intro p'
  apply mem_closure_of_val_mem_map
  have key := expansion_mem_of_forall_C_mem p ((Subring.closure (Set.range (polyToAdjoinConstTau p A A₀) ∪ invElemsConstTau p A A₀)).map
      ((adjoinGensConstTau p A A₀).val : adjoinGensConstTau p A A₀ →+* MvPowerSeries (Fin p.N) K)) (hPA.trans hA0A) hTA
    (fun a ha => by
      have := val_mem_map_closure_of_mem (Gs := Set.range (polyToAdjoinConstTau p A A₀) ∪ invElemsConstTau p A A₀) (Or.inl ⟨MvPolynomial.C ⟨a, ha⟩, rfl⟩)
      rwa [polyToAdjoinConstTau_C] at this)
    (fun i => by
      have := val_mem_map_closure_of_mem (Gs := Set.range (polyToAdjoinConstTau p A A₀) ∪ invElemsConstTau p A A₀) (Or.inl ⟨MvPolynomial.X i, rfl⟩)
      rwa [polyToAdjoinConstTau_X] at this)
    (fun i => val_mem_map_closure_of_mem (Gs := Set.range (polyToAdjoinConstTau p A A₀) ∪ invElemsConstTau p A A₀) (Or.inr ⟨i, rfl⟩))
    (fun c => by
      have := val_mem_map_closure_of_mem (Gs := Set.range (polyToAdjoinConstTau p A A₀) ∪ invElemsConstTau p A A₀)
        (Or.inl ⟨MvPolynomial.C (algebraMap vk.integer A c), rfl⟩)
      rwa [polyToAdjoinConstTau_algebraMap] at this)
    x hT hx S hPS hS (p' : K) p'.2
  exact key

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
