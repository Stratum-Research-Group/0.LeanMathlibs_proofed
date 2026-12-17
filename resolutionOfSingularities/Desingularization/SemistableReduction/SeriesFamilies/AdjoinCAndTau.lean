import Desingularization.SemistableReduction.SeriesFamilies.AffineAwayFromUnitSection
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (p : LocalPresentation k K) (A A₀ : Subalgebra k K)

noncomputable def genSetCAndTau : Set (MvPowerSeries (Fin p.N) K) :=
  (C '' (A : Set K)) ∪ Set.range (X : Fin p.N → MvPowerSeries (Fin p.N) K) ∪ Set.range (invOnePlusMulX p.T) ∪
    (p.τ '' (A₀ : Set K))

noncomputable abbrev adjoinCAndTau : Subalgebra k (MvPowerSeries (Fin p.N) K) := Algebra.adjoin k (genSetCAndTau p A A₀)

theorem C_mem_adjoinCAndTau {a : K} (ha : a ∈ A) : C a ∈ adjoinCAndTau p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

theorem X_mem_adjoinCAndTau (i : Fin p.N) : X i ∈ adjoinCAndTau p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem invOnePlusMulX_mem_adjoinCAndTau (i : Fin p.N) : invOnePlusMulX p.T i ∈ adjoinCAndTau p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem expand_mem_adjoinCAndTau {a : K} (ha : a ∈ A₀) : p.τ a ∈ adjoinCAndTau p A A₀ :=
  Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

noncomputable def evalCAndTau : MvPolynomial (Fin p.N) A →+* adjoinCAndTau p A A₀ :=
  MvPolynomial.eval₂Hom (((C : K →+* MvPowerSeries (Fin p.N) K).comp A.val.toRingHom).codRestrict _
    (fun a => C_mem_adjoinCAndTau p A A₀ a.2)) (fun i => ⟨X i, X_mem_adjoinCAndTau p A A₀ i⟩)

theorem evalCAndTau_C (a : A) : (evalCAndTau p A A₀ (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K) :=
  congrArg Subtype.val (MvPolynomial.eval₂Hom_C _ _ a)

theorem evalCAndTau_X (i : Fin p.N) : (evalCAndTau p A A₀ (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i :=
  congrArg Subtype.val (MvPolynomial.eval₂Hom_X' _ _ i)

theorem evalCAndTau_algebraMap (c : k) : evalCAndTau p A A₀ (MvPolynomial.C (algebraMap k A c)) = algebraMap k _ c := by
  apply Subtype.ext
  rw [evalCAndTau_C]
  exact (MvPowerSeries.algebraMap_apply (σ := Fin p.N) (A := K) (r := c)).symm

noncomputable def invFactorsCAndTau : Set (adjoinCAndTau p A A₀) := Set.range fun i => (⟨invOnePlusMulX p.T i, invOnePlusMulX_mem_adjoinCAndTau p A A₀ i⟩ : adjoinCAndTau p A A₀)

noncomputable def tauToAdjoinCAndTau : A₀ →+* adjoinCAndTau p A A₀ :=
  (p.τ.toRingHom.comp A₀.val.toRingHom).codRestrict _ (fun a => expand_mem_adjoinCAndTau p A A₀ a.2)

theorem exists_evalCAndTau_mul_eq_one (hTA : p.T ∈ A) : ∀ w ∈ invFactorsCAndTau p A A₀, ∃ e, evalCAndTau p A A₀ e * w = 1 := by
  rintro _ ⟨i, rfl⟩
  refine ⟨1 + MvPolynomial.C ⟨p.T, hTA⟩ * MvPolynomial.X i, ?_⟩
  apply Subtype.ext
  rw [map_add, map_one, map_mul]
  push_cast
  rw [evalCAndTau_C, evalCAndTau_X]
  exact one_add_C_mul_X_mul_invOnePlusMulX p.T i

theorem mem_closure_range_evalCAndTau_union : ∀ b, b ∈ Subring.closure (Set.range (evalCAndTau p A A₀) ∪ invFactorsCAndTau p A A₀ ∪ Set.range (tauToAdjoinCAndTau p A A₀)) := by
  apply forall_mem_of_generators_mem
  · intro c
    rw [← evalCAndTau_algebraMap]
    exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
  · intro g hg
    rcases id hg with ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
    · have h1 : (⟨C a, Algebra.subset_adjoin hg⟩ : adjoinCAndTau p A A₀) = evalCAndTau p A A₀ (MvPolynomial.C ⟨a, ha⟩) :=
        Subtype.ext (evalCAndTau_C p A A₀ ⟨a, ha⟩).symm
      rw [h1]
      exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · have h1 : (⟨X i, Algebra.subset_adjoin hg⟩ : adjoinCAndTau p A A₀) = evalCAndTau p A A₀ (MvPolynomial.X i) :=
        Subtype.ext (evalCAndTau_X p A A₀ i).symm
      rw [h1]
      exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · exact Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)

variable {p A A₀}

theorem tauToAdjoinCAndTau_mem_closure_of_isMonomialGenerators (hA0A : A₀ ≤ A) (hTA : p.T ∈ A) {P : Subalgebra k K} (hPA : P ≤ A₀)
    (x : Fin p.N → K) (hT : TranslatesCoords p.τ x p.ε X p.T) (hx : ∀ i, p.ε i = true → x i ≠ 0)
    (S : Set K) (hPS : P = Algebra.adjoin k S) (hS : IsMonomialGenerators p x S) :
    ∀ p', tauToAdjoinCAndTau p A A₀ ((Subalgebra.inclusion hPA).toRingHom p') ∈
      Subring.closure (Set.range (evalCAndTau p A A₀) ∪ invFactorsCAndTau p A A₀) := by
  intro p'
  apply mem_closure_of_coe_mem_map_closure
  have key := expand_mem_of_C_mem p ((Subring.closure (Set.range (evalCAndTau p A A₀) ∪ invFactorsCAndTau p A A₀)).map
      ((adjoinCAndTau p A A₀).val : adjoinCAndTau p A A₀ →+* MvPowerSeries (Fin p.N) K)) (hPA.trans hA0A) hTA
    (fun a ha => by
      have h := coe_mem_map_closure_of_mem (Gs := Set.range (evalCAndTau p A A₀) ∪ invFactorsCAndTau p A A₀) (Or.inl ⟨MvPolynomial.C ⟨a, ha⟩, rfl⟩)
      rwa [evalCAndTau_C] at h)
    (fun i => by
      have h := coe_mem_map_closure_of_mem (Gs := Set.range (evalCAndTau p A A₀) ∪ invFactorsCAndTau p A A₀) (Or.inl ⟨MvPolynomial.X i, rfl⟩)
      rwa [evalCAndTau_X] at h)
    (fun i => coe_mem_map_closure_of_mem (Gs := Set.range (evalCAndTau p A A₀) ∪ invFactorsCAndTau p A A₀) (Or.inr ⟨i, rfl⟩))
    (fun c => by
      have h := coe_mem_map_closure_of_mem (Gs := Set.range (evalCAndTau p A A₀) ∪ invFactorsCAndTau p A A₀)
        (Or.inl ⟨MvPolynomial.C (algebraMap k A c), rfl⟩)
      rwa [evalCAndTau_algebraMap] at h)
    x hT hx S hPS hS (p' : K) p'.2
  exact key

end Desingularization.SemistableReduction.BallFamilies.CarrierOfBall
