import Desingularization.SemistableReduction.SeriesFamilies.AffineAwayFromUnitSection
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (p : LocalPresentation k K) (A A₀ : Subalgebra k K)

noncomputable def genSetTauAndC : Set (MvPowerSeries (Fin p.N) K) :=
  (p.τ '' (A : Set K)) ∪ Set.range (X : Fin p.N → MvPowerSeries (Fin p.N) K) ∪ Set.range (invOnePlusMulX p.T) ∪
    (C '' (A₀ : Set K))

noncomputable abbrev adjoinTauAndC : Subalgebra k (MvPowerSeries (Fin p.N) K) := Algebra.adjoin k (genSetTauAndC p A A₀)

theorem expand_mem_adjoinTauAndC {a : K} (ha : a ∈ A) : p.τ a ∈ adjoinTauAndC p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

theorem X_mem_adjoinTauAndC (i : Fin p.N) : X i ∈ adjoinTauAndC p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem invOnePlusMulX_mem_adjoinTauAndC (i : Fin p.N) : invOnePlusMulX p.T i ∈ adjoinTauAndC p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem C_mem_adjoinTauAndC {a : K} (ha : a ∈ A₀) : C a ∈ adjoinTauAndC p A A₀ :=
  Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

noncomputable def evalTauAndC : MvPolynomial (Fin p.N) A →+* adjoinTauAndC p A A₀ :=
  MvPolynomial.eval₂Hom ((p.τ.toRingHom.comp A.val.toRingHom).codRestrict _
    (fun a => expand_mem_adjoinTauAndC p A A₀ a.2)) (fun i => ⟨X i, X_mem_adjoinTauAndC p A A₀ i⟩)

theorem evalTauAndC_C (a : A) : (evalTauAndC p A A₀ (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ (a : K) :=
  congrArg Subtype.val (MvPolynomial.eval₂Hom_C _ _ a)

theorem evalTauAndC_X (i : Fin p.N) : (evalTauAndC p A A₀ (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i :=
  congrArg Subtype.val (MvPolynomial.eval₂Hom_X' _ _ i)

theorem evalTauAndC_algebraMap (c : k) : evalTauAndC p A A₀ (MvPolynomial.C (algebraMap k A c)) = algebraMap k _ c := by
  apply Subtype.ext
  rw [evalTauAndC_C]
  exact p.τ.commutes c

noncomputable def invFactorsTauAndC : Set (adjoinTauAndC p A A₀) := Set.range fun i => (⟨invOnePlusMulX p.T i, invOnePlusMulX_mem_adjoinTauAndC p A A₀ i⟩ : adjoinTauAndC p A A₀)

noncomputable def constToAdjoinTauAndC : A₀ →+* adjoinTauAndC p A A₀ :=
  ((C : K →+* MvPowerSeries (Fin p.N) K).comp A₀.val.toRingHom).codRestrict _ (fun a => C_mem_adjoinTauAndC p A A₀ a.2)

theorem exists_evalTauAndC_mul_eq_one (hTA : p.T ∈ A) : ∀ w ∈ invFactorsTauAndC p A A₀, ∃ e, evalTauAndC p A A₀ e * w = 1 := by
  rintro _ ⟨i, rfl⟩
  refine ⟨1 + MvPolynomial.C ⟨p.T, hTA⟩ * MvPolynomial.X i, ?_⟩
  apply Subtype.ext
  rw [map_add, map_one, map_mul]
  push_cast
  rw [evalTauAndC_C, evalTauAndC_X]
  show (1 + p.τ p.T * X i) * invOnePlusMulX p.T i = 1
  rw [p.expand_radius]
  exact one_add_C_mul_X_mul_invOnePlusMulX p.T i

theorem mem_closure_range_evalTauAndC_union : ∀ b, b ∈ Subring.closure (Set.range (evalTauAndC p A A₀) ∪ invFactorsTauAndC p A A₀ ∪ Set.range (constToAdjoinTauAndC p A A₀)) := by
  apply forall_mem_of_generators_mem
  · intro c
    rw [← evalTauAndC_algebraMap]
    exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
  · intro g hg
    rcases id hg with ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
    · have : (⟨p.τ a, Algebra.subset_adjoin hg⟩ : adjoinTauAndC p A A₀) = evalTauAndC p A A₀ (MvPolynomial.C ⟨a, ha⟩) :=
        Subtype.ext (evalTauAndC_C p A A₀ ⟨a, ha⟩).symm
      rw [this]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · have : (⟨X i, Algebra.subset_adjoin hg⟩ : adjoinTauAndC p A A₀) = evalTauAndC p A A₀ (MvPolynomial.X i) :=
        Subtype.ext (evalTauAndC_X p A A₀ i).symm
      rw [this]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · exact Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)

variable {p A A₀}

theorem evalTauAndC_isStructureMapVia (hA : CoeffSpanProperties k) (hTA : p.T ∈ A) (hA0A : A₀ ≤ A) (hKeep : PreservesCoeffs p.τ A) :
    IsStructureMapVia p.τ A (adjoinTauAndC p A A₀) (evalTauAndC p A A₀) := by
  refine ⟨?_, evalTauAndC_X p A A₀, evalTauAndC_C p A A₀⟩
  have : adjoinTauAndC p A A₀ ≤ coeffSubalgebra A := by
    rw [Algebra.adjoin_le_iff]
    rintro g (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact hKeep a ha
    · exact X_mem_coeffSubalgebra A i
    · exact invOnePlusMulX_mem_coeffSubalgebra hA hTA i
    · exact C_mem_coeffSubalgebra (hA0A ha)
  exact fun b hb => this hb

variable {P : Subalgebra k K} (hA0A : A₀ ≤ A) (hTA : p.T ∈ A) (hPA : P ≤ A₀)
  (x : Fin p.N → K) (hT : TranslatesCoords p.τ x p.ε X p.T) (hx : ∀ i, p.ε i = true → x i ≠ 0)
  (S : Set K) (hPS : P = Algebra.adjoin k S) (hS : IsMonomialGenerators p x S)
include hA0A hTA x hT hx S hPS hS

theorem constToAdjoinTauAndC_mem_closure : ∀ p', constToAdjoinTauAndC p A A₀ ((Subalgebra.inclusion hPA).toRingHom p') ∈
      Subring.closure (Set.range (evalTauAndC p A A₀) ∪ invFactorsTauAndC p A A₀) := by
  intro p'
  apply mem_closure_of_coe_mem_map_closure
  have key := C_mem_of_expand_mem p ((Subring.closure (Set.range (evalTauAndC p A A₀) ∪ invFactorsTauAndC p A A₀)).map
      ((adjoinTauAndC p A A₀).val : adjoinTauAndC p A A₀ →+* MvPowerSeries (Fin p.N) K)) (hPA.trans hA0A) hTA
    (fun a ha => by
      have := coe_mem_map_closure_of_mem (Gs := Set.range (evalTauAndC p A A₀) ∪ invFactorsTauAndC p A A₀) (Or.inl ⟨MvPolynomial.C ⟨a, ha⟩, rfl⟩)
      rwa [evalTauAndC_C] at this)
    (fun i => by
      have := coe_mem_map_closure_of_mem (Gs := Set.range (evalTauAndC p A A₀) ∪ invFactorsTauAndC p A A₀) (Or.inl ⟨MvPolynomial.X i, rfl⟩)
      rwa [evalTauAndC_X] at this)
    (fun i => coe_mem_map_closure_of_mem (Gs := Set.range (evalTauAndC p A A₀) ∪ invFactorsTauAndC p A A₀) (Or.inr ⟨i, rfl⟩))
    (fun c => by
      have := coe_mem_map_closure_of_mem (Gs := Set.range (evalTauAndC p A A₀) ∪ invFactorsTauAndC p A A₀)
        (Or.inl ⟨MvPolynomial.C (algebraMap k A c), rfl⟩)
      rwa [evalTauAndC_algebraMap] at this)
    x hT hx S hPS hS (p' : K) p'.2
  exact key

theorem evalTauAndC_formallyUnramified (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified) :
    (evalTauAndC p A A₀).FormallyUnramified :=
  formallyUnramified_of_closure_eq_top _ _ (constToAdjoinTauAndC p A A₀) (invFactorsTauAndC p A A₀) hFU (exists_evalTauAndC_mul_eq_one p A A₀ hTA)
    (constToAdjoinTauAndC_mem_closure hA0A hTA hPA x hT hx S hPS hS) (mem_closure_range_evalTauAndC_union p A A₀)

theorem evalTauAndC_finiteType (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType) :
    (evalTauAndC p A A₀).FiniteType :=
  finiteType_of_closure_eq_top _ _ (constToAdjoinTauAndC p A A₀) (invFactorsTauAndC p A A₀) hFT (Set.finite_range _)
    (constToAdjoinTauAndC_mem_closure hA0A hTA hPA x hT hx S hPS hS) (mem_closure_range_evalTauAndC_union p A A₀)

theorem evalTauAndC_affineAwayFromUnitSection (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified)
    (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType) :
    AffineAwayFromUnitSection p.T A (adjoinTauAndC p A A₀) (evalTauAndC p A A₀) := by
  have hτ : ∀ a ∈ A₀, p.τ a ∈ adjoinTauAndC p A A₀ := fun a ha => expand_mem_adjoinTauAndC p A A₀ (hA0A ha)
  have hC : ∀ a ∈ A₀, C a ∈ adjoinTauAndC p A A₀ := fun a ha => C_mem_adjoinTauAndC p A A₀ ha
  have hCT : C p.T ∈ adjoinTauAndC p A A₀ := by rw [← p.expand_radius]; exact expand_mem_adjoinTauAndC p A A₀ hTA
  obtain ⟨h, hh1, hh⟩ := exists_constantCoeff_eq_one_expand_sub_C_mem_prime p (adjoinTauAndC p A A₀) hPA hFU hFT hC hτ hCT
    (exists_expand_sub_C_eq_C_mul p _ hPA hC hτ (X_mem_adjoinTauAndC p A A₀) (invOnePlusMulX_mem_adjoinTauAndC p A A₀) hCT x hT hx S hPS hS)
  refine affineAwayFromUnitSection_adjoin_of_generators p.T A (genSetTauAndC p A A₀) (evalTauAndC p A A₀) (fun c => ⟨_, evalTauAndC_algebraMap p A A₀ c⟩) h hh1 ?_
  intro q hq hhq hTq g hg
  rcases id hg with ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
  · refine ⟨MvPolynomial.C ⟨a, ha⟩, ?_⟩
    have : evalTauAndC p A A₀ (MvPolynomial.C ⟨a, ha⟩) = ⟨p.τ a, Algebra.subset_adjoin hg⟩ :=
      Subtype.ext (evalTauAndC_C p A A₀ ⟨a, ha⟩)
    rw [this, sub_self]; exact q.zero_mem
  · refine ⟨MvPolynomial.X i, ?_⟩
    have : evalTauAndC p A A₀ (MvPolynomial.X i) = ⟨X i, Algebra.subset_adjoin hg⟩ :=
      Subtype.ext (evalTauAndC_X p A A₀ i)
    rw [this, sub_self]; exact q.zero_mem
  · refine ⟨1, ?_⟩
    have : (⟨invOnePlusMulX p.T i, Algebra.subset_adjoin hg⟩ : adjoinTauAndC p A A₀) - evalTauAndC p A A₀ 1 =
        ⟨C p.T, hCT⟩ * ⟨-(X i * invOnePlusMulX p.T i), (adjoinTauAndC p A A₀).neg_mem
          ((adjoinTauAndC p A A₀).mul_mem (X_mem_adjoinTauAndC p A A₀ i) (invOnePlusMulX_mem_adjoinTauAndC p A A₀ i))⟩ := by
      apply Subtype.ext; rw [map_one]; push_cast; exact invOnePlusMulX_sub_one p.T i
    rw [this]; exact q.mul_mem_right _ (hTq _ rfl)
  · refine ⟨MvPolynomial.C ⟨a, hA0A ha⟩, ?_⟩
    have : evalTauAndC p A A₀ (MvPolynomial.C ⟨a, hA0A ha⟩) = ⟨p.τ a, hτ a ha⟩ := Subtype.ext (evalTauAndC_C p A A₀ _)
    rw [this, ← neg_sub]
    exact q.neg_mem (hh q hq hhq hTq a ha)

end Desingularization.SemistableReduction.BallFamilies.CarrierOfBall
