import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AffineAwayFromSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (p : LocalPresentation vk K) (A A₀ : Subalgebra vk.integer K)

noncomputable def gensTauConst : Set (MvPowerSeries (Fin p.N) K) :=
  (p.τ '' (A : Set K)) ∪ Set.range (X : Fin p.N → MvPowerSeries (Fin p.N) K) ∪ Set.range (invOnePlusMulX p.T) ∪
    (C '' (A₀ : Set K))

noncomputable abbrev adjoinGensTauConst : Subalgebra vk.integer (MvPowerSeries (Fin p.N) K) := Algebra.adjoin vk.integer (gensTauConst p A A₀)

theorem expansion_mem_adjoinGensTauConst {a : K} (ha : a ∈ A) : p.τ a ∈ adjoinGensTauConst p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

theorem X_mem_adjoinGensTauConst (i : Fin p.N) : X i ∈ adjoinGensTauConst p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem invOnePlusMulX_mem_adjoinGensTauConst (i : Fin p.N) : invOnePlusMulX p.T i ∈ adjoinGensTauConst p A A₀ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem C_mem_adjoinGensTauConst {a : K} (ha : a ∈ A₀) : C a ∈ adjoinGensTauConst p A A₀ :=
  Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

noncomputable def polyToAdjoinTauConst : MvPolynomial (Fin p.N) A →+* adjoinGensTauConst p A A₀ :=
  MvPolynomial.eval₂Hom ((p.τ.toRingHom.comp A.val.toRingHom).codRestrict _
    (fun a => expansion_mem_adjoinGensTauConst p A A₀ a.2)) (fun i => ⟨X i, X_mem_adjoinGensTauConst p A A₀ i⟩)

theorem polyToAdjoinTauConst_C (a : A) : (polyToAdjoinTauConst p A A₀ (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ (a : K) :=
  congrArg Subtype.val (MvPolynomial.eval₂Hom_C _ _ a)

theorem polyToAdjoinTauConst_X (i : Fin p.N) : (polyToAdjoinTauConst p A A₀ (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i :=
  congrArg Subtype.val (MvPolynomial.eval₂Hom_X' _ _ i)

theorem polyToAdjoinTauConst_algebraMap (c : vk.integer) : polyToAdjoinTauConst p A A₀ (MvPolynomial.C (algebraMap vk.integer A c)) = algebraMap vk.integer _ c := by
  apply Subtype.ext
  rw [polyToAdjoinTauConst_C]
  exact (p.τ.restrictScalars vk.integer).commutes c

noncomputable def invElemsTauConst : Set (adjoinGensTauConst p A A₀) := Set.range fun i => (⟨invOnePlusMulX p.T i, invOnePlusMulX_mem_adjoinGensTauConst p A A₀ i⟩ : adjoinGensTauConst p A A₀)

noncomputable def constToAdjoinTauConst : A₀ →+* adjoinGensTauConst p A A₀ :=
  ((C : K →+* MvPowerSeries (Fin p.N) K).comp A₀.val.toRingHom).codRestrict _ (fun a => C_mem_adjoinGensTauConst p A A₀ a.2)

theorem exists_polyToAdjoinTauConst_mul_eq_one (hTA : p.T ∈ A) : ∀ w ∈ invElemsTauConst p A A₀, ∃ e, polyToAdjoinTauConst p A A₀ e * w = 1 := by
  rintro _ ⟨i, rfl⟩
  refine ⟨1 + MvPolynomial.C ⟨p.T, hTA⟩ * MvPolynomial.X i, ?_⟩
  apply Subtype.ext
  rw [RingHom.map_add, map_one, map_mul]
  push_cast
  rw [polyToAdjoinTauConst_C, polyToAdjoinTauConst_X]
  show (1 + p.τ p.T * X i) * invOnePlusMulX p.T i = 1
  rw [p.expansion_radius]
  exact one_add_C_mul_X_mul_invOnePlusMulX p.T i

theorem forall_mem_closure_polyToAdjoinTauConst : ∀ b, b ∈ Subring.closure (Set.range (polyToAdjoinTauConst p A A₀) ∪ invElemsTauConst p A A₀ ∪ Set.range (constToAdjoinTauConst p A A₀)) := by
  apply forall_mem_of_algebraMap_mem_of_gen_mem
  · intro c
    rw [← polyToAdjoinTauConst_algebraMap]
    exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
  · intro g hg
    rcases id hg with ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
    · have : (⟨p.τ a, Algebra.subset_adjoin hg⟩ : adjoinGensTauConst p A A₀) = polyToAdjoinTauConst p A A₀ (MvPolynomial.C ⟨a, ha⟩) :=
        Subtype.ext (polyToAdjoinTauConst_C p A A₀ ⟨a, ha⟩).symm
      rw [this]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · have : (⟨X i, Algebra.subset_adjoin hg⟩ : adjoinGensTauConst p A A₀) = polyToAdjoinTauConst p A A₀ (MvPolynomial.X i) :=
        Subtype.ext (polyToAdjoinTauConst_X p A A₀ i).symm
      rw [this]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · exact Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)

variable {p A A₀}

theorem isStructureMapThrough_polyToAdjoinTauConst (hA : CoeffSpanProperties vk) (hTA : p.T ∈ A) (hA0A : A₀ ≤ A) (hKeep : MapsCoeffsInto p.τ A) :
    IsStructureMapThrough p.τ A (adjoinGensTauConst p A A₀) (polyToAdjoinTauConst p A A₀) := by
  refine ⟨?_, polyToAdjoinTauConst_X p A A₀, polyToAdjoinTauConst_C p A A₀⟩
  have : adjoinGensTauConst p A A₀ ≤ coeffsIn A := by
    rw [Algebra.adjoin_le_iff]
    rintro g (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact hKeep a ha
    · exact X_mem_coeffsIn A i
    · exact invOnePlusMulX_mem_coeffsIn hA hTA i
    · exact C_mem_coeffsIn (hA0A ha)
  exact fun b hb => this hb

variable {P : Subalgebra vk.integer K} (hA0A : A₀ ≤ A) (hTA : p.T ∈ A) (hPA : P ≤ A₀)
  (x : Fin p.N → K) (hT : IsTranslationBy p.τ x p.ε X p.T) (hx : ∀ i, p.ε i = true → x i ≠ 0)
  (S : Set K) (hPS : P = Algebra.adjoin vk.integer S) (hS : IsMonomialGeneratingSet p x S)
include hA0A hTA x hT hx S hPS hS

theorem constToAdjoinTauConst_mem_closure_polyToAdjoinTauConst : ∀ p', constToAdjoinTauConst p A A₀ ((Subalgebra.inclusion hPA).toRingHom p') ∈
      Subring.closure (Set.range (polyToAdjoinTauConst p A A₀) ∪ invElemsTauConst p A A₀) := by
  intro p'
  apply mem_closure_of_val_mem_map
  have key := C_mem_of_forall_expansion_mem p ((Subring.closure (Set.range (polyToAdjoinTauConst p A A₀) ∪ invElemsTauConst p A A₀)).map
      ((adjoinGensTauConst p A A₀).val : adjoinGensTauConst p A A₀ →+* MvPowerSeries (Fin p.N) K)) (hPA.trans hA0A) hTA
    (fun a ha => by
      have := val_mem_map_closure_of_mem (Gs := Set.range (polyToAdjoinTauConst p A A₀) ∪ invElemsTauConst p A A₀) (Or.inl ⟨MvPolynomial.C ⟨a, ha⟩, rfl⟩)
      rwa [polyToAdjoinTauConst_C] at this)
    (fun i => by
      have := val_mem_map_closure_of_mem (Gs := Set.range (polyToAdjoinTauConst p A A₀) ∪ invElemsTauConst p A A₀) (Or.inl ⟨MvPolynomial.X i, rfl⟩)
      rwa [polyToAdjoinTauConst_X] at this)
    (fun i => val_mem_map_closure_of_mem (Gs := Set.range (polyToAdjoinTauConst p A A₀) ∪ invElemsTauConst p A A₀) (Or.inr ⟨i, rfl⟩))
    (fun c => by
      have := val_mem_map_closure_of_mem (Gs := Set.range (polyToAdjoinTauConst p A A₀) ∪ invElemsTauConst p A A₀)
        (Or.inl ⟨MvPolynomial.C (algebraMap vk.integer A c), rfl⟩)
      rwa [polyToAdjoinTauConst_algebraMap] at this)
    x hT hx S hPS hS (p' : K) p'.2
  exact key

theorem formallyUnramified_polyToAdjoinTauConst (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified) :
    (polyToAdjoinTauConst p A A₀).FormallyUnramified :=
  formallyUnramified_of_closure_eq_top _ _ (constToAdjoinTauConst p A A₀) (invElemsTauConst p A A₀) hFU (exists_polyToAdjoinTauConst_mul_eq_one p A A₀ hTA)
    (constToAdjoinTauConst_mem_closure_polyToAdjoinTauConst hA0A hTA hPA x hT hx S hPS hS) (forall_mem_closure_polyToAdjoinTauConst p A A₀)

theorem finiteType_polyToAdjoinTauConst (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType) :
    (polyToAdjoinTauConst p A A₀).FiniteType :=
  finiteType_of_closure_eq_top _ _ (constToAdjoinTauConst p A A₀) (invElemsTauConst p A A₀) hFT (Set.finite_range _)
    (constToAdjoinTauConst_mem_closure_polyToAdjoinTauConst hA0A hTA hPA x hT hx S hPS hS) (forall_mem_closure_polyToAdjoinTauConst p A A₀)

theorem isAffineAwayFromSeries_polyToAdjoinTauConst (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified)
    (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType) :
    IsAffineAwayFromSeries p.T A (adjoinGensTauConst p A A₀) (polyToAdjoinTauConst p A A₀) := by
  have hτ : ∀ a ∈ A₀, p.τ a ∈ adjoinGensTauConst p A A₀ := fun a ha => expansion_mem_adjoinGensTauConst p A A₀ (hA0A ha)
  have hC : ∀ a ∈ A₀, C a ∈ adjoinGensTauConst p A A₀ := fun a ha => C_mem_adjoinGensTauConst p A A₀ ha
  have hCT : C p.T ∈ adjoinGensTauConst p A A₀ := by rw [← p.expansion_radius]; exact expansion_mem_adjoinGensTauConst p A A₀ hTA
  obtain ⟨h, hh1, hh⟩ := exists_constantCoeff_eq_one_expansion_sub_C_mem p (adjoinGensTauConst p A A₀) hPA hFU hFT hC hτ hCT
    (exists_expansion_sub_C_eq_C_radius_mul p _ hPA hC hτ (X_mem_adjoinGensTauConst p A A₀) (invOnePlusMulX_mem_adjoinGensTauConst p A A₀) hCT x hT hx S hPS hS)
  refine isAffineAwayFromSeries_of_gens p.T A (gensTauConst p A A₀) (polyToAdjoinTauConst p A A₀) (fun c => ⟨_, polyToAdjoinTauConst_algebraMap p A A₀ c⟩) h hh1 ?_
  intro q hq hhq hTq g hg
  rcases id hg with ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
  · refine ⟨MvPolynomial.C ⟨a, ha⟩, ?_⟩
    have : polyToAdjoinTauConst p A A₀ (MvPolynomial.C ⟨a, ha⟩) = ⟨p.τ a, Algebra.subset_adjoin hg⟩ :=
      Subtype.ext (polyToAdjoinTauConst_C p A A₀ ⟨a, ha⟩)
    rw [this, sub_self]; exact q.zero_mem
  · refine ⟨MvPolynomial.X i, ?_⟩
    have : polyToAdjoinTauConst p A A₀ (MvPolynomial.X i) = ⟨X i, Algebra.subset_adjoin hg⟩ :=
      Subtype.ext (polyToAdjoinTauConst_X p A A₀ i)
    rw [this, sub_self]; exact q.zero_mem
  · refine ⟨1, ?_⟩
    have : (⟨invOnePlusMulX p.T i, Algebra.subset_adjoin hg⟩ : adjoinGensTauConst p A A₀) - polyToAdjoinTauConst p A A₀ 1 =
        ⟨C p.T, hCT⟩ * ⟨-(X i * invOnePlusMulX p.T i), (adjoinGensTauConst p A A₀).neg_mem
          ((adjoinGensTauConst p A A₀).mul_mem (X_mem_adjoinGensTauConst p A A₀ i) (invOnePlusMulX_mem_adjoinGensTauConst p A A₀ i))⟩ := by
      apply Subtype.ext; rw [map_one]; push_cast; exact invOnePlusMulX_sub_one p.T i
    rw [this]; exact q.mul_mem_right _ (hTq _ rfl)
  · refine ⟨MvPolynomial.C ⟨a, hA0A ha⟩, ?_⟩
    have : polyToAdjoinTauConst p A A₀ (MvPolynomial.C ⟨a, hA0A ha⟩) = ⟨p.τ a, hτ a ha⟩ := Subtype.ext (polyToAdjoinTauConst_C p A A₀ _)
    rw [this, ← neg_sub]
    exact q.neg_mem (hh q hq hhq hTq a ha)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
