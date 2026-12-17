import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogExponent
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions 
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.sum_smul_single_one_eq {r : ℕ} (c : Fin r → ℤ) : ∑ l, c l • (Pi.single l (1 : ℤ) : Fin r → ℤ) = c := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.logLattice {n : ℕ} (xs : Finset (Fin n)) : Submodule ℤ ((Fin n → ℤ) × ℤ) where
  carrier := {e | IsInLogLattice xs e}
  add_mem' := fun ha hb => isInLogLattice_add ha hb
  zero_mem' := isInLogLattice_zero
  smul_mem' := fun c _ ha => isInLogLattice_zsmul c ha

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ}
variable {R : Subalgebra k K} {π : IdealSheaf k K} {xs : Finset (Fin n)} {x : Fin n → K} {T : K} {α : Fin n → ℕ}
  {r₀ : ℕ} {w₁ : K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.exists_logLattice_basis_adapted_to_boundaryMonoid (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    (hBoundaryMonoidUnitTimesMonomial : ∀ m ∈ boundaryMonoid π R, ∃ u χ, IsUnitIn R u ∧ χ ∈ laurentMonomials (monomialGenerators xs x T) ∧ m = u * χ) :
    ∃ (s' k : ℕ) (q : Fin s' → (Fin n → ℤ) × ℤ) (w : Fin k → (Fin n → ℤ) × ℤ),
      ((∀ l i, i ∉ xs → (q l).1 i = 0) ∧ (∀ m i, i ∉ xs → (w m).1 i = 0) ∧
      (∀ e : (Fin n → ℤ) × ℤ, (∀ i, i ∉ xs → e.1 i = 0) →
        ∃! uv : (Fin s' → ℤ) × (Fin k → ℤ), e = ∑ l, uv.1 l • q l + ∑ m, uv.2 m • w m) ∧
      (∀ i ∈ xs, ∃ (u : Fin s' → ℕ) (v : Fin k → ℤ),
        ((Pi.single i 1 : Fin n → ℤ), (0 : ℤ)) = ∑ l, (u l : ℤ) • q l + ∑ m, v m • w m) ∧
      ∃ (u : Fin s' → ℕ) (v : Fin k → ℤ), (∀ l, 1 ≤ u l) ∧
        ((fun i => (α i : ℤ)), (0 : ℤ)) = ∑ l, (u l : ℤ) • q l + ∑ m, v m • w m) ∧
      (∀ l, laurentMonomial x T (q l) ∈ R) ∧ (∀ m, IsUnitIn R (laurentMonomial x T (w m))) ∧
      (∀ e, IsInLogLattice xs e → laurentMonomial x T e ∈ R →
        ∃ (u : Fin s' → ℕ) (v : Fin k → ℤ), e = ∑ l, (u l : ℤ) • q l + ∑ m, v m • w m) := by
  classical
  have hxa := H.monomial_ne_zero C hQ
  have hx := H.coord_ne_zero hxa
  have hT := H.torsorCoord_ne_zero hxa
  have hq : ∀ j : Fin C.r, ∃ f, IsInLogLattice xs f ∧ H.logExponent C hQ f = Pi.single j 1 := by
    intro j
    have hm := unitMonomial_single_mem C hQ H.boundaryIdeal_subset π rfl j
    obtain ⟨u, χ, hu, hχ, heq⟩ := hBoundaryMonoidUnitTimesMonomial _ hm
    obtain ⟨f, hf, rfl⟩ := exists_laurentMonomial_of_mem_laurentMonomials hx hT hχ
    refine ⟨f, hf, H.logExponent_eq_of_eq_mul C hQ hf (isUnitIn_inv hu) ?_⟩
    rw [heq]; have := hu.2.1; field_simp
  choose q hqL hqφ using hq
  set φ := H.logExponentLinearMap C hQ with hφ
  set Hs : Submodule ℤ ((Fin n → ℤ) × ℤ) := LinearMap.ker φ ⊓ logLattice xs with hHs
  let b : Module.Basis (Fin n ⊕ Unit) ℤ ((Fin n → ℤ) × ℤ) :=
    (Pi.basisFun ℤ (Fin n)).prod (Module.Basis.singleton Unit ℤ)
  obtain ⟨kk, bw⟩ := Submodule.basisOfPid b Hs
  set w : Fin kk → (Fin n → ℤ) × ℤ := fun m => (bw m : (Fin n → ℤ) × ℤ) with hw
  have hwH : ∀ m, w m ∈ Hs := fun m => (bw m).2
  have hwL : ∀ m, IsInLogLattice xs (w m) := fun m => (hwH m).2
  have hwφ : ∀ m, φ (w m) = 0 := fun m => (hwH m).1
  have hqφ' : ∀ l, φ (q l) = Pi.single l 1 := fun l => by rw [hφ, H.logExponentLinearMap_eq_logExponent C hQ (hqL l), hqφ l]
  have hφsum : ∀ (c : Fin C.r → ℤ) (v : Fin kk → ℤ), φ (∑ l, c l • q l + ∑ m, v m • w m) = c := by
    intro c v
    simp only [map_add, map_sum, map_zsmul, hqφ', hwφ, smul_zero, Finset.sum_const_zero, add_zero]
    exact sum_smul_single_one_eq c
  have hli : LinearIndependent ℤ w := bw.linearIndependent.map' Hs.subtype (Submodule.ker_subtype _)
  have hex : ∀ e, IsInLogLattice xs e → ∃ v : Fin kk → ℤ, e = ∑ l, φ e l • q l + ∑ m, v m • w m := by
    intro e he
    set h := e - ∑ l, φ e l • q l with hh
    have hL : IsInLogLattice xs h := isInLogLattice_sub he (isInLogLattice_sum _ _ (fun l _ => isInLogLattice_zsmul _ (hqL l)))
    have hk : φ h = 0 := by
      rw [hh, map_sub, map_sum]
      simp only [map_zsmul, hqφ']
      rw [sum_smul_single_one_eq, sub_self]
    have hmem : h ∈ Hs := ⟨hk, hL⟩
    refine ⟨fun m => bw.repr ⟨h, hmem⟩ m, ?_⟩
    have hr := congrArg Subtype.val (bw.sum_repr ⟨h, hmem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hr
    rw [hr, hh]; abel
  have huniq : ∀ (c c' : Fin C.r → ℤ) (v v' : Fin kk → ℤ),
      ∑ l, c l • q l + ∑ m, v m • w m = ∑ l, c' l • q l + ∑ m, v' m • w m → c = c' ∧ v = v' := by
    intro c c' v v' heq
    have hc : c = c' := by rw [← hφsum c v, ← hφsum c' v', heq]
    subst hc
    refine ⟨rfl, ?_⟩
    have h2 : ∑ m, (v - v') m • w m = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      have := add_left_cancel heq
      rw [this, sub_self]
    have := Fintype.linearIndependent_iff.1 hli (v - v') h2
    ext m; have := this m; simp only [Pi.sub_apply] at this; omega
  have hnn : ∀ e, IsInLogLattice xs e → laurentMonomial x T e ∈ R →
      ∃ (u : Fin C.r → ℕ) (v : Fin kk → ℤ), e = ∑ l, (u l : ℤ) • q l + ∑ m, v m • w m := by
    intro e he hR
    have hpos := (H.laurentMonomial_mem_iff C hQ he).1 hR
    obtain ⟨v, hv⟩ := hex e he
    refine ⟨fun l => (φ e l).toNat, v, ?_⟩
    have : ∀ l, ((φ e l).toNat : ℤ) = φ e l := fun l => by
      rw [hφ, H.logExponentLinearMap_eq_logExponent C hQ he]; exact Int.toNat_of_nonneg (hpos l)
    simp only [this]; exact hv
  refine ⟨C.r, kk, q, w, ⟨fun l => hqL l, fun m => hwL m, ?_, ?_, ?_⟩, ?_, ?_, hnn⟩
  · intro e he
    obtain ⟨v, hv⟩ := hex e he
    refine ⟨(φ e, v), hv, ?_⟩
    rintro ⟨c', v'⟩ h'
    obtain ⟨h1, h2⟩ := huniq c' (φ e) v' v (h'.symm.trans hv)
    rw [h1, h2]
  · intro i hi
    exact hnn _ (isInLogLattice_single hi) (by rw [laurentMonomial_single]; exact H.hxR i hi)
  · have hαL : IsInLogLattice xs ((fun i => (α i : ℤ)), (0 : ℤ)) := fun i hi => by simp [H.hα0 i hi]
    have hchi : laurentMonomial x T ((fun i => (α i : ℤ)), (0 : ℤ)) = monomial x α := by
      simp [laurentMonomial, monomial, zpow_natCast]
    obtain ⟨v, hv⟩ := hex _ hαL
    obtain ⟨u, hu, hua⟩ := H.exists_unit_laurentMonomial_eq_mul_logExponent C hQ hαL
    have hg : monomial x α ∈ π R := by rw [H.hπ]; exact Submodule.subset_span rfl
    have hpos := one_le_of_eq_mul_unitMonomial C hQ H.boundaryIdeal_subset hg hu (hchi ▸ hua)
    refine ⟨fun l => (φ ((fun i => (α i : ℤ)), (0 : ℤ)) l).toNat, v, fun l => ?_, ?_⟩
    · beta_reduce; have := hpos l; rw [hφ, H.logExponentLinearMap_eq_logExponent C hQ hαL]; omega
    · have : ∀ l, ((φ ((fun i => (α i : ℤ)), (0 : ℤ)) l).toNat : ℤ) = φ ((fun i => (α i : ℤ)), (0 : ℤ)) l :=
        fun l => by have := hpos l; rw [hφ, H.logExponentLinearMap_eq_logExponent C hQ hαL]; omega
      simp only [this]; exact hv
  · intro l
    refine (H.laurentMonomial_mem_iff C hQ (hqL l)).2 (fun j => ?_)
    rw [hqφ l]; by_cases h : j = l
    · subst h; simp
    · simp [h]
  · intro m
    obtain ⟨u, hu, hua⟩ := H.exists_unit_laurentMonomial_eq_mul_logExponent C hQ (hwL m)
    have h0 : H.logExponent C hQ (w m) = 0 := by rw [← H.logExponentLinearMap_eq_logExponent C hQ (hwL m)]; exact hwφ m
    rw [hua, h0, unitMonomial_zero, mul_one]; exact hu

end
end LogLattice
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
