import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOverDVRDefs
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationGenericFiber
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationSpecialFiber

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem normalizationFiniteOverDVRCharZero : NormalizationFiniteOverDVRCharZero.{u} := by
  intro O K _ _ _ _ _ _ _ A hA hf
  classical
  obtain ⟨b1, H1⟩ := exists_finset_algebraMap_mul_mem_span_of_isIntegral A hA hf
  obtain ⟨b2, H2⟩ := exists_finset_mul_mem_span_of_isIntegral_of_maximalIdeal_map_le A hA hf
  let T : Submodule A K := Submodule.span A ((b1 ∪ b2 : Finset K) : Set K)
  have hb1 : Submodule.span A (b1 : Set K) ≤ T :=
    Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hb2 : Submodule.span A (b2 : Set K) ≤ T :=
    Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have hft : Algebra.FiniteType O A := (Subalgebra.fg_iff_finiteType A).mp hA
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  have hle : Subalgebra.toSubmodule (integralClosure A K) ≤ T := by
    intro x hx
    have hx' : IsIntegral A x := hx
    let J : Ideal A :=
      { carrier := {a | (a : K) * x ∈ T}
        add_mem' := fun {a b} ha hb => by
          change ((a : K) + (b : K)) * x ∈ T
          rw [add_mul]; exact add_mem ha hb
        zero_mem' := by
          change ((0 : K)) * x ∈ T
          rw [zero_mul]; exact zero_mem _
        smul_mem' := fun c a ha => by
          change ((c : K) * (a : K)) * x ∈ T
          rw [mul_assoc]; exact T.smul_mem c ha }
    by_contra hxT
    have hJ : J ≠ ⊤ := by
      intro h
      apply hxT
      have h1 : (1 : A) ∈ J := by rw [h]; trivial
      have h2 : ((1 : K)) * x ∈ T := h1
      rwa [one_mul] at h2
    obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨c, hc, hcx⟩ := H1 x hx'
    have hcP : algebraMap O A c ∈ P :=
      hJP (show ((algebraMap O A c : A) : K) * x ∈ T from hb1 hcx)
    have hv : (IsLocalRing.maximalIdeal O).map (algebraMap O A) ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      have hp : (P.comap (algebraMap O A)).IsPrime := Ideal.comap_isPrime _ _
      have hne : P.comap (algebraMap O A) ≠ ⊥ := fun h => hc (by
        have h3 : c ∈ P.comap (algebraMap O A) := hcP
        rw [h] at h3
        exact Ideal.mem_bot.mp h3)
      exact (IsLocalRing.eq_maximalIdeal (hp.isMaximal hne)).ge
    obtain ⟨s, hs, hsx⟩ := H2 P hPmax.isPrime hv x hx'
    exact hs (hJP (show (s : K) * x ∈ T from hb2 hsx))
  haveI : IsNoetherian A T := isNoetherian_of_fg_of_noetherian T ⟨_, rfl⟩
  exact Module.Finite.iff_fg.mpr (Submodule.FG.of_le_of_isNoetherian hle)

end Desingularization.SemistableReduction.LevelIdeals
