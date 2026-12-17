import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NormalizedBlowupIso
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralClosureIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.BlowupProperBirational
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup

namespace IntegralClosureIdealMembership

theorem mem_of_mem_integralClosureIdeal_of_le {A : Type u} [CommRing A] (J P : Ideal A) [hP : P.IsPrime] (hJ : J ≤ P) (x : A)
    (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.integralClosureIdeal J) : x ∈ P := by
  obtain ⟨n, c, hc, heq⟩ := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts.mem_integralClosureIdeal_iff_isIntegralOverIdeal J x).mp hx
  have hsum : ∑ i ∈ Finset.range n, c (n - i) * x ^ i ∈ P := by
    refine Ideal.sum_mem _ fun i hi => ?_
    have hi' : n - i ≠ 0 := by
      have := Finset.mem_range.mp hi
      omega
    exact Ideal.mul_mem_right _ _ (hJ (Ideal.pow_le_self hi' (hc (n - i))))
  have hxn : x ^ n ∈ P := by
    have h2 : x ^ n = -(∑ i ∈ Finset.range n, c (n - i) * x ^ i) :=
      eq_neg_of_add_eq_zero_left heq
    rw [h2]
    exact P.neg_mem hsum
  exact hP.mem_of_pow_mem n hxn

end IntegralClosureIdealMembership

theorem supportNowhereDenseOfNeBot : SupportNowhereDenseOfNeBot.{u} := by
  intro X J hX hJ
  have hne := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupBirational.support_ne_univ_of_ne_bot hJ
  have hcl : IsClosed (J.support : Set X) := J.support.isClosed
  rw [hcl.isNowhereDense_iff]
  by_contra hint
  apply hne
  have hdense : Dense (interior (J.support : Set X)) :=
    isOpen_interior.dense (Set.nonempty_iff_ne_empty.mpr hint)
  have hsub : closure (interior (J.support : Set X)) ⊆ J.support :=
    closure_minimal interior_subset hcl
  rw [hdense.closure_eq] at hsub
  exact Set.eq_univ_of_univ_subset hsub

theorem isBlowupCompIso : IsBlowupCompIso.{u} := by
  intro W N X h e _ K hK
  have hc : ∀ {T : Scheme.{u}} (g : T ⟶ X), (K.comap (inv e)).comap g = K.comap (g ≫ inv e) := by
    intro T g
    rw [Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact hK.1
  · rw [hc] at hg
    obtain ⟨k, hk, hk'⟩ := hK.2 T (g ≫ inv e) hg
    refine ⟨k, ?_, fun m hm => hk' m ?_⟩
    · show k ≫ h ≫ e = g
      rw [← Category.assoc, hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · have hm' : m ≫ h ≫ e = g := hm
      rw [← hm', Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem supportIntegralClosurePowEq : SupportIntegralClosurePowEq.{u} := by
  intro X K J d hd hJK
  ext x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hJ := hJK ⟨U, hU⟩
  have hJi : J.ideal ⟨U, hU⟩ = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts.integralClosureIdeal (K.ideal ⟨U, hU⟩ ^ d) :=
    SetLike.coe_injective (by rw [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts.coe_integralClosureIdeal]; exact hJ)
  change x ∈ J.support ↔ x ∈ K.support
  rw [Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf J hU hxU,
    Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf K hU hxU, hJi]
  set P := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  constructor
  · intro h
    exact Ideal.IsPrime.le_of_pow_le ((Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts.le_integralClosureIdeal _).trans h)
  · intro h y hy
    rw [← SetLike.mem_coe, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts.coe_integralClosureIdeal] at hy
    exact IntegralClosureIdealMembership.mem_of_mem_integralClosureIdeal_of_le _ P ((Ideal.pow_le_self (by omega)).trans h) y hy

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup
