import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.DenseOpenIsomorphism
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.EffectiveCartierPullback
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {K : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap π) := by
  obtain ⟨B, b, ν, hb, rfl, -, hn, U, -, hUi, hUd⟩ := h
  have : IsIso (ν ∣_ U) := hUi
  rw [Scheme.IdealSheafData.comap_comp]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense ν hb.1 (fun t => (hn t).1) (hUd.mono ?_)
  intro t ht
  have : IsIso (ν.stalkMap t) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.isIso_stalkMap_of_isIso_restrict ν U t ht
  exact (ConcreteCategory.bijective_of_isIso (ν.stalkMap t)).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.eq_span_of_integral_over_ideal {R : Type u} [CommRing R] (I : Ideal R) (f : R) (hf : f ∈ nonZeroDivisors R)
    (hle : I ≤ Ideal.span {f}) (hint : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegralOverIdeal I f) : I = Ideal.span {f} := by
  classical
  refine le_antisymm hle ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  set I' : Ideal R := Submodule.comap (LinearMap.mulLeft R f) I with hI'
  have hmem' : ∀ z, z ∈ I' ↔ f * z ∈ I := fun z => by
    rw [hI', Submodule.mem_comap, LinearMap.mulLeft_apply]
  have hII : I = Ideal.span {f} * I' := by
    apply le_antisymm
    · intro x hx
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 (hle hx)
      exact Ideal.mem_span_singleton_mul.2 ⟨z, (hmem' z).2 (by rwa [mul_comm]), mul_comm _ _⟩
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
      exact (hmem' z).1 hz
  obtain ⟨n, c, hn, hc, heq⟩ := hint
  have hce : ∀ i, ∃ e, e ∈ I' ∧ c (i + 1) = f ^ (i + 1) * e := by
    intro i
    have h1 := hc (i + 1)
    rw [hII, mul_pow, Ideal.span_singleton_pow] at h1
    obtain ⟨e, he, he'⟩ := Ideal.mem_span_singleton_mul.1 h1
    exact ⟨e, Ideal.pow_le_self (Nat.succ_ne_zero i) he, he'.symm⟩
  choose e he hce using hce
  have hsum : f ^ n + ∑ i ∈ Finset.range n, c (i + 1) * f ^ (n - 1 - i) =
      (1 + ∑ i ∈ Finset.range n, e i) * f ^ n := by
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hce i, mul_comm (f ^ (i + 1)) (e i), mul_assoc, ← pow_add]
    congr 2
    have := Finset.mem_range.1 hi
    omega
  rw [hsum] at heq
  have h0 : 1 + ∑ i ∈ Finset.range n, e i = 0 :=
    (mem_nonZeroDivisors_iff.1 (pow_mem hf n)).1 _ (by rw [mul_comm]; exact heq)
  have h1 : (1 : R) ∈ I' := by
    have : (1 : R) = -∑ i ∈ Finset.range n, e i := eq_neg_of_add_eq_zero_left h0
    rw [this]
    exact I'.neg_mem (I'.sum_mem (fun i _ => he i))
  have := (hmem' 1).1 h1
  rwa [mul_one] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.EffectiveCartierPullback
