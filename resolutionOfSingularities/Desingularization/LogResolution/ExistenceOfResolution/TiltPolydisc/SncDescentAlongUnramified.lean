import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.CotangentSums
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.RadicalAndReduced
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescentSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescentAlongUnramified
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncDescendsAlongUnramified_of_regularityDescendsAlongFlat (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.{u} := by
  intro O O' _ _ _ _ _ _ _ _ _ _ _ _ s x' α' π₀ hm hk hx' hα hπ hdist
  have : Module.FaithfullyFlat O O' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsDomain O' := _root_.IsRegularLocalRing.isDomain O'
  obtain ⟨hxm, hli⟩ := hx'
  have hprime : ∀ l, (Ideal.span {x' l}).IsPrime := fun l =>
    _root_.IsRegularLocalRing.isPrime_span_singleton x' hxm hli l
  have hne : ∀ l, x' l ≠ 0 := by
    intro l h0
    apply _root_.IsRegularLocalRing.notMem_maximalIdeal_sq x' hxm hli l
    rw [h0]
    exact Submodule.zero_mem _
  have hprod : ∏ l, x' l ^ α' l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hne l)
  have hπne : algebraMap O O' π₀ ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hπ
    exact hprod (Ideal.span_singleton_eq_bot.mp hπ.symm)
  have hkey := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.map_comap_span_singleton_eq x' α' π₀ hxm hprime hπne hπ hα hdist
  choose x0 hx0mem w hw hx0 using fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.exists_mem_eq_mul_unit _ (x' l) (hne l) (hkey l)
  have hx0m : ∀ l, x0 l ∈ maximalIdeal O := by
    intro l
    by_contra hc
    have hu := (IsLocalRing.notMem_maximalIdeal.mp hc).map (algebraMap O O')
    rw [hx0 l] at hu
    exact IsLocalRing.notMem_maximalIdeal.mpr hu (Ideal.mul_mem_right _ _ (hxm l))
  refine ⟨hR O O' hm hk inferInstance, x0, ⟨hx0m, ?_⟩, fun l => ⟨w l, hw l, hx0 l⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose c hc using fun i => IsLocalRing.residue_surjective (g i)
    simp only [← hc] at hg
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.sum_smul_toCotangent] at hg
    have hm2 : ∑ i, c i * x0 i ∈ maximalIdeal O ^ 2 := (Ideal.toCotangent_eq_zero _ _).mp hg
    have hm2' : ∑ i, (algebraMap O O' (c i) * w i) * x' i ∈ maximalIdeal O' ^ 2 := by
      have h1 := Ideal.mem_map_of_mem (algebraMap O O') hm2
      rw [Ideal.map_pow, hm, map_sum] at h1
      convert h1 using 2 with i
      rw [map_mul, hx0 i]; ring
    have h0 : ∑ i, residue O' (algebraMap O O' (c i) * w i) •
        (maximalIdeal O').toCotangent ⟨x' i, hxm i⟩ = 0 := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.sum_smul_toCotangent]; exact (Ideal.toCotangent_eq_zero _ _).mpr hm2'
    have h5 := (Fintype.linearIndependent_iff.mp hli) _ h0 l
    rw [IsLocalRing.residue_eq_zero_iff] at h5
    have ha : algebraMap O O' (c l) ∈ maximalIdeal O' := by
      have h6 := Ideal.mul_mem_right (↑(hw l).unit⁻¹ : O') _ h5
      rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at h6
    have hcl : c l ∈ maximalIdeal O := by
      by_contra hc'
      exact IsLocalRing.notMem_maximalIdeal.mpr
        ((IsLocalRing.notMem_maximalIdeal.mp hc').map (algebraMap O O')) ha
    rw [← hc l, IsLocalRing.residue_eq_zero_iff]
    exact hcl
  · rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') (Ideal.span {π₀}),
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') (Ideal.span {∏ l, x0 l ^ α' l})]
    congr 1
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hπ, map_prod]
    simp_rw [map_pow, hx0, mul_pow]
    rw [Finset.prod_mul_distrib, Ideal.span_singleton_mul_right_unit]
    exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun i _ => (hw i).pow _)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescentAlongUnramified
