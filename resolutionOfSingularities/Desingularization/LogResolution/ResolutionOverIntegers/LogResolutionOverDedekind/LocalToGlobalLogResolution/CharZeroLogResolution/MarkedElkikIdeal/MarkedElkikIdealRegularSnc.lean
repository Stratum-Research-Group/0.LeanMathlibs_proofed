import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.ElkikIdealNotLeOfRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianPolynomialOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianLinearCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.RegularPolynomialRings
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.RegularLocalRingCotangent

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace PowerSeriesDerivation

theorem pderivOverPowerSeries_X (κ : Type u) [Field κ] (m N : ℕ) (k : Fin m ⊕ Fin N) (j : Fin N) :
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m N k).1 (MvPolynomial.X j) = if k = Sum.inr j then 1 else 0 := by
  classical
  rcases k with i | i
  · simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.extendDerMvPolynomial_X]
  · simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.extendDerMvPolynomial_X, Pi.single_apply, Sum.inr.injEq]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]

theorem intDerivation_sum_mul_sub_sum_mul_mem {R : Type u} [CommRing R] (d : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.IntDerivation R) (q : Ideal R) {n : ℕ} (a F : Fin n → R)
    (hF : ∀ i, F i ∈ q) : d.1 (∑ i, a i * F i) - ∑ i, a i * d.1 (F i) ∈ q := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine q.sum_mem fun i _ => ?_
  rw [d.2, add_sub_cancel_left]
  exact q.mul_mem_right _ (hF i)

end PowerSeriesDerivation

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.PowerSeriesDerivation Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.AssociatedParameterSystems in
theorem markedElkikIdealNotLeOfRegularSnc : MarkedElkikIdealNotLeOfRegularSnc.{u} := by
  classical
  intro κ _ _ m₀ N B _ φ hφ c col hcol Q _ hreg hsnc I hle
  have hnoe : IsNoetherianRing (PolynomialRingOverPowerSeries κ m₀ N) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.RegularPolynomialPowerSeriesRings.isNoetherianAndRegularPolynomialRings κ m₀ N).1
  let x : Fin c → PolynomialRingOverPowerSeries κ m₀ N := fun i => MvPolynomial.X (col i)
  have hxQ : ∀ i ∈ I, φ (x i) ∈ Q := fun i hi =>
    hle (Ideal.mem_sup_right (Ideal.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩))
  set q := Q.comap φ
  let P := Localization.AtPrime q
  let BQ := Localization.AtPrime Q
  let ψ : P →+* BQ := Localization.localRingHom q Q φ rfl
  have hψ : ∀ r, ψ (algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P r) = algebraMap B BQ (φ r) :=
    fun r => Localization.localRingHom_to_map _ _ _ _ r
  let Ik : Ideal P := (RingHom.ker φ).map (algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P)
  have hkq : RingHom.ker φ ≤ q := fun r hr => by
    change φ r ∈ Q; rw [(RingHom.mem_ker).1 hr]; exact Q.zero_mem
  have hI : Ik ≤ maximalIdeal P := by rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hkq
  have hregB0 : IsRegularLocalRing BQ := hsnc.1
  have : IsRegularLocalRing (P ⧸ Ik) := IsRegularLocalRing.of_ringEquiv (JacobianCriterion.localizationAtPrimeQuotientKerEquiv φ hφ Q).symm
  obtain ⟨n, f, hf, hl⟩ := exists_span_eq_linearIndependent_toCotangent Ik hI
  have hf0 : ∀ i, ψ (f i) = 0 := fun i => by
    have h0 : (f i : P) ∈ Ik := hf ▸ Ideal.subset_span ⟨i, rfl⟩
    have h1 : (f i : P) ∈ (RingHom.ker φ).map (algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P) := h0
    rw [← JacobianCriterion.ker_localRingHom_eq_map_ker φ hφ Q] at h1
    exact (RingHom.mem_ker).1 h1
  let m := I.card
  let σ : Fin m → Fin c := fun i => (I.equivFin.symm i).1
  have hσ : Function.Injective σ := fun i i' h => I.equivFin.symm.injective (Subtype.ext h)
  have hσI : ∀ i, σ i ∈ I := fun i => (I.equivFin.symm i).2
  have hym : ∀ i, algebraMap B BQ (φ (x (σ i))) ∈ maximalIdeal BQ := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff BQ Q _).2 (hxQ _ (hσI i))
  obtain ⟨hregB, nz, z, k, hz, hk, hassoc⟩ := exists_isRegularParameterSystem_associated_of_isSnc (fun j => algebraMap B BQ (φ (x j))) σ hσ hym hsnc
  let w : Fin m → P := fun i => algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P (x (σ i))
  have hxq : ∀ i, x (σ i) ∈ q := fun i => (show φ (x (σ i)) ∈ Q from hxQ _ (hσI i))
  have hw : ∀ i, w i ∈ maximalIdeal P := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff P q _).2 (hxq i)
  have hy : LinearIndependentCotangent (fun i => ψ (w i)) := isCotangentLinearIndependent_of_associated z hz k hk _ fun i => by
    show Associated _ (ψ (algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P (x (σ i)))); rw [hψ]; exact hassoc i
  have hind := isCotangentLinearIndependent_append_of_map_eq_zero ψ (fun i => (f i : P)) w ((linearIndependent_toCotangent_iff _ (fun i => (f i).2)).1 hl) hf0 hw hy
  have hfI : ∀ i, ∃ xx : RingHom.ker φ × q.primeCompl,
      (f i : P) * algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P xx.2 = algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P xx.1 := fun i =>
    (IsLocalization.mem_map_algebraMap_iff q.primeCompl P).1 (show (f i : P) ∈ Ik from hf ▸ Ideal.subset_span ⟨i, rfl⟩)
  choose xx hxx using hfI
  let F : Fin n → PolynomialRingOverPowerSeries κ m₀ N := fun i => (xx i).1
  have hFq : ∀ i, F i ∈ q := fun i => hkq (xx i).1.2
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (RingHom.ker φ) : (RingHom.ker φ).FG)
  have hsp : Ik = (Ideal.span (Set.range F)).map (algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P) := by
    refine le_antisymm (hf.symm.le.trans (Ideal.span_le.2 ?_)) (Ideal.map_mono (Ideal.span_le.2 ?_))
    · rintro _ ⟨i, rfl⟩
      have := Ideal.mem_map_of_mem (algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P)
        (Ideal.subset_span ⟨i, rfl⟩ : F i ∈ Ideal.span (Set.range F))
      rw [← hxx i, Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units P (xx i).2)] at this
      exact this
    · rintro _ ⟨i, rfl⟩; exact (xx i).1.2
  have hg : ∀ gg : G, ∃ mm ∈ q.primeCompl, mm * (gg : PolynomialRingOverPowerSeries κ m₀ N) ∈ Ideal.span (Set.range F) := fun gg =>
    (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl P _ _).1
      (hsp ▸ Ideal.mem_map_of_mem _ (hG ▸ Ideal.subset_span gg.2))
  choose mm hmm hmm' using hg
  have hh : ∀ gg ∈ RingHom.ker φ, (∏ gg, mm gg) * gg ∈ Ideal.span (Set.range F) := fun gg hgg => by
    rw [← hG] at hgg
    refine Submodule.span_induction (fun gg hgg => ?_) (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hgg
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨gg, hgg⟩ : G)), mul_comm (mm _), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hmm' ⟨gg, hgg⟩)
    · rw [mul_add]; exact Ideal.add_mem _ ha hb
    · rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ ha
  have hhq : (∏ gg, mm gg) ∉ q := q.primeCompl.prod_mem fun gg _ => hmm gg
  let S : Set (Fin m₀ ⊕ Fin N) := Sum.inr '' (col '' (I : Set (Fin c)))
  rcases Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition.exists_det_not_mem_or_exists_relation_mem q n (fun i (k : {k : Fin m₀ ⊕ Fin N // k ∉ S}) => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k.1).1 (F i)) with
    ⟨s, hs⟩ | ⟨a, ⟨j, hj⟩, ha⟩
  · have hmemE : (∏ gg, mm gg) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N ∘ fun j => (s j).1) F ∈ elkikIdealOutside (RingHom.ker φ) S :=
      Ideal.subset_span ⟨n, F, fun j => (s j).1, _, fun i => (xx i).1.2, hh, fun j => (s j).2, rfl⟩
    have hmem : (∏ gg, mm gg) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N ∘ fun j => (s j).1) F ∈ q :=
      hle (Ideal.mem_sup_left (Ideal.mem_map_of_mem φ hmemE))
    exact hs (((inferInstance : q.IsPrime).mem_or_mem hmem).resolve_left hhq)
  · let b : Fin m → PolynomialRingOverPowerSeries κ m₀ N := fun i => ∑ j, a j * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N (Sum.inr (col (σ i)))).1 (F j)
    set y := ∑ i, a i * F i - ∑ i, b i * x (σ i) with hy'
    have hyq : y ∈ q := q.sub_mem (q.sum_mem fun i _ => q.mul_mem_left _ (hFq i))
      (q.sum_mem fun i _ => q.mul_mem_left _ (hxq i))
    have hdy : ∀ k, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 y ∈ q := fun k => by
      have h1 := intDerivation_sum_mul_sub_sum_mul_mem (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k) q a F hFq
      have h2 := intDerivation_sum_mul_sub_sum_mul_mem (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k) q b (fun i => x (σ i)) hxq
      have h3 : ∑ i, a i * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (F i) -
          ∑ i, b i * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (x (σ i)) ∈ q := by
        by_cases hkS : k ∈ S
        · obtain ⟨_, ⟨i0, hi0, rfl⟩, rfl⟩ := hkS
          have hi1 : σ (I.equivFin ⟨i0, hi0⟩) = i0 := by simp only [σ, Equiv.symm_apply_apply]
          have h4 : ∑ i, b i * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N (Sum.inr (col i0))).1 (x (σ i)) = b (I.equivFin ⟨i0, hi0⟩) := by
            rw [Finset.sum_eq_single (I.equivFin ⟨i0, hi0⟩)]
            · rw [hi1]; simp only [x, pderivOverPowerSeries_X, if_true, mul_one]
            · intro i _ hi
              simp only [x, pderivOverPowerSeries_X]
              rw [if_neg, mul_zero]
              intro h5
              exact hi (hσ ((hcol (Sum.inr.inj h5)).symm.trans hi1.symm))
            · simp
          rw [h4]
          simp only [b, hi1, sub_self]
          exact q.zero_mem
        · have h4 : ∑ i, b i * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (x (σ i)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            simp only [x, pderivOverPowerSeries_X]
            rw [if_neg, mul_zero]
            rintro rfl
            exact hkS ⟨_, ⟨σ i, Finset.mem_coe.2 (hσI i), rfl⟩, rfl⟩
          rw [h4, sub_zero]
          exact ha ⟨k, hkS⟩
      have h5 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 y =
          ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (∑ i, a i * F i) - ∑ i, a i * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (F i)) -
          ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (∑ i, b i * x (σ i)) - ∑ i, b i * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (x (σ i))) +
          (∑ i, a i * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (F i) - ∑ i, b i * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m₀ N k).1 (x (σ i))) := by
        rw [hy', map_sub]; ring
      rw [h5]
      exact q.add_mem (q.sub_mem h1 h2) h3
    obtain ⟨t, ht, hty⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.weakJacobianOverPowerSeriesPolyCharZero κ m₀ N q y hyq hdy
    let r : Fin (n + m) → P := Fin.append (fun i => algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P (a i * (xx i).2))
      (fun i => - algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P (b i))
    have h1 : (∑ i, r i * Fin.append (fun i => (f i : P)) w i) ∈ maximalIdeal P ^ 2 := by
      have h2 : algebraMap (PolynomialRingOverPowerSeries κ m₀ N) P (t * y) ∈ maximalIdeal P ^ 2 := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hty
      rw [map_mul, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units P (⟨t, ht⟩ : q.primeCompl))] at h2
      convert h2 using 1
      rw [Fin.sum_univ_add, hy', map_sub, map_sum, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [r, Fin.append_left, map_mul, F]
        rw [← hxx i]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [r, Fin.append_right, map_mul, w]
        ring
    have h4 := hind.2 r h1 (Fin.castAdd m j)
    simp only [r, Fin.append_left] at h4
    have h5 : a j * (xx j).2 ∈ q := (IsLocalization.AtPrime.to_map_mem_maximal_iff P q _).1 h4
    rcases (inferInstance : q.IsPrime).mem_or_mem h5 with h6 | h6
    · exact hj h6
    · exact (xx j).2.2 h6

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
