import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule Polynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_finite_spanIn_eq {A : Subalgebra k K} {S : Set K} (hA : IsNoetherianRing A) (hS : S ⊆ A) :
    ∃ T ⊆ S, T.Finite ∧ spanIn A T = spanIn A S := by
  let φ := Algebra.linearMap A K
  have hfg : (span A S).FG := by
    have hI : (Submodule.comap φ (span A S)).FG := IsNoetherian.noetherian _
    have hmap : Submodule.map φ (Submodule.comap φ (span A S)) = span A S := by
      rw [Submodule.map_comap_eq, inf_eq_right, span_le]
      intro x hx
      exact ⟨⟨x, hS hx⟩, rfl⟩
    rw [← hmap]
    exact hI.map φ
  obtain ⟨s', hs', he⟩ := (fg_span_iff_fg_span_finset_subset S).1 hfg
  exact ⟨s', hs', s'.finite_toSet, by unfold spanIn; rw [he]⟩

theorem mem_range_algebraMap {A : Subalgebra k K} {y : K} (h : y ∈ A) : y ∈ Set.range (algebraMap A K) :=
  ⟨⟨y, h⟩, rfl⟩

theorem exists_isIntegral_pow_mul_of_isIntegral_localizationAway {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) (hx : IsIntegral (localizationAway A f) x) :
    ∃ N : ℕ, IsIntegral A (f ^ N * x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hc : ∀ i, ∃ n : ℕ, f ^ n * (p.coeff i : K) ∈ A :=
    fun i => (mem_localizationAway_iff hf h0).1 (p.coeff i).2
  choose n hn using hc
  set d := p.natDegree with hd
  let N := (Finset.range (d + 1)).sup n
  let P : K[X] := p.map (algebraMap (localizationAway A f) K)
  have hPd : P.natDegree = d := hp.natDegree_map _
  let q : K[X] := P.scaleRoots (f ^ N)
  refine ⟨N, ?_⟩
  have hqm : q.Monic := (monic_scaleRoots_iff _).2 (hp.map _)
  have hql : q ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, hPd, Polynomial.coeff_map]
    apply mem_range_algebraMap
    rcases lt_trichotomy i d with hi | rfl | hi
    · have hni : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_range.2 (by omega))
      have e : (algebraMap (localizationAway A f) K (p.coeff i)) * (f ^ N) ^ (d - i) =
          (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * (f ^ n i * (p.coeff i : K))) := by
        have h3 : (f ^ N) ^ (d - i) = (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * f ^ n i) := by
          rw [← pow_add, Nat.sub_add_cancel hni, ← pow_succ,
            Nat.sub_add_cancel (by omega : 1 ≤ d - i)]
        rw [h3]
        show (p.coeff i : K) * _ = _
        ring
      rw [e]
      exact mul_mem (pow_mem (pow_mem hf _) _) (mul_mem (pow_mem hf _) (hn i))
    · rw [Nat.sub_self, pow_zero, mul_one]
      have h1 : p.coeff p.natDegree = 1 := hp
      rw [h1, map_one]
      exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]
      exact zero_mem _
  obtain ⟨q', hq', -, hq'm⟩ := Polynomial.lifts_and_degree_eq_and_monic hql hqm
  refine ⟨q', hq'm, ?_⟩
  rw [← Polynomial.eval_map, hq']
  exact scaleRoots_eval₂_eq_zero (p := P) (RingHom.id K) (r := x) (s := f ^ N)
    (by rw [eval₂_id, Polynomial.eval_map]; exact hpx)
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
