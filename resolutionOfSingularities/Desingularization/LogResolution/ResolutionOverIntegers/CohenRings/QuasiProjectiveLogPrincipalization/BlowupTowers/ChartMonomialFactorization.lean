import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialChartFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartChangeNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e mt : ℕ} (sb : Fin e → Λ) (tb : Fin mt → Λ) (φ : Λ →+* Λ)

theorem monomialEqProdChartCoordMulUnit (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogCoordIsUnitOrPrime Λ) : MonomialEqProdChartCoordMulUnit Λ p κ red sb tb φ := by
  classical
  intro hB K _ _ _ π U c R hR _ m hm
  have hAle : c.A ≤ R := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB).spec_iff.1 hR).2.1
  set x : Fin c.n → K := fun i => ((c.xA i : c.A) : K) with hx
  obtain ⟨hmR, hm0, hmπ⟩ := hm
  have hg : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) = ∏ i, x i ^ c.C.α i := by
    simp [hx]
  have hgπ : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ π R := by
    rw [c.pi R hR]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨-, N, hN⟩ := hmπ hgπ
  have hN' : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ^ N ∈ Submodule.span R ({m} : Set K) := hN
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hN'
  let L₀ : List (Fin c.n) := (List.finRange c.n).flatMap (fun i => List.replicate (c.C.α i * N) i)
  have hL₀ : (L₀.map x).prod = (∏ i, x i ^ c.C.α i) ^ N := by
    rw [← Finset.prod_pow]
    simp_rw [← pow_mul]
    rw [Fin.prod_univ_def]
    simp only [L₀, List.map_flatMap, List.map_replicate]
    have key : ∀ l : List (Fin c.n), (l.flatMap fun a => List.replicate (c.C.α a * N) (x a)).prod =
        (l.map fun a => x a ^ (c.C.α a * N)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih, List.prod_replicate]
    exact key _
  have hαL₀ : ∀ i ∈ L₀, c.C.α i ≠ 0 := by
    intro i hi
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hi
    obtain ⟨hn, rfl⟩ := List.mem_replicate.1 ha
    exact left_ne_zero_of_mul hn
  have e : (r : K) * m = (L₀.map x).prod := by
    rw [hL₀, ← hg, ← hr]; rfl
  obtain ⟨u, hu, L', hL', hmu⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.exists_eq_unit_mul_sublist_prod_of_dvd x (fun i => hAle (c.xA i).2) L₀
    (fun i hi => hP K p π U c R hR i (hαL₀ i hi)) m hmR hm0 r r.2 e
  refine ⟨fun l => L'.count l, u, hu.1, hu, fun l hl => List.count_eq_zero_of_not_mem (fun hlL => ?_), ?_⟩
  · exact hαL₀ l (hL' l hlL) (c.C.α_zero l hl)
  · rw [hmu, mul_comm, Finset.prod_list_map_count]
    congr 1
    refine Finset.prod_subset (Finset.subset_univ _) (fun l _ hl => ?_)
    rw [List.count_eq_zero_of_not_mem (fun h => hl (List.mem_toFinset.2 h)), pow_zero]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
