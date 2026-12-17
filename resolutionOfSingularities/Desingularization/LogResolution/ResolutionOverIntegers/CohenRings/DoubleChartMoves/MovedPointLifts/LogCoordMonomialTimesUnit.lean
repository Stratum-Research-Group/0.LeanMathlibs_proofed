import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartChangeNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries

universe u

namespace ProductPowCount

theorem prod_map_flatMap_replicate_eq_prod_pow {K : Type*} [CommMonoid K] {n : ℕ} (f : Fin n → K) (α : Fin n → ℕ) :
    (((List.finRange n).flatMap (fun m => List.replicate (α m) m)).map f).prod = ∏ m, f m ^ α m := by
  have key : ∀ l : List (Fin n), ((l.flatMap (fun m => List.replicate (α m) m)).map f).prod =
      (l.map (fun m => f m ^ α m)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih, List.map_replicate, List.prod_replicate]
  rw [key, Fin.prod_univ_def]

theorem prod_map_eq_prod_pow_count {K : Type*} [CommMonoid K] {n : ℕ} (f : Fin n → K) (L : List (Fin n)) :
    (L.map f).prod = ∏ m, f m ^ L.count m := by
  rw [Finset.prod_list_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) (fun m _ hm => ?_)
  rw [List.count_eq_zero.2 (fun h => hm (List.mem_toFinset.2 h)), pow_zero]

end ProductPowCount

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ProductPowCount in
theorem logCoordIsMonomialTimesUnit_of_logCoordIsUnitOrPrime (k : Type u) [CommRing k] [IsLocalRing k] (hCP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogCoordIsUnitOrPrime k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogCoordIsMonomialTimesUnit k := by
  intro K _ _ _ p _ κ _ _ red e mt s t φ _ F₀ _ c₁ c₂ RB h₁ h₂ _ i hi
  have hA : ∀ {A : Subalgebra k K}, RB ∈ spec A → ∀ x ∈ A, x ∈ RB := by
    rintro A ⟨q, -, rfl⟩ x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  set f : Fin c₁.n → K := fun m => ((c₁.xA m : c₁.A) : K) with hfdef
  set g : Fin c₂.n → K := fun m => ((c₂.xA m : c₂.A) : K) with hgdef
  have hf : ∀ m, f m ∈ RB := fun m => hA h₁ _ (c₁.xA m).2
  have hg : ∀ m, g m ∈ RB := fun m => hA h₂ _ (c₂.xA m).2
  have hx₁ : (((∏ m, c₁.xA m ^ c₁.C.α m : c₁.A)) : K) = ∏ m, f m ^ c₁.C.α m := by
    simp [hfdef]
  have hx₂ : (((∏ m, c₂.xA m ^ c₂.C.α m : c₂.A)) : K) = ∏ m, g m ^ c₂.C.α m := by
    simp [hgdef]
  have hmem : (∏ m, f m ^ c₁.C.α m) ∈ spanIn RB {∏ m, g m ^ c₂.C.α m} := by
    rw [← hx₂, ← c₂.pi RB h₂, c₁.pi RB h₁, hx₁]
    exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  rw [Subalgebra.smul_def] at hr
  have hαi : 1 ≤ c₂.C.α i := c₂.C.α_pos i hi
  set rest : K := g i ^ (c₂.C.α i - 1) * ∏ m ∈ Finset.univ.erase i, g m ^ c₂.C.α m with hrest
  have hx₂' : ∏ m, g m ^ c₂.C.α m = rest * g i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hrest]
    conv_lhs => rw [show c₂.C.α i = (c₂.C.α i - 1) + 1 by omega, pow_succ]
    ring
  have hrestR : rest ∈ RB := RB.mul_mem (RB.pow_mem (hg i) _)
    (prod_mem (fun m _ => RB.pow_mem (hg m) _))
  set L : List (Fin c₁.n) := (List.finRange c₁.n).flatMap (fun m => List.replicate (c₁.C.α m) m) with hLdef
  have hLmem : ∀ m ∈ L, c₁.C.α m ≠ 0 := by
    intro m hm
    simp only [hLdef, List.mem_flatMap, List.mem_replicate] at hm
    obtain ⟨m', -, hne, rfl⟩ := hm
    exact hne
  have hL : ∀ m ∈ L, IsUnitIn RB (f m) ∨ Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn RB (f m) :=
    fun m hm => hCP K p F₀.π F₀.X c₁ RB h₁ m (hLmem m hm)
  have hne : ∀ m ∈ L, f m ≠ 0 := fun m hm => by
    rcases hL m hm with h | h
    · exact h.2.1
    · exact h.2.1
  have hprod0 : ∏ m, f m ^ c₁.C.α m ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m _
    by_cases h0 : c₁.C.α m = 0
    · simp [h0]
    · refine pow_ne_zero _ (hne m ?_)
      simp only [hLdef, List.mem_flatMap, List.mem_replicate, List.mem_finRange, true_and]
      exact ⟨m, h0, rfl⟩
  have hgi0 : g i ≠ 0 := by
    intro h0; apply hprod0; rw [← hr, hx₂', h0]; ring
  have heq : ((r : K) * rest) * g i = (L.map f).prod := by
    rw [prod_map_flatMap_replicate_eq_prod_pow, ← hr, hx₂']; ring
  obtain ⟨u, hu, L', hL', hdu⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.exists_eq_unit_mul_sublist_prod_of_dvd f hf L hL (g i) (hg i) hgi0 _
    (RB.mul_mem r.2 hrestR) heq
  refine ⟨fun m => L'.count m, u, hu.1, hu, fun m hm => ?_, ?_⟩
  · refine List.count_eq_zero.2 (fun h => hLmem m (hL' m h) ?_)
    exact c₁.C.α_zero m hm
  · change g i = _
    rw [hdu, prod_map_eq_prod_pow_count, mul_comm]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
