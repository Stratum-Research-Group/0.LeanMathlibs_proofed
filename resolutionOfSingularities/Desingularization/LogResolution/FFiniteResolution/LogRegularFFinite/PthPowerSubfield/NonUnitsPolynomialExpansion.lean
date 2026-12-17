import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.TorusFamilies.GeneratorProducts
import Desingularization.LogResolution.TorusFamilies.CharacterMonomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Desingularization.LogResolution.TorusFamilies.TorificCharts
import Desingularization.LogResolution.TorusFamilies.LaurentMonomialUnit
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

section
variable {T : Type*} [CommRing T]

theorem sum_range_mul_eq_sum_sum (p N : ℕ) (F : ℕ → T) :
    ∑ n ∈ Finset.range (p * N), F n = ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range p, F (p * m + l) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

variable (p : ℕ) [hp : Fact p.Prime] [CharP T p]

theorem sum_mul_sum_pow_eq_sum_range_mul_pow {d : ℕ} (N : ℕ) (ν : T) (w : Fin d → T) (a : Fin p → (Fin d → Fin p) → ℕ → T) :
    ∑ l : Fin p, ∑ β : Fin d → Fin p, ν ^ (l : ℕ) * (∏ j, w j ^ (β j : ℕ)) *
        (∑ m ∈ Finset.range N, a l β m * ν ^ m) ^ p =
      ∑ n ∈ Finset.range (p * N), (∑ β : Fin d → Fin p, (∏ j, w j ^ (β j : ℕ)) *
        a ⟨n % p, Nat.mod_lt _ hp.out.pos⟩ β (n / p) ^ p) * ν ^ n := by
  rw [sum_range_mul_eq_sum_sum]
  have h1 : ∀ m ∈ Finset.range N, ∑ l ∈ Finset.range p, (∑ β : Fin d → Fin p, (∏ j, w j ^ (β j : ℕ)) *
        a ⟨(p * m + l) % p, Nat.mod_lt _ hp.out.pos⟩ β ((p * m + l) / p) ^ p) * ν ^ (p * m + l) =
      ∑ l : Fin p, ∑ β : Fin d → Fin p, ν ^ (l : ℕ) * (∏ j, w j ^ (β j : ℕ)) * (a l β m ^ p * ν ^ (p * m)) := by
    intro m _
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl1 : (p * m + (l : ℕ)) % p = l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]
    have hl2 : (p * m + (l : ℕ)) / p = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt l.2, zero_add]
    have hfin : (⟨(p * m + (l : ℕ)) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) = l := Fin.ext hl1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hfin, hl2, pow_add]
    ring
  rw [Finset.sum_congr rfl h1]
  have hL : ∀ l : Fin p, ∀ β : Fin d → Fin p, ν ^ (l : ℕ) * (∏ j, w j ^ (β j : ℕ)) *
        (∑ m ∈ Finset.range N, a l β m * ν ^ m) ^ p =
      ∑ m ∈ Finset.range N, ν ^ (l : ℕ) * (∏ j, w j ^ (β j : ℕ)) * (a l β m ^ p * ν ^ (p * m)) := by
    intro l β
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm m p]
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => hL l β]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm)).symm
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_polynomial_eq_eval₂_of_mem_adjoin (i : K →ₐ[k] K') (R₀ : Subalgebra k K) (ν : K') {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν})) :
    ∃ P : Polynomial K, (∀ n, P.coeff n ∈ R₀) ∧ x = P.eval₂ (i : K →+* K') ν := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · refine ⟨Polynomial.C r, fun n => ?_, by simp⟩
      rw [Polynomial.coeff_C]; split_ifs
      · exact hr
      · exact R₀.zero_mem
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨Polynomial.X, fun n => ?_, by simp⟩
      rw [Polynomial.coeff_X]; split_ifs
      · exact R₀.one_mem
      · exact R₀.zero_mem
  | algebraMap c =>
    refine ⟨Polynomial.C (algebraMap k K c), fun n => ?_, by simp⟩
    rw [Polynomial.coeff_C]; split_ifs
    · exact R₀.algebraMap_mem c
    · exact R₀.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun n => by rw [Polynomial.coeff_add]; exact R₀.add_mem (hP n) (hQ n), by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun n => ?_, by simp [Polynomial.eval₂_mul]⟩
    rw [Polynomial.coeff_mul]
    exact R₀.sum_mem fun x _ => R₀.mul_mem (hP _) (hQ _)

theorem eval₂_eq_sum_range_coeff (i : K →ₐ[k] K') (ν : K') (P : Polynomial K) (N : ℕ) (hN : P.natDegree < N) :
    P.eval₂ (i : K →+* K') ν = ∑ n ∈ Finset.range N, i (P.coeff n) * ν ^ n :=
  Polynomial.eval₂_eq_sum_range' _ hN _

theorem sum_mem_nonUnits (hb : LocalizationAxioms k) {S : Subalgebra k K'} (hloc : IsLocalSubring S) {ι : Type*} (s : Finset ι) (f : ι → K')
    (h : ∀ j ∈ s, f j ∈ Desingularization.LogRegularModels.nonUnits S) : ∑ j ∈ s, f j ∈ Desingularization.LogRegularModels.nonUnits S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HomogeneousLogCoords.zero_mem_nonUnits S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact HomogeneousLogCoords.add_mem_nonUnits hb hloc (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem prod_cons_pow {p d : ℕ} (ν : K') (w : Fin d → K') (γ : Fin (d + 1) → Fin p) :
    ∏ j, (Fin.cons ν w : Fin (d + 1) → K') j ^ (γ j : ℕ) = ν ^ (γ 0 : ℕ) * ∏ j : Fin d, w j ^ (γ j.succ : ℕ) := by
  rw [Fin.prod_univ_succ]; simp

theorem sum_eq_sum_sum_cons {p d : ℕ} (F : (Fin (d + 1) → Fin p) → K') :
    ∑ γ, F γ = ∑ l : Fin p, ∑ β : Fin d → Fin p, F (Fin.cons l β) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin p)) (fun x => F (Fin.cons x.1 x.2)) F
    (fun x => rfl)).symm

theorem isUnitIn_mul {S : Subalgebra k K'} {a b : K'} (ha : Desingularization.LogRegularModels.IsUnitIn S a) (hb : Desingularization.LogRegularModels.IsUnitIn S b) : Desingularization.LogRegularModels.IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (S : Subalgebra k K') : Desingularization.LogRegularModels.IsUnitIn S 1 := ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩

theorem isUnitIn_prod (S : Subalgebra k K') {ι : Type*} (s : Finset ι) (e : ι → K') (h : ∀ j ∈ s, Desingularization.LogRegularModels.IsUnitIn S (e j)) :
    Desingularization.LogRegularModels.IsUnitIn S (∏ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one S
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section
variable (p : ℕ) [hp : Fact p.Prime] [CharP K' p] (hb : LocalizationAxioms k) (i : K →ₐ[k] K') (R₀ : Subalgebra k K)
  (S : Subalgebra k K') (ν : K') {d : ℕ} (W : Fin d → K)
  (hloc0 : IsLocalSubring R₀) (hlocS : IsLocalSubring S) (hmap : R₀.map i ≤ S) (hν : Desingularization.LogRegularModels.IsUnitIn S ν)
  (hU : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
    (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n)))
  (hgen : ∀ f ∈ S, ∃ n ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}),
    ∃ e ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}), Desingularization.LogRegularModels.IsUnitIn S e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits S)
  (hW : IsResidueFieldPBasis p R₀ W)

include hmap in
theorem map_mem {a : K} (ha : a ∈ R₀) : i a ∈ S := hmap ⟨a, ha, rfl⟩

include hmap hU in
theorem map_mem_nonUnits {a : K} (ha : a ∈ Desingularization.LogRegularModels.nonUnits R₀) : i a ∈ Desingularization.LogRegularModels.nonUnits S := by
  refine ⟨map_mem i R₀ S hmap ha.1, fun h => ha.2 ?_⟩
  have h1 := (hU {0} (fun _ => a) (fun _ => ha.1)).1 (by simpa using h)
  obtain ⟨n, -, hn⟩ := h1
  exact hn

include hmap hU hb hlocS hν in
theorem sum_map_mul_pow_mem_nonUnits (s : Finset ℕ) (a : ℕ → K) (ha : ∀ n ∈ s, a n ∈ Desingularization.LogRegularModels.nonUnits R₀) :
    ∑ n ∈ s, i (a n) * ν ^ n ∈ Desingularization.LogRegularModels.nonUnits S := by
  refine sum_mem_nonUnits hb hlocS s _ fun n hn => ?_
  rw [mul_comm]
  exact HomogeneousLogCoords.mul_mem_nonUnits hb hlocS (S.pow_mem hν.1 n) (map_mem_nonUnits i R₀ S ν hmap hU (ha n hn))

include hmap hν hW in
theorem prod_cons_pow_mem (γ : Fin (d + 1) → Fin p) :
    ∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ) ∈ S := by
  rw [prod_cons_pow]
  refine S.mul_mem (S.pow_mem hν.1 _) (S.prod_mem fun j _ => S.pow_mem ?_ _)
  exact map_mem i R₀ S hmap (hW.1 j)

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (p : ℕ) [hp : Fact p.Prime] [CharP K' p] (hb : LocalizationAxioms k) (i : K →ₐ[k] K') (R₀ : Subalgebra k K)
  (S : Subalgebra k K') (ν : K') {d : ℕ} (W : Fin d → K)
  (hloc0 : IsLocalSubring R₀) (hlocS : IsLocalSubring S) (hmap : R₀.map i ≤ S) (hν : Desingularization.LogRegularModels.IsUnitIn S ν)
  (hU : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
    (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n)))
  (hgen : ∀ f ∈ S, ∃ n ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}),
    ∃ e ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}), Desingularization.LogRegularModels.IsUnitIn S e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits S)
  (hW : IsResidueFieldPBasis p R₀ W)

theorem sum_prod_cons_mul_pow_eq_pow_mul_sum_range (N : ℕ) (c : ℕ → (Fin d → Fin p) → K) (E : K') :
    ∑ γ : Fin (d + 1) → Fin p, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) *
        ((∑ m ∈ Finset.range N, i (c (p * m + (γ 0 : ℕ)) (Fin.tail γ)) * ν ^ m) * E) ^ p =
      E ^ p * ∑ n ∈ Finset.range (p * N),
        i (∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c n β ^ p) * ν ^ n := by
  rw [sum_eq_sum_sum_cons]
  have h1 : ∀ (l : Fin p) (β : Fin d → Fin p),
      (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ ((Fin.cons l β : Fin (d + 1) → Fin p) j : ℕ)) *
        ((∑ m ∈ Finset.range N, i (c (p * m + ((Fin.cons l β : Fin (d + 1) → Fin p) 0 : ℕ))
          (Fin.tail (Fin.cons l β : Fin (d + 1) → Fin p))) * ν ^ m) * E) ^ p =
      E ^ p * (ν ^ (l : ℕ) * (∏ j, i (W j) ^ (β j : ℕ)) *
        (∑ m ∈ Finset.range N, (fun l β m => i (c (p * m + (l : ℕ)) β)) l β m * ν ^ m) ^ p) := by
    intro l β
    rw [prod_cons_pow]
    simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]
    ring
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β _ => h1 l β]
  simp_rw [← Finset.mul_sum]
  rw [sum_mul_sum_pow_eq_sum_range_mul_pow p N ν (fun j => i (W j)) (fun l β m => i (c (p * m + (l : ℕ)) β))]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn : p * (n / p) + n % p = n := Nat.div_add_mod n p
  simp only [hn, map_sum, map_mul, map_prod, map_pow]

include hb hlocS hmap hν hU hgen hW in
theorem exists_sub_sum_mul_pow_mem_nonUnits (f : K') (hf : f ∈ S) : ∃ c : (Fin (d + 1) → Fin p) → K', (∀ γ, c γ ∈ S) ∧
    f - ∑ γ, (∏ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ^ (γ j : ℕ)) * c γ ^ p ∈ Desingularization.LogRegularModels.nonUnits S := by
  obtain ⟨n, hn, e, he, heU, hfe⟩ := hgen f hf
  have he0 : e ≠ 0 := heU.2.1
  have hx : n * e ^ (p - 1) ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ {ν}) :=
    Subalgebra.mul_mem _ hn (Subalgebra.pow_mem _ he _)
  obtain ⟨P, hP, hPx⟩ := exists_polynomial_eq_eval₂_of_mem_adjoin i R₀ ν hx
  choose c hc using fun m => hW.2.1 (P.coeff m) (hP m)
  set N := P.natDegree + 1 with hN
  refine ⟨fun γ => (∑ m ∈ Finset.range N, i (c (p * m + (γ 0 : ℕ)) (Fin.tail γ)) * ν ^ m) * e⁻¹,
    fun γ => ?_, ?_⟩
  · exact S.mul_mem (S.sum_mem fun m _ => S.mul_mem (map_mem i R₀ S hmap ((hc _).1 _)) (S.pow_mem hν.1 m))
      heU.2.2
  · rw [sum_prod_cons_mul_pow_eq_pow_mul_sum_range p i ν W N c e⁻¹]
    set T := ∑ n ∈ Finset.range (p * N), i (∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c n β ^ p) * ν ^ n
    have hpN : P.natDegree < p * N := by
      have : N ≤ p * N := Nat.le_mul_of_pos_left N hp.out.pos
      omega
    have hxs : n * e ^ (p - 1) = ∑ n ∈ Finset.range (p * N), i (P.coeff n) * ν ^ n :=
      hPx.trans (eval₂_eq_sum_range_coeff i ν P _ hpN)
    have herr : n * e ^ (p - 1) - T ∈ Desingularization.LogRegularModels.nonUnits S := by
      rw [hxs, ← Finset.sum_sub_distrib]
      have : ∀ m ∈ Finset.range (p * N), i (P.coeff m) * ν ^ m -
          i (∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c m β ^ p) * ν ^ m =
          i (P.coeff m - ∑ β : Fin d → Fin p, (∏ j, W j ^ (β j : ℕ)) * c m β ^ p) * ν ^ m := by
        intro m _; rw [map_sub, sub_mul]
      rw [Finset.sum_congr rfl this]
      exact sum_map_mul_pow_mem_nonUnits hb i R₀ S ν hlocS hmap hν hU _ _ fun m _ => (hc m).2
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
    have h1 : e⁻¹ * e = 1 := inv_mul_cancel₀ he0
    have h3 : e⁻¹ ^ p * e ^ (p - 1) = e⁻¹ := by
      have : e⁻¹ ^ p = e⁻¹ ^ (p - 1) * e⁻¹ := by rw [← pow_succ, hp1]
      rw [this, mul_right_comm, ← mul_pow, h1, one_pow, one_mul]
    have key : f - e⁻¹ ^ p * T = e⁻¹ * (f * e - n) + e⁻¹ ^ p * (n * e ^ (p - 1) - T) := by
      linear_combination (-f) * h1 - n * h3
    rw [key]
    exact HomogeneousLogCoords.add_mem_nonUnits hb hlocS (HomogeneousLogCoords.mul_mem_nonUnits hb hlocS heU.2.2 hfe)
      (HomogeneousLogCoords.mul_mem_nonUnits hb hlocS (S.pow_mem heU.2.2 p) herr)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis
