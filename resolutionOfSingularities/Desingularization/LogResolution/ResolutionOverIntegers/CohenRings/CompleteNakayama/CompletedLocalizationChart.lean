import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.AdicCompletion.Noetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

noncomputable def adicIdeal {p n : ℕ} {S T : Type*} [CommRing S] [CommRing T] (C : StrictLogChart p n S) (ι : S →+* T) : Ideal T :=
  Ideal.span {(p : T), ι C.monomial}

structure IsCompletedLocalization {p n : ℕ} {S : Type*} [CommRing S] (C : StrictLogChart p n S) (h : S) (T : Type*) [CommRing T]
    (ι : S →+* T) : Prop where
  unit : IsUnit (ι h)
  complete : IsAdicComplete (adicIdeal C ι) T
  surj : ∀ (m : ℕ) (a : T), ∃ (s : S) (k : ℕ), a * ι h ^ k - ι s ∈ adicIdeal C ι ^ m
  inj : ∀ (m : ℕ) (s : S), ι s ∈ adicIdeal C ι ^ m → ∃ k : ℕ, h ^ k * s ∈ C.completionIdeal ^ m

universe u

def CompletedLocalizationIsChart (p : ℕ) : Prop :=
  ∀ (n : ℕ) (S T : Type u) [CommRing S] [CommRing T] (C : StrictLogChart p n S) (h : S) (ι : S →+* T),
    IsCompletedLocalization C h T ι → IsNoetherianRing T →
    ∃ C' : StrictLogChart p n T, C'.τ = ι.comp C.τ ∧ C'.xs = C.xs ∧ C'.α = C.α ∧ C'.g = ι C.g

namespace CompletedChartLocalization

theorem span_pair_pow_le_span_pair_pow {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    Ideal.span {a, b} ^ m ≤ Ideal.span {a, b ^ m} := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span (by simp)
  | succ m ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span']
    refine Ideal.span_le.mpr ?_
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [← pow_succ]; exact Ideal.subset_span (by simp)

theorem mem_of_isUnit_mul {R : Type*} [CommRing R] {u a : R} (hu : IsUnit u) {K : Ideal R}
    (h : u * a ∈ K) : a ∈ K := by
  obtain ⟨v, rfl⟩ := hu
  have := K.mul_mem_left (↑v⁻¹ : R) h
  rwa [← mul_assoc, Units.inv_mul, one_mul] at this

theorem pow_sub_pow_mem_of_sub_mem {R : Type*} [CommRing R] {u v : R} {K : Ideal R} (h : u - v ∈ K) (k : ℕ) :
    u ^ k - v ^ k ∈ K := by
  obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow u v k
  rw [hw]; exact K.mul_mem_right w h

theorem sub_pow_sub_sub_pow_mem_span_prime {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (u v : R) :
    (u - v) ^ p - (u ^ p - v ^ p) ∈ Ideal.span {(p : R)} := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp v (u - v)
  rw [add_sub_cancel] at hr
  have : (u - v) ^ p - (u ^ p - v ^ p) = (p : R) * (-(v * (u - v) * r)) := by rw [hr]; ring
  rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem monomial_map {p : ℕ} {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {d : ℕ} (t : Fin d → A)
    (α : Fin d → Fin p) : NilpotentLifting.monomial (fun i => f (t i)) α = f (NilpotentLifting.monomial t α) := by
  simp only [NilpotentLifting.monomial, map_prod, map_pow]

section
variable {p n : ℕ} {S T : Type*} [CommRing S] [CommRing T] {C : StrictLogChart p n S} {h : S} {ι : S →+* T}

theorem natCast_mem_adicIdeal : (p : T) ∈ adicIdeal C ι := Ideal.subset_span (by simp)

theorem monomial_mem_adicIdeal : ι C.monomial ∈ adicIdeal C ι := Ideal.subset_span (by simp)

theorem span_natCast_le_adicIdeal : Ideal.span {(p : T)} ≤ adicIdeal C ι := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr natCast_mem_adicIdeal)

theorem map_mem_adicIdeal_pow {m : ℕ} {s : S} (hs : s ∈ C.completionIdeal ^ m) : ι s ∈ adicIdeal C ι ^ m := by
  have := Ideal.mem_map_of_mem ι hs
  rwa [Ideal.map_pow, StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast] at this

theorem adicIdeal_pow_le_span_monomial_pow (m : ℕ) : adicIdeal C ι ^ m ≤ Ideal.span {(p : T), ι C.monomial ^ m} := span_pair_pow_le_span_pair_pow _ _ m

theorem map_mem_span_pair {a b : S} {s : S} (hs : s ∈ Ideal.span {a, b}) : ι s ∈ Ideal.span {ι a, ι b} := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hs
  exact Ideal.mem_span_pair.mpr ⟨ι u, ι v, by simp only [map_add, map_mul]⟩

theorem mem_of_forall_mem_sup_adicIdeal_pow (hL : IsCompletedLocalization C h T ι) [IsNoetherianRing T] (J : Ideal T) (a : T)
    (ha : ∀ m : ℕ, a ∈ J ⊔ adicIdeal C ι ^ m) : a ∈ J := by
  haveI := hL.complete
  have hjac := IsAdicComplete.le_jacobson (adicIdeal C ι)
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := T ⧸ J) (adicIdeal C ι) hjac
  have hmem : (Ideal.Quotient.mk J a : T ⧸ J) ∈ (⨅ i : ℕ, adicIdeal C ι ^ i • ⊤ : Submodule T (T ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨j, hj, b, hb, hjb⟩ := Submodule.mem_sup.mp (ha i)
    have e : Ideal.Quotient.mk J a = b • (1 : T ⧸ J) := by
      rw [← hjb, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
    rw [e]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

theorem exists_sub_mem_sup_adicIdeal_pow_of_cauchy (hL : IsCompletedLocalization C h T ι) (J : Ideal T) (f : ℕ → T)
    (hf : ∀ m, f (m + 1) - f m ∈ J ⊔ adicIdeal C ι ^ m) : ∃ a, ∀ m, a - f m ∈ J ⊔ adicIdeal C ι ^ m := by
  haveI := hL.complete
  have hd : ∀ m, ∃ j ∈ J, ∃ d ∈ adicIdeal C ι ^ m, j + d = f (m + 1) - f m := fun m => Submodule.mem_sup.mp (hf m)
  choose jj hjj dd hdd hjd using hd
  let g : ℕ → T := fun m => f 0 + ∑ k ∈ Finset.range m, dd k
  have hgf : ∀ m, g m - f m ∈ J := by
    intro m
    have e1 : f m - f 0 = ∑ k ∈ Finset.range m, (f (k + 1) - f k) := (Finset.sum_range_sub f m).symm
    have e2 : g m - f m = -∑ k ∈ Finset.range m, jj k := by
      simp only [g]
      have : ∑ k ∈ Finset.range m, (f (k + 1) - f k) = ∑ k ∈ Finset.range m, jj k + ∑ k ∈ Finset.range m, dd k := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => (hjd k).symm
      linear_combination -e1 - this
    rw [e2]; exact J.neg_mem (J.sum_mem fun k _ => hjj k)
  have hcau : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (adicIdeal C ι ^ m • ⊤ : Submodule T T)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have : g m - g n = -∑ k ∈ Finset.Ico m n, dd k := by
      simp only [g]; rw [Finset.sum_Ico_eq_sub _ hmn]; ring
    rw [this]
    exact neg_mem (Ideal.sum_mem _ fun k hk =>
      Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1 (hdd k))
  obtain ⟨L, hL'⟩ := IsPrecomplete.prec inferInstance hcau
  refine ⟨L, fun m => ?_⟩
  have h1 := hL' m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  have : L - f m = (g m - f m) + -(g m - L) := by ring
  rw [this]
  exact Submodule.add_mem_sup (hgf m) (neg_mem h1)

end
end CompletedChartLocalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
