import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialTeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullInChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalOfMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.MonomialExpansionMinimalExponents
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
namespace VanishingLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_mul {R : Subalgebra Λ K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (R : Subalgebra Λ K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra Λ K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem isUnitIn_prod {R : Subalgebra Λ K} {ι : Type*} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, IsUnitIn R (g i)) :
    IsUnitIn R (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnitIn_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem exists_common_denominator_of_mem_localizationAt (A : Subalgebra Λ K) (q : Ideal A) (hq : q.IsPrime) {ι : Type*} (s : Finset ι) (g : ι → K)
    (hg : ∀ i ∈ s, g i ∈ localizationAt A q) : ∃ D : A, D ∉ q ∧ ∀ i ∈ s, ∃ a : A, (a : K) = (D : K) * g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun h => hq.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | insert i₀ s hi ih =>
    obtain ⟨D, hD, hDs⟩ := ih fun i hi' => hg i (Finset.mem_insert_of_mem hi')
    obtain ⟨a', b', hb', hfab⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.exists_mul_eq_of_mem_localizationAt A q hq (hg i₀ (Finset.mem_insert_self _ _))
    refine ⟨D * b', fun h => (hq.mem_or_mem h).elim hD hb', fun i hi' => ?_⟩
    rcases Finset.mem_insert.1 hi' with rfl | hi'
    · exact ⟨D * a', by push_cast; rw [← hfab]; ring⟩
    · obtain ⟨a, ha⟩ := hDs i hi'
      exact ⟨b' * a, by push_cast; rw [ha]; ring⟩

theorem exists_monomial_expansion_minimalElements {R : Subalgebra Λ K} {r : ℕ} (x : Fin r → K) (hx : ∀ i, x i ∈ R) (f : K)
    (hfm : f ∈ monomialIdeal R x (exponentUpperSet R x f)) (ms : Finset (Fin r → ℕ))
    (hms : (ms : Set (Fin r → ℕ)) = minimalElements (exponentUpperSet R x f)) :
    ∃ cf : (Fin r → ℕ) → K, (∀ b ∈ ms, cf b ∈ R) ∧ f = ∑ b ∈ ms, monomial x b * cf b := by
  classical
  have h1 : f ∈ spanIn R (monomial x '' (ms : Set (Fin r → ℕ))) := by
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.monomialIdeal_subset_spanIn (fun a ha => ?_) hfm
    obtain ⟨b, hb, hba⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SpanBounds.exists_minimalElements_le ha
    have hbm : monomial x b ∈ monomial x '' (ms : Set (Fin r → ℕ)) :=
      Set.mem_image_of_mem _ (show b ∈ (ms : Set (Fin r → ℕ)) by rw [hms]; exact hb)
    refine Submodule.span_mono (Set.singleton_subset_iff.2 hbm) (Submodule.mem_span_singleton.2 ?_)
    have hmR : monomial x (a - b) ∈ R := by
      unfold monomial; exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _
    refine ⟨⟨monomial x (a - b), hmR⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show monomial x (a - b) * monomial x b = monomial x a
    unfold monomial
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Pi.sub_apply, Nat.sub_add_cancel (hba i)]
  obtain ⟨l, hl, hlf⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 h1
  refine ⟨fun b => (l b : K), fun b _ => (l b).2, ?_⟩
  have hs : l.support ⊆ ms := Finset.coe_subset.1 ((Finsupp.mem_supported R l).1 hl)
  rw [← hlf, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l hs _ (fun b _ => by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Subalgebra.smul_def]
  simp only [smul_eq_mul]
  ring

def fiberSum {r n : ℕ} (e : Fin r → Fin n) (b : Fin r → ℕ) : Fin n → ℕ := fun i => ∑ l, if e l = i then b l else 0

theorem prod_pow_fiberSum {M : Type*} [CommMonoid M] {r n : ℕ} (e : Fin r → Fin n) (b : Fin r → ℕ) (y : Fin n → M) :
    ∏ i, y i ^ fiberSum e b i = ∏ l, y (e l) ^ b l := by
  classical
  unfold fiberSum
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_eq_single (e l)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem fiberSum_apply_of_injective {r n : ℕ} {e : Fin r → Fin n} (he : Function.Injective e) (b : Fin r → ℕ) (l : Fin r) :
    fiberSum e b (e l) = b l := by
  classical
  unfold fiberSum
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'; simp [he.ne hl']
  · simp

theorem fiberSum_injective {r n : ℕ} {e : Fin r → Fin n} (he : Function.Injective e) {b b' : Fin r → ℕ}
    (h : fiberSum e b = fiberSum e b') : b = b' :=
  funext fun l => by rw [← fiberSum_apply_of_injective he b l, ← fiberSum_apply_of_injective he b' l, h]

theorem exists_eq_of_fiberSum_ne_zero {r n : ℕ} (e : Fin r → Fin n) (b : Fin r → ℕ) (i : Fin n) (h : fiberSum e b i ≠ 0) :
    ∃ l, e l = i := by
  by_contra hn
  push Not at hn
  exact h (Finset.sum_eq_zero fun l _ => by simp [hn l])

theorem monomial_eq_mul_prod_pow_fiberSum {r n : ℕ} (x : Fin r → K) (e : Fin r → Fin n) (w : Fin r → K) (y : Fin n → K)
    (hxw : ∀ l, x l = w l * y (e l)) (b : Fin r → ℕ) :
    monomial x b = (∏ l, w l ^ b l) * ∏ i, y i ^ fiberSum e b i := by
  unfold monomial
  rw [prod_pow_fiberSum]
  simp_rw [hxw, mul_pow]
  rw [Finset.prod_mul_distrib]
end

end VanishingLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
