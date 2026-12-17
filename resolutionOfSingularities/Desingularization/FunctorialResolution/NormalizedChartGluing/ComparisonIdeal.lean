import Desingularization.FunctorialResolution.NormalizedChartGluing.DenominatorAlgebra
universe u

namespace Desingularization.FunctorialResolution.NormalizedChartGluing

open Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  {mc : ℕ} (cc : Fin mc → A) {Ch : Type*} (bC : Ch → A) (N : Ch → Set K)

lemma isUnit_algebraMap_of_mem_nonZeroDivisors {b : A} (hb : b ∈ nonZeroDivisors A) : IsUnit (algebraMap A K b) := by
  exact IsLocalization.map_units K ⟨b, hb⟩

lemma generator_mem_span_range (i : Fin mc) : cc i ∈ Ideal.span (Set.range cc) := by
  exact Ideal.subset_span ⟨i, rfl⟩

def comparisonIdeal (hbs : ∀ α, bC α ∈ Ideal.span (Set.range cc)) {r : ℕ} (F : Fin r → Ch) (i : Fin mc) :
    Ideal (chartAlgebra (K := K) cc (cc i)) where
  carrier := {f | ∀ β, (f : K) ∈
    Submodule.span (awaySubalgebra (chartAlgebra (K := K) cc (cc i)) (ratio_mem_chartAlgebra cc (hbs (F β)) (cc i))) (N (F β))}
  add_mem' := fun hf hg β => by simpa using add_mem (hf β) (hg β)
  zero_mem' := fun β => by simp
  smul_mem' := fun c f hf β => by
    simp only [smul_eq_mul, MulMemClass.coe_mul]
    exact mul_mem_span_of_mem (le_awaySubalgebra _ _ c.2) (hf β)

lemma span_ratios_eq_top (hbs : ∀ α, bC α ∈ Ideal.span (Set.range cc)) (hcc : ∀ i, cc i ∈ nonZeroDivisors A) {r : ℕ}
    (F : Fin r → Ch) (hF : ∀ i, cc i ∈ Ideal.span (Set.range (bC ∘ F))) (i : Fin mc) (R : Subalgebra A K)
    (hR : chartAlgebra (K := K) cc (cc i) ≤ R) :
    Ideal.span (Set.range (fun β : Fin r =>
      (⟨ratio (bC (F β)) (cc i), hR (ratio_mem_chartAlgebra cc (hbs (F β)) (cc i))⟩ : R))) = ⊤ := by
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hF i)
  have hu : IsUnit (algebraMap A K (cc i)) := IsLocalization.map_units K ⟨cc i, hcc i⟩
  refine span_eq_top_of_sum_mul_eq_one (R₀ := R) (fun β => ratio (K := K) (bC (F β)) (cc i))
    (fun β => hR (ratio_mem_chartAlgebra cc (hbs (F β)) (cc i))) (fun β => algebraMap A K (c β))
    (fun β => R.algebraMap_mem (c β)) ?_
  have hc' : ∑ β, c β * bC (F β) = cc i := hc
  calc ∑ β, algebraMap A K (c β) * ratio (K := K) (bC (F β)) (cc i)
      = algebraMap A K (∑ β, c β * bC (F β)) * Ring.inverse (algebraMap A K (cc i)) := by
        simp [ratio, map_sum, Finset.sum_mul, mul_assoc]
    _ = 1 := by rw [hc']; exact Ring.mul_inverse_cancel _ hu

lemma adjoin_union_le_denominatorAlgebra (hbs : ∀ α, bC α ∈ Ideal.span (Set.range cc)) (hbn : ∀ α, bC α ∈ nonZeroDivisors A)
    (i : Fin mc) (α β : Ch) {d c₁ c₂ : K} (hd : d ∈ chartAlgebra (K := K) cc (cc i)) (hc₁ : c₁ ∈ chartAlgebra (K := K) cc (cc i))
    (hc₂ : c₂ ∈ chartAlgebra (K := K) cc (cc i)) (h₁ : d = ratio (bC α) (cc i) * c₁) (h₂ : d = ratio (bC β) (cc i) * c₂) :
    Algebra.adjoin A ((chartAlgebra (K := K) cc (bC α) : Set K) ∪ (chartAlgebra (K := K) cc (bC β) : Set K)) ≤
      awaySubalgebra (chartAlgebra (K := K) cc (cc i)) hd := by
  have hα : (chartAlgebra (K := K) cc (bC α) : Set K) ⊆ awaySubalgebra (chartAlgebra (K := K) cc (cc i)) hd := by
    intro x hx
    exact denominatorAlgebra_mono_of_dvd _ (ratio_mem_chartAlgebra cc (hbs α) (cc i)) hd hc₁ h₁
      (chartAlgebra_le_denominatorAlgebra (b₀ := cc i) cc (hbs α) (IsLocalization.map_units K ⟨bC α, hbn α⟩) hx)
  have hβ : (chartAlgebra (K := K) cc (bC β) : Set K) ⊆ awaySubalgebra (chartAlgebra (K := K) cc (cc i)) hd := by
    intro x hx
    exact denominatorAlgebra_mono_of_dvd _ (ratio_mem_chartAlgebra cc (hbs β) (cc i)) hd hc₂ h₂
      (chartAlgebra_le_denominatorAlgebra (b₀ := cc i) cc (hbs β) (IsLocalization.map_units K ⟨bC β, hbn β⟩) hx)
  exact Algebra.adjoin_le (Set.union_subset hα hβ)

variable (hbs : ∀ α, bC α ∈ Ideal.span (Set.range cc)) (hbn : ∀ α, bC α ∈ nonZeroDivisors A)
  (hcompat : ∀ α β, Submodule.span (Algebra.adjoin A ((chartAlgebra (K := K) cc (bC α) : Set K) ∪ (chartAlgebra (K := K) cc (bC β) : Set K)))
      (N α) = Submodule.span (Algebra.adjoin A ((chartAlgebra (K := K) cc (bC α) : Set K) ∪ (chartAlgebra (K := K) cc (bC β) : Set K))) (N β))
  (hcc : ∀ i, cc i ∈ nonZeroDivisors A) {r : ℕ} (F : Fin r → Ch) (hF : ∀ i, cc i ∈ Ideal.span (Set.range (bC ∘ F)))

include hbn hcompat hcc hF in
lemma mem_span_of_mem_comparisonIdeal (i : Fin mc) (α : Ch) (f : chartAlgebra (K := K) cc (cc i)) (hf : f ∈ comparisonIdeal cc bC N hbs F i) :
    (f : K) ∈ Submodule.span (awaySubalgebra (chartAlgebra (K := K) cc (cc i)) (ratio_mem_chartAlgebra cc (hbs α) (cc i))) (N α) := by
  have hv := ratio_mem_chartAlgebra (K := K) cc (hbs α) (cc i)
  have htop := span_ratios_eq_top cc bC hbs hcc F hF i _ (le_awaySubalgebra _ hv)
  refine mem_of_pow_mul_mem_of_span_eq_top _ htop (Submodule.span _ (N α)) (f : K) (fun β => ?_)
  have hu := ratio_mem_chartAlgebra (K := K) cc (hbs (F β)) (cc i)
  have hadj := adjoin_union_le_denominatorAlgebra cc bC hbs hbn i α (F β)
    (Subalgebra.mul_mem _ hu hv) hu hv (mul_comm _ _) rfl
  have heq := span_eq_span_of_le hadj (hcompat α (F β))
  have h1 : (f : K) ∈ Submodule.span (awaySubalgebra _ hu) (N (F β)) := hf β
  have h2 : (f : K) ∈ Submodule.span (awaySubalgebra _ (Subalgebra.mul_mem _ hu hv)) (N (F β)) :=
    span_subset_span_of_le (denominatorAlgebra_mono_of_dvd _ hu (Subalgebra.mul_mem _ hu hv) hv rfl) _ h1
  rw [← heq] at h2
  exact exists_pow_mul_mem_span (le_awaySubalgebra _ hv hu)
    (span_subset_span_of_le (denominatorAlgebra_mul_le _ hu hv) _ h2)

include hbn hcompat hcc hF in
lemma exists_pow_ratio_mul_mem_comparisonIdeal (IS : Ideal A)
    (hsub : ∀ α, N α ⊆ Submodule.span (chartAlgebra (K := K) cc (bC α)) (algebraMap A K '' (IS : Set A)))
    (i : Fin mc) (α : Ch) (x : K) (hx : x ∈ N α) :
    ∃ (M : ℕ) (f : chartAlgebra (K := K) cc (cc i)), f ∈ comparisonIdeal cc bC N hbs F i ∧ (f : K) = ratio (bC α) (cc i) ^ M * x := by
  have hv := ratio_mem_chartAlgebra (K := K) cc (hbs α) (cc i)
  have hxα : x ∈ chartAlgebra (K := K) cc (bC α) :=
    span_subset_of_subset (by rintro _ ⟨a, -, rfl⟩; exact Subalgebra.algebraMap_mem _ a) (hsub α hx)
  obtain ⟨n, hn⟩ := (mem_awaySubalgebra hv).1
    (chartAlgebra_le_denominatorAlgebra (b₀ := cc i) cc (hbs α) (IsLocalization.map_units K ⟨bC α, hbn α⟩) hxα)
  have hβ : ∀ β, ∃ M : ℕ, ratio (K := K) (bC α) (cc i) ^ M * x ∈
      Submodule.span (awaySubalgebra (chartAlgebra (K := K) cc (cc i)) (ratio_mem_chartAlgebra cc (hbs (F β)) (cc i)))
        (N (F β)) := by
    intro β
    have hu := ratio_mem_chartAlgebra (K := K) cc (hbs (F β)) (cc i)
    have hadj := adjoin_union_le_denominatorAlgebra cc bC hbs hbn i α (F β)
      (Subalgebra.mul_mem _ hv hu) hu hv rfl (mul_comm _ _)
    have heq := span_eq_span_of_le hadj (hcompat α (F β))
    have h1 : x ∈ Submodule.span (awaySubalgebra _ (Subalgebra.mul_mem _ hv hu)) (N α) :=
      Submodule.subset_span hx
    rw [heq] at h1
    exact exists_pow_mul_mem_span (le_awaySubalgebra _ hu hv)
      (span_subset_span_of_le (denominatorAlgebra_mul_le _ hv hu) _ h1)
  choose Mb hMb using hβ
  have hmem : ratio (K := K) (bC α) (cc i) ^ (n + ∑ β, Mb β) * x ∈ chartAlgebra (K := K) cc (cc i) := by
    rw [pow_add, mul_comm (ratio (K := K) (bC α) (cc i) ^ n), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hv _) hn
  refine ⟨n + ∑ β, Mb β, ⟨_, hmem⟩, ?_, rfl⟩
  intro β
  have hle : Mb β ≤ ∑ β, Mb β := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)
  obtain ⟨k, hk⟩ : ∃ k, n + ∑ β, Mb β = k + Mb β := ⟨n + ∑ β, Mb β - Mb β, by omega⟩
  show ratio (K := K) (bC α) (cc i) ^ (n + ∑ β, Mb β) * x ∈ _
  rw [hk, pow_add, mul_assoc]
  exact mul_mem_span_of_mem
    (le_awaySubalgebra _ (ratio_mem_chartAlgebra cc (hbs (F β)) (cc i)) (Subalgebra.pow_mem _ hv k)) (hMb β)

end Desingularization.FunctorialResolution.NormalizedChartGluing
