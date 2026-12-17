import Desingularization.FunctorialResolution.NormalizedChartGluing.ComparisonIdeal
universe u

namespace Desingularization.FunctorialResolution.NormalizedChartGluing

open Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma coe_mem_span_of_mem_ideal {R : Subalgebra A K} {n : ℕ} (g : Fin n → R) {f : R}
    (hf : f ∈ Ideal.span (Set.range g)) : (f : K) ∈ Submodule.span R (Set.range (fun l => (g l : K))) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact Submodule.subset_span ⟨l, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    have h := Submodule.smul_mem _ a hx
    rw [subalgebra_smul_eq_mul] at h
    simpa using h

lemma isReduced_subalgebra [IsLocalization (nonZeroDivisors A) K] [IsReduced A] (R : Subalgebra A K) : IsReduced R := by
  have : IsReduced K := isReduced_localizationPreserves (nonZeroDivisors A) K ‹IsReduced A›
  exact isReduced_of_injective (algebraMap R K) Subtype.val_injective

variable [IsLocalization (nonZeroDivisors A) K] {mc : ℕ} (cc : Fin mc → A) {Ch : Type*} (bC : Ch → A)
  (N : Ch → Set K)

private theorem away_le_away_of_le {R₀ R : Subalgebra A K} (hle : R₀ ≤ R) {d : K} (hd : d ∈ R₀) (hd' : d ∈ R) :
    awaySubalgebra R₀ hd ≤ awaySubalgebra R hd' := by
  intro y hy
  obtain ⟨n, hn⟩ := (mem_awaySubalgebra hd).1 hy
  exact (mem_awaySubalgebra hd').2 ⟨n, hle hn⟩

private theorem ratio_mul_ratio_of_isUnit (b b' b₀ : A) (hb' : IsUnit (algebraMap A K b')) :
    ratio (K := K) b b₀ = ratio (K := K) b b' * ratio (K := K) b' b₀ := by
  rw [ratio.eq_1, ratio.eq_1, ratio.eq_1]
  calc algebraMap A K b * Ring.inverse (algebraMap A K b₀)
      = algebraMap A K b * Ring.inverse (algebraMap A K b₀) * (algebraMap A K b' * Ring.inverse (algebraMap A K b')) := by
        rw [Ring.mul_inverse_cancel _ hb', mul_one]
    _ = _ := by ring

theorem glue_of_compatible_spans [IsReduced A] [IsNoetherianRing A] (IS : Ideal A) (hbs : ∀ α, bC α ∈ Ideal.span (Set.range cc))
    (hbn : ∀ α, bC α ∈ nonZeroDivisors A)
    (hcompat : ∀ α β, Submodule.span (Algebra.adjoin A ((chartAlgebra (K := K) cc (bC α) : Set K) ∪ (chartAlgebra (K := K) cc (bC β) : Set K)))
      (N α) = Submodule.span (Algebra.adjoin A ((chartAlgebra (K := K) cc (bC α) : Set K) ∪ (chartAlgebra (K := K) cc (bC β) : Set K))) (N β))
    (hsub : ∀ α, N α ⊆ Submodule.span (chartAlgebra (K := K) cc (bC α)) (algebraMap A K '' (IS : Set A)))
    (hpow : ∀ α, ∃ h : ℕ, ∀ x ∈ IS ^ h, algebraMap A K x ∈ N α)
    (hcc : ∀ i, cc i ∈ nonZeroDivisors A) {r : ℕ} (F : Fin r → Ch) (hF : ∀ i, cc i ∈ Ideal.span (Set.range (bC ∘ F)))
    (hnoeth : ∀ i, IsNoetherianRing (chartAlgebra (K := K) cc (cc i))) (hIS : ∀ _ : Fin mc, ∃ x ∈ IS, x ∈ nonZeroDivisors A) :
    ∃ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K),
      (∀ i l, nnG i l ∈ chartAlgebra (K := K) cc (cc i) ∧ nnG i l ∈ nonZeroDivisors K) ∧
      (∀ i l, nnG i l ∈ Submodule.span (chartAlgebra (K := K) cc (cc i)) (algebraMap A K '' (IS : Set A))) ∧
      (∃ e : ℕ, ∀ i, ∀ s ∈ IS ^ e, algebraMap A K s ∈ Submodule.span (chartAlgebra (K := K) cc (cc i)) (Set.range (nnG i))) ∧
      (∀ i i', Submodule.span (Algebra.adjoin A ((chartAlgebra (K := K) cc (cc i) : Set K) ∪ (chartAlgebra (K := K) cc (cc i') : Set K)))
          (Set.range (nnG i)) =
        Submodule.span (Algebra.adjoin A ((chartAlgebra (K := K) cc (cc i) : Set K) ∪ (chartAlgebra (K := K) cc (cc i') : Set K)))
          (Set.range (nnG i'))) ∧
      (∀ i α, Submodule.span (Algebra.adjoin A ((chartAlgebra (K := K) cc (cc i) : Set K) ∪ (chartAlgebra (K := K) cc (bC α) : Set K)))
          (Set.range (nnG i)) =
        Submodule.span (Algebra.adjoin A ((chartAlgebra (K := K) cc (cc i) : Set K) ∪ (chartAlgebra (K := K) cc (bC α) : Set K))) (N α)) := by
  have hub : ∀ α, IsUnit (algebraMap A K (bC α)) := fun α => isUnit_algebraMap_of_mem_nonZeroDivisors (hbn α)
  have huc : ∀ i, IsUnit (algebraMap A K (cc i)) := fun i => isUnit_algebraMap_of_mem_nonZeroDivisors (hcc i)
  choose hh hhN using hpow
  set e : ℕ := ∑ β : Fin r, hh (F β)
  have hIe : ∀ i, ∀ s ∈ IS ^ e,
      algebraMap A (chartAlgebra (K := K) cc (cc i)) s ∈ comparisonIdeal cc bC N hbs F i := by
    intro i s hs β
    apply Submodule.subset_span
    apply hhN (F β) s
    refine Ideal.pow_le_pow_right ?_ hs
    exact Finset.single_le_sum (f := fun β => hh (F β)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)
  have hgen : ∀ i, ∃ (n : ℕ) (g : Fin n → chartAlgebra (K := K) cc (cc i)),
      Ideal.span (Set.range g) = comparisonIdeal cc bC N hbs F i ∧ ∀ l, g l ∈ nonZeroDivisors _ := by
    intro i
    have := isReduced_subalgebra (chartAlgebra (K := K) cc (cc i))
    have := hnoeth i
    obtain ⟨x₀, hx₀, hx₀n⟩ := hIS i
    refine exists_nonZeroDivisor_generators (comparisonIdeal cc bC N hbs F i)
      (hIe i _ (Ideal.pow_mem_pow hx₀ e)) ?_
    apply mem_nonZeroDivisors_of_coe_mem
    exact (isUnit_algebraMap_of_mem_nonZeroDivisors (pow_mem hx₀n e)).mem_nonZeroDivisors
  choose mn g hgspan hgnzd using hgen
  have hcoe : ∀ i (R' : Subalgebra A K), chartAlgebra (K := K) cc (cc i) ≤ R' →
      ∀ f ∈ comparisonIdeal cc bC N hbs F i,
        (f : K) ∈ Submodule.span R' (Set.range (fun l => (g i l : K))) := by
    intro i R' hR' f hf
    rw [← hgspan i] at hf
    exact span_subset_span_of_le hR' _ (coe_mem_span_of_mem_ideal (g i) hf)
  have hloc : ∀ i α (ht : ratio (K := K) (bC α) (cc i) ∈ chartAlgebra (K := K) cc (cc i)),
      Submodule.span (awaySubalgebra (chartAlgebra (K := K) cc (cc i)) ht) (Set.range (fun l => (g i l : K))) =
        Submodule.span (awaySubalgebra (chartAlgebra (K := K) cc (cc i)) ht) (N α) := by
    intro i α ht
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact mem_span_of_mem_comparisonIdeal cc bC N hbs hbn hcompat hcc F hF i α (g i l)
        (by rw [← hgspan i]; exact Ideal.subset_span ⟨l, rfl⟩)
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨M, f, hf, hfx⟩ :=
        exists_pow_ratio_mul_mem_comparisonIdeal cc bC N hbs hbn hcompat hcc F hF IS hsub i α x hx
      have hfW := hcoe i _ (le_awaySubalgebra _ ht) f hf
      have htu : ratio (K := K) (bC α) (cc i) * ratio (K := K) (cc i) (bC α) = 1 :=
        ratio_mul_ratio (hub α) (huc i)
      have hu : ratio (K := K) (cc i) (bC α) ∈ awaySubalgebra (chartAlgebra (K := K) cc (cc i)) ht := by
        refine (mem_awaySubalgebra ht).2 ⟨1, ?_⟩
        rw [pow_one, htu]
        exact Subalgebra.one_mem _
      have hx' : x = ratio (K := K) (cc i) (bC α) ^ M * (f : K) := by
        rw [hfx, ← mul_assoc, ← mul_pow, mul_comm (ratio (K := K) (cc i) (bC α)), htu, one_pow, one_mul]
      rw [hx']
      exact mul_mem_span_of_mem (Subalgebra.pow_mem _ hu M) hfW
  have hglue : ∀ i i' (R' : Subalgebra A K), chartAlgebra (K := K) cc (cc i) ≤ R' →
      chartAlgebra (K := K) cc (cc i') ≤ R' →
      Submodule.span R' (Set.range (fun l => (g i l : K))) ≤
        Submodule.span R' (Set.range (fun l => (g i' l : K))) := by
    intro i i' R' hi hi'
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    refine mem_of_pow_mul_mem_of_span_eq_top _ (span_ratios_eq_top cc bC hbs hcc F hF i R' hi) _ _ ?_
    intro β
    have ht : ratio (K := K) (bC (F β)) (cc i) ∈ chartAlgebra (K := K) cc (cc i) :=
      ratio_mem_chartAlgebra cc (hbs (F β)) (cc i)
    have htR : ratio (K := K) (bC (F β)) (cc i) ∈ R' := hi ht
    have ht' : ratio (K := K) (bC (F β)) (cc i') ∈ chartAlgebra (K := K) cc (cc i') :=
      ratio_mem_chartAlgebra cc (hbs (F β)) (cc i')
    have hc : ratio (K := K) (cc i') (cc i) ∈ chartAlgebra (K := K) cc (cc i) :=
      ratio_mem_chartAlgebra cc (generator_mem_span_range cc i') (cc i)
    have hW : awaySubalgebra (chartAlgebra (K := K) cc (cc i)) ht ≤ awaySubalgebra R' htR :=
      away_le_away_of_le hi ht htR
    have hW' : awaySubalgebra (chartAlgebra (K := K) cc (cc i')) ht' ≤ awaySubalgebra R' htR :=
      (away_le_away_of_le hi' ht' (hi' ht')).trans
        (denominatorAlgebra_mono_of_dvd R' (hi' ht') htR (hi hc)
          (ratio_mul_ratio_of_isUnit (bC (F β)) (cc i') (cc i) (huc i')))
    have h1 := span_eq_span_of_le hW (hloc i (F β) ht)
    have h2 := span_eq_span_of_le hW' (hloc i' (F β) ht')
    have hx : (g i l : K) ∈ Submodule.span (awaySubalgebra R' htR) (Set.range (fun l => (g i' l : K))) := by
      rw [h2, ← h1]
      exact Submodule.subset_span ⟨l, rfl⟩
    exact exists_pow_mul_mem_span htR hx
  have hle_adj : ∀ (S T : Subalgebra A K), S ≤ Algebra.adjoin A ((S : Set K) ∪ (T : Set K)) ∧
      T ≤ Algebra.adjoin A ((S : Set K) ∪ (T : Set K)) :=
    fun S T => ⟨fun x hx => Algebra.subset_adjoin (Or.inl hx), fun x hx => Algebra.subset_adjoin (Or.inr hx)⟩
  refine ⟨mn, fun i l => (g i l : K), ?_, ?_, ?_, ?_, ?_⟩
  · intro i l
    exact ⟨(g i l).2, coe_mem_nonZeroDivisors_of_mem _ (hgnzd i l)⟩
  · intro i l
    have hmem : g i l ∈ comparisonIdeal cc bC N hbs F i := by
      rw [← hgspan i]; exact Ideal.subset_span ⟨l, rfl⟩
    refine mem_of_pow_mul_mem_of_span_eq_top _
      (span_ratios_eq_top cc bC hbs hcc F hF i (chartAlgebra (K := K) cc (cc i)) le_rfl) _ _ ?_
    intro β
    have ht : ratio (K := K) (bC (F β)) (cc i) ∈ chartAlgebra (K := K) cc (cc i) :=
      ratio_mem_chartAlgebra cc (hbs (F β)) (cc i)
    have hin : (g i l : K) ∈ Submodule.span (awaySubalgebra (chartAlgebra (K := K) cc (cc i)) ht)
        (algebraMap A K '' (IS : Set A)) := by
      have h0 : (g i l : K) ∈ Submodule.span (awaySubalgebra (chartAlgebra (K := K) cc (cc i)) ht) (N (F β)) :=
        hmem β
      refine (Submodule.span_le.2 ?_) h0
      intro y hy
      exact span_subset_span_of_le
        (chartAlgebra_le_denominatorAlgebra (b₀ := cc i) cc (hbs (F β)) (hub (F β))) _ (hsub (F β) hy)
    exact exists_pow_mul_mem_span ht hin
  · refine ⟨e, fun i s hs => ?_⟩
    exact hcoe i _ le_rfl _ (hIe i s hs)
  · intro i i'
    exact le_antisymm
      (hglue i i' _ (hle_adj _ _).1 (hle_adj _ _).2)
      (hglue i' i _ (hle_adj _ _).2 (hle_adj _ _).1)
  · intro i α
    have hadj := adjoin_union_chartAlgebra_eq_denominatorAlgebra (K := K) cc (hbs α)
      (generator_mem_span_range cc i) (hub α) (huc i)
    exact span_eq_span_of_le hadj.symm.le (hloc i α _)

end Desingularization.FunctorialResolution.NormalizedChartGluing
