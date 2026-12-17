import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ValuedDerivation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation

section
variable {R : Type u} [CommRing R] {j : ℕ} {𝔞 : AddSubgroup R} {t : Fin j → R} {D : Fin j → R →+ R}
  {p : ℕ} {ι : Type*}

lemma linearIndependent_of_forall_succ (h : IsValuedDerivation 𝔞 t D p) (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R)
    (hinj : Set.InjOn e S) (hkey : ∀ I ∈ S, (∃ i, e I i ≠ 0) → g I ∈ 𝔞)
    (hsum : ∑ I ∈ S, monomialFactor t (e I) * g I ∈ 𝔞) : ∀ I ∈ S, g I ∈ 𝔞 := by
  classical
  intro I hI
  by_cases hz : ∃ i, e I i ≠ 0
  · exact hkey I hI hz
  have he0 : e I = 0 := funext fun i => by by_contra hc; exact hz ⟨i, hc⟩
  rw [← Finset.add_sum_erase S _ hI] at hsum
  have hrest : ∑ J ∈ S.erase I, monomialFactor t (e J) * g J ∈ 𝔞 := AddSubgroup.sum_mem _ fun J hJ => by
    have hJS := Finset.mem_of_mem_erase hJ
    have hne : e J ≠ e I := fun heq => Finset.ne_of_mem_erase hJ (hinj hJS hI heq)
    have : ∃ i, e J i ≠ 0 := by
      by_contra hc
      exact hne (by rw [he0]; exact funext fun i => by by_contra hc'; exact hc ⟨i, hc'⟩)
    exact h.monomial_mem _ (hkey J hJS this)
  have := 𝔞.sub_mem hsum hrest
  rwa [add_sub_cancel_right, he0, monomial_apply_zero, one_mul] at this

lemma linearIndependent_succ (h : IsValuedDerivation 𝔞 t D p) (m : ℕ)
    (IH : ∀ (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R), Set.InjOn e S → (∀ I ∈ S, ∀ l, e I l < p) →
      (∀ I ∈ S, ∑ l, e I l ≤ m) → (∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞) →
      ∑ I ∈ S, monomialFactor t (e I) * g I ∈ 𝔞 → ∀ I ∈ S, g I ∈ 𝔞)
    (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R) (hinj : Set.InjOn e S) (hp : ∀ I ∈ S, ∀ l, e I l < p)
    (hdeg : ∀ I ∈ S, ∑ l, e I l ≤ m + 1) (hg : ∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞)
    (hsum : ∑ I ∈ S, monomialFactor t (e I) * g I ∈ 𝔞) : ∀ I ∈ S, (∃ i, e I i ≠ 0) → g I ∈ 𝔞 := by
  classical
  rintro I₀ hI₀ ⟨i, hi⟩
  set S' := S.filter (fun I => e I i ≠ 0) with hS'
  set e' : ι → Fin j → ℕ := fun I => Function.update (e I) i (e I i - 1) with he'
  set g' : ι → R := fun I => ((e I i : ℕ) : R) * g I with hg'
  have hD : D i (∑ I ∈ S, monomialFactor t (e I) * g I) =
      ∑ I ∈ S, monomialFactor t (e I) * D i (g I) + ∑ I ∈ S', monomialFactor t (e' I) * g' I := by
    rw [_root_.map_sum, hS', Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [h.leib, h.apply_monomial]
    split_ifs with hne
    · simp only [hg', he']; ring
    · have hne' : e I i = 0 := by by_contra hc; exact hne hc
      rw [hne']; simp
  have h1 : ∑ I ∈ S, monomialFactor t (e I) * D i (g I) ∈ 𝔞 :=
    AddSubgroup.sum_mem _ fun I hI => h.monomial_mem _ (hg i I hI)
  have h2 : ∑ I ∈ S', monomialFactor t (e' I) * g' I ∈ 𝔞 := by
    have := 𝔞.sub_mem (h.da i _ hsum) h1
    rwa [hD, add_sub_cancel_left] at this
  have hI₀' : I₀ ∈ S' := Finset.mem_filter.2 ⟨hI₀, hi⟩
  have key := IH S' e' g' ?_ ?_ ?_ ?_ h2 I₀ hI₀'
  · exact h.nn (e I₀ i) (Nat.pos_of_ne_zero hi) (hp I₀ hI₀ i) _ key
  · intro I hI J hJ heq
    have hI' := Finset.mem_filter.1 hI
    have hJ' := Finset.mem_filter.1 hJ
    apply hinj hI'.1 hJ'.1
    funext l
    have := congrFun heq l
    by_cases hl : l = i
    · subst hl
      simp only [he', Function.update_self] at this
      have := hI'.2; have := hJ'.2; omega
    · simpa only [he', Function.update_of_ne hl] using this
  · intro I hI l
    have := hp I (Finset.mem_filter.1 hI).1 l
    simp only [he']
    by_cases hl : l = i
    · subst hl; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hl]; exact this
  · intro I hI
    have hIS := Finset.mem_filter.1 hI
    have hs := hdeg I hIS.1
    simp only [he']
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
    have : Finset.univ \ {i} = Finset.univ.erase i := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [this]
    have := hIS.2
    omega
  · intro l I hI
    simp only [hg']
    rw [h.leib, h.apply_natCast, mul_zero, add_zero, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ (hg l I (Finset.mem_filter.1 hI).1) _

theorem linearIndependent (h : IsValuedDerivation 𝔞 t D p) (m : ℕ) : ∀ (S : Finset ι) (e : ι → Fin j → ℕ) (g : ι → R),
    Set.InjOn e S → (∀ I ∈ S, ∀ l, e I l < p) → (∀ I ∈ S, ∑ l, e I l ≤ m) →
    (∀ i, ∀ I ∈ S, D i (g I) ∈ 𝔞) → ∑ I ∈ S, monomialFactor t (e I) * g I ∈ 𝔞 → ∀ I ∈ S, g I ∈ 𝔞 := by
  induction m with
  | zero =>
    intro S e g hinj _ hdeg _ hsum
    refine linearIndependent_of_forall_succ h S e g hinj (fun I hI ⟨i, hi⟩ => absurd ?_ hi) hsum
    have := hdeg I hI
    have := Finset.single_le_sum (f := e I) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ m ih =>
    intro S e g hinj hp hdeg hg hsum
    exact linearIndependent_of_forall_succ h S e g hinj (linearIndependent_succ h m ih S e g hinj hp hdeg hg hsum) hsum

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
