import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SncIdealFamilyDefs
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace SncSubfamily

theorem linearIndependent_toCotangent_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (x : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n x) (hx : ∀ i, x i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) := by
  have hspan : Submodule.span R (Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact h.1
  have hspan' : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)) = ⊤ :=
    (CotangentSpace.span_image_eq_top_iff).mpr hspan
  rw [← Set.range_comp] at hspan'
  refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan'.ge ?_
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  rw [← h.2] at h1
  simp only [Fintype.card_fin]
  exact_mod_cast h1.symm

theorem prime_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (x : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n x) (i : Fin n) : Prime (x i) := by
  have hx : ∀ i, x i ∈ maximalIdeal R := fun i => h.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  have hli := linearIndependent_toCotangent_of_isRegularParameterSystem x h hx
  have hp := IsRegularLocalRing.isPrime_span_singleton x hx hli i
  have hne : x i ≠ 0 := by
    intro h0
    apply IsRegularLocalRing.notMem_maximalIdeal_sq x hx hli i
    rw [h0]
    exact Ideal.zero_mem _
  exact (Ideal.span_singleton_prime hne).mp hp

theorem prod_pow_add_single {R : Type*} [CommMonoid R] {s : ℕ} (x : Fin s → R) (b : Fin s → ℕ) (l : Fin s) :
    ∏ j, x j ^ (b j + (Pi.single l 1 : Fin s → ℕ) j) = x l * ∏ j, x j ^ b j := by
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib, mul_comm]
  congr 1
  rw [Fintype.prod_eq_single l (fun j hj => by simp [Pi.single_eq_of_ne hj])]
  simp

theorem exists_unit_mul_prod_pow_of_dvd_prod_pow_prime {R : Type*} [CommRing R] [IsDomain R] {s : ℕ} (x : Fin s → R) (hp : ∀ l, Prime (x l)) :
    ∀ (n : ℕ) (b : Fin s → ℕ), ∑ l, b l = n → ∀ d : R, d ∣ ∏ l, x l ^ b l →
      ∃ (μ : Fin s → ℕ) (w : R), IsUnit w ∧ d = w * ∏ l, x l ^ μ l ∧ ∀ l, μ l ≤ b l := by
  intro n
  induction n with
  | zero =>
    intro b hb d hd
    have hb0 : ∀ l, b l = 0 := fun l => (Finset.sum_eq_zero_iff.mp hb) l (Finset.mem_univ l)
    have h1 : ∏ l, x l ^ b l = 1 := by simp [hb0]
    rw [h1] at hd
    exact ⟨0, d, isUnit_of_dvd_one hd, by simp, fun l => by simp⟩
  | succ n ih =>
    intro b hb d hd
    obtain ⟨l, hl⟩ : ∃ l, b l ≠ 0 := by
      by_contra h
      have h' : ∀ l, b l = 0 := fun l => by
        by_contra h2
        exact h ⟨l, h2⟩
      simp [h'] at hb
    set b' : Fin s → ℕ := fun j => b j - (Pi.single l 1 : Fin s → ℕ) j with hb'def
    have hbb : ∀ j, b j = b' j + (Pi.single l 1 : Fin s → ℕ) j := by
      intro j
      by_cases hj : j = l
      · subst hj; simp [hb'def]; omega
      · simp [hb'def, Pi.single_eq_of_ne hj]
    have hprod : ∏ j, x j ^ b j = x l * ∏ j, x j ^ b' j := by
      rw [← prod_pow_add_single]
      exact Finset.prod_congr rfl (fun j _ => by rw [← hbb j])
    have hsum : ∑ j, b' j = n := by
      have : ∑ j, b j = ∑ j, b' j + ∑ j, (Pi.single l 1 : Fin s → ℕ) j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => hbb j)
      rw [this, Finset.sum_pi_single'] at hb
      simp at hb
      omega
    have hx0 : x l ≠ 0 := (hp l).ne_zero
    obtain ⟨e, he⟩ := hd
    rw [hprod] at he
    have hdiv : x l ∣ d * e := ⟨_, he.symm⟩
    rcases (hp l).dvd_or_dvd hdiv with ⟨d', hd'⟩ | ⟨e', he'⟩
    · have hc : d' * e = ∏ j, x j ^ b' j := by
        apply mul_left_cancel₀ hx0
        rw [he, hd']
        ring
      obtain ⟨μ, w, hw, hdw, hμ⟩ := ih b' hsum d' ⟨e, hc.symm⟩
      refine ⟨fun j => μ j + (Pi.single l 1 : Fin s → ℕ) j, w, hw, ?_, ?_⟩
      · rw [prod_pow_add_single, hd', hdw]
        ring
      · intro j
        rw [hbb j]
        exact Nat.add_le_add_right (hμ j) _
    · have hc : d * e' = ∏ j, x j ^ b' j := by
        apply mul_left_cancel₀ hx0
        rw [he, he']
        ring
      obtain ⟨μ, w, hw, hdw, hμ⟩ := ih b' hsum d ⟨e', hc.symm⟩
      refine ⟨μ, w, hw, hdw, fun j => ?_⟩
      rw [hbb j]
      exact le_trans (hμ j) (Nat.le_add_right _ _)

theorem isSncIdealFamily_comp_of_injective {O : Type u} [CommRing O] [IsLocalRing O] {P : Ideal O} {ι κ : Type} {H : ι → Ideal O}
    (σ : κ → ι) (hσ : Function.Injective σ) (h : IsSncIdealFamily O P H) : IsSncIdealFamily O P (fun j => H (σ j)) := by
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := h
  exact ⟨hreg, n, z, b, fun j => a (σ j), hz, hP, fun j => hH _, fun j k => h1 _ k,
    fun j k k' => h2 _ k k', fun j j' k hk ha ha' => hσ (h3 _ _ k hk ha ha')⟩

theorem exists_eq_span_prod_pow_of_span_prod_pow_pow_le {O : Type u} [CommRing O] [IsDomain O] {n : ℕ} (z : Fin n → O) (hpr : ∀ k, Prime (z k))
    (b : Fin n → ℕ) (J : Ideal O) (hJ : J.IsPrincipal) (c : ℕ) (hc : Ideal.span {∏ k, z k ^ b k} ^ c ≤ J) :
    ∃ e : Fin n → ℕ, J = Ideal.span {∏ k, z k ^ e k} ∧ ∀ k, b k = 0 → e k = 0 := by
  obtain ⟨f, hf⟩ := hJ.principal
  have hmem : (∏ k, z k ^ b k) ^ c ∈ J :=
    hc (by rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
  have hmon : (∏ k, z k ^ b k) ^ c = ∏ k, z k ^ (b k * c) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun k _ => (pow_mul _ _ _).symm)
  rw [hmon] at hmem
  have hd : f ∣ ∏ k, z k ^ (b k * c) := by
    rw [hf] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨μ, w, hw, hfw, hμ⟩ := exists_unit_mul_prod_pow_of_dvd_prod_pow_prime z hpr _ (fun k => b k * c) rfl f hd
  refine ⟨μ, ?_, fun k hk => ?_⟩
  · rw [hf, hfw]
    exact Ideal.span_singleton_mul_left_unit hw _
  · have := hμ k
    rw [hk, zero_mul] at this
    omega

end SncSubfamily

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncSubfamily in
theorem isSncIdealFamilyOfVerticalPrincipal : IsSncIdealFamilyOfVerticalPrincipal.{u} := by
  intro O _ _ P ι H I hS hout
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := hS
  have : IsRegularLocalRing O := hreg
  have hpr : ∀ k, Prime (z k) := prime_of_isRegularParameterSystem z hz
  have key : ∀ i, i ∉ I → ∃ e : Fin n → ℕ, H i = Ideal.span {∏ k, z k ^ e k} ∧ ∀ k, b k = 0 → e k = 0 := by
    intro i hi
    obtain ⟨hpi, c, hc⟩ := hout i hi
    rw [hP] at hc
    exact exists_eq_span_prod_pow_of_span_prod_pow_pow_le z hpr b (H i) hpi c hc
  choose e he using key
  refine ⟨hreg, n, z, b, fun i => if hi : i ∈ I then a ⟨i, hi⟩ else e i hi, hz, hP, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ I
    · simp only [dif_pos hj]; exact hH ⟨j, hj⟩
    · simp only [dif_neg hj]; exact (he j hj).1
  · intro j k hk
    by_cases hj : j ∈ I
    · simp only [dif_pos hj]; exact h1 _ k hk
    · simp only [dif_neg hj, (he j hj).2 k hk]; omega
  · intro j k k' hk hk' ha ha'
    by_cases hj : j ∈ I
    · simp only [dif_pos hj] at ha ha'; exact h2 _ k k' hk hk' ha ha'
    · simp only [dif_neg hj] at ha; exact absurd ((he j hj).2 k hk) ha
  · intro j j' k hk ha ha'
    by_cases hj : j ∈ I
    · by_cases hj' : j' ∈ I
      · simp only [dif_pos hj, dif_pos hj'] at ha ha'
        exact congrArg Subtype.val (h3 ⟨j, hj⟩ ⟨j', hj'⟩ k hk ha ha')
      · simp only [dif_neg hj'] at ha'; exact absurd ((he j' hj').2 k hk) ha'
    · simp only [dif_neg hj] at ha; exact absurd ((he j hj).2 k hk) ha

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
