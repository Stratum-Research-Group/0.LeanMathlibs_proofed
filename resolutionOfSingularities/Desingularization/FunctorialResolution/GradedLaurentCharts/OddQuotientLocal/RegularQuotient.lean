import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.CotangentParameters
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.RegularQuotient
section
open IsLocalRing

universe u

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ringKrullDim_eq_of_le_of_succ_le (n : ℕ) {B : Type u} [CommRing B] [Nontrivial B] (h1 : ringKrullDim B ≤ n)
    (h2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B + 1) : ringKrullDim B = n := by
  have h0 := ringKrullDim_nonneg_of_nontrivial (R := B)
  generalize ringKrullDim B = e at *
  induction e with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞)) ≤ (n : ℕ∞) := by exact_mod_cast h1
      simp at this
    | coe k =>
      have h1' : k ≤ n := by exact_mod_cast h1
      have h2' : n + 1 ≤ k + 1 := by exact_mod_cast h2
      have : k = n := by omega
      subst this
      rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isRegularLocalRing_quotient_parameter {A : Type u} [CommRing A] [IsRegularLocalRing A] (n : ℕ) (t : Fin (n + 1) → A)
    (ht : Ideal.span (Set.range t) = maximalIdeal A) (hd : ringKrullDim A = (n + 1 : ℕ)) (j0 : Fin (n + 1)) :
    ∃ _ : IsRegularLocalRing (A ⧸ Ideal.span {t j0}), ringKrullDim (A ⧸ Ideal.span {t j0}) = n := by
  classical
  set I := Ideal.span {t j0} with hI
  have htm : ∀ j, t j ∈ maximalIdeal A := fun j => ht ▸ Ideal.subset_span ⟨j, rfl⟩
  have hIm : I ≤ maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).2 (htm j0)
  have hItop : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hIm
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hItop
  have : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ maximalIdeal A := by
    rw [Ideal.mk_ker]
    exact hIm
  have hmax : ((maximalIdeal A).map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hker
  have hmB : maximalIdeal (A ⧸ I) = Ideal.span ((Ideal.Quotient.mk I ∘ t) '' {j | j ≠ j0}) := by
    rw [← IsLocalRing.eq_maximalIdeal hmax, ← ht, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : j = j0
      · subst hj
        have : Ideal.Quotient.mk I (t j) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
        rw [this]
        exact Ideal.zero_mem _
      · exact Ideal.subset_span ⟨j, hj, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨j, -, rfl⟩
      exact Ideal.subset_span ⟨t j, ⟨j, rfl⟩, rfl⟩
  have hfr : (maximalIdeal (A ⧸ I)).spanFinrank ≤ n := by
    rw [hmB]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    have : ({j | j ≠ j0} : Set (Fin (n + 1))) =
        ((Finset.univ.erase j0 : Finset (Fin (n + 1))) : Set _) := by
      ext j
      simp
    rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hB1 : ringKrullDim (A ⧸ I) ≤ n :=
    (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hfr)
  have hI1 : I.spanFinrank ≤ 1 := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    simp
  have hB2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ I) + 1 := by
    rw [← hd]
    refine (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hIm)).trans ?_
    gcongr
    exact_mod_cast hI1
  have hdim := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ringKrullDim_eq_of_le_of_succ_le n hB1 hB2
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, hdim⟩
  rw [hdim]
  exact_mod_cast hfr

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isDomain_of_isRegularLocalRing (n : ℕ) : ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = n → IsDomain A := by
  induction n with
  | zero =>
    intro A _ _ hd
    have h0 : (maximalIdeal A).spanFinrank = 0 := by
      have := (isRegularLocalRing_iff A).1 inferInstance
      rw [hd] at this
      exact_mod_cast this
    rw [Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal A).fg_of_isNoetherianRing] at h0
    exact (IsLocalRing.isField_iff_maximalIdeal_eq.2 h0).isDomain
  | succ n ih =>
    intro A _ _ hd
    classical
    have hne : ∀ p ∈ minimalPrimes A, ¬ maximalIdeal A ≤ p := by
      intro p hp hle
      have hpm : p = maximalIdeal A :=
        ((maximalIdeal.isMaximal A).eq_of_le hp.1.1.ne_top hle).symm
      have h0 : (maximalIdeal A).height = 0 := by
        rw [Ideal.height_eq_zero_iff]
        rwa [← hpm]
      have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
      rw [h0, hd] at h2
      norm_cast at h2
    have hsq : ¬ maximalIdeal A ≤ maximalIdeal A ^ 2 := by
      intro h
      have h' : maximalIdeal A ≤ maximalIdeal A • maximalIdeal A := by
        rw [smul_eq_mul, ← pow_two]
        exact h
      have hb := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) (maximalIdeal A)
        (maximalIdeal A).fg_of_isNoetherianRing h'
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
      have hf := IsLocalRing.isField_iff_maximalIdeal_eq.2 hb
      let := hf.toField
      rw [ringKrullDim_eq_zero_of_field] at hd
      exact absurd hd (by norm_cast)
    have hfin := minimalPrimes.finite_of_isNoetherianRing A
    obtain ⟨x, hxm, hx⟩ : ∃ x ∈ maximalIdeal A, x ∉ maximalIdeal A ^ 2 ∧
        ∀ p ∈ minimalPrimes A, x ∉ p := by
      by_contra hcon
      push Not at hcon
      have hsub : ((maximalIdeal A : Set A)) ⊆ ((maximalIdeal A ^ 2 : Ideal A) : Set A) ∪
          ((maximalIdeal A ^ 2 : Ideal A) : Set A) ∪
            ⋃ i ∈ (↑hfin.toFinset : Set (Ideal A)), (i : Set A) := by
        intro x hx
        by_cases h2 : x ∈ maximalIdeal A ^ 2
        · exact Or.inl (Or.inl h2)
        · obtain ⟨p, hp, hxp⟩ := hcon x hx h2
          exact Or.inr (Set.mem_biUnion (by simpa using hp) hxp)
      rcases (Ideal.subset_union_prime' (f := fun i : Ideal A => i) (a := maximalIdeal A ^ 2)
        (b := maximalIdeal A ^ 2) (s := hfin.toFinset)
        (fun i hi => (by simp at hi; exact hi.1.1))).1 hsub with h | h | ⟨p, hp, h⟩
      · exact hsq h
      · exact hsq h
      · exact hne p (by simpa using hp) h
    let v : maximalIdeal A → A := fun a => a.1
    have hv : ∀ i, v i ∈ maximalIdeal A := fun i => i.2
    have hspan : Ideal.span (Set.range v) = maximalIdeal A := by
      rw [show Set.range v = (maximalIdeal A : Set A) from Subtype.range_coe]
      exact Ideal.span_eq _
    have he : LinearIndependent (ResidueField A)
        (fun i : Fin 1 => (maximalIdeal A).toCotangent ⟨v ((fun _ => ⟨x, hxm⟩) i), hv _⟩) := by
      rw [linearIndependent_unique_iff]
      simp only [ne_eq]
      rw [Ideal.toCotangent_eq_zero]
      exact hx.1
    obtain ⟨d, t, σ, -, htσ, hts, hdd⟩ :=
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.exists_regularParameters_extending v hv hspan (fun _ => ⟨x, hxm⟩) he
    have hd' : d = n + 1 := by
      rw [hd] at hdd
      exact_mod_cast hdd.symm
    subst hd'
    obtain ⟨hreg, hdimB⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isRegularLocalRing_quotient_parameter n (fun j => v (t j)) hts hd (σ 0)
    have htx : v (t (σ 0)) = x := by rw [htσ]
    rw [htx] at hreg hdimB
    have hdomB := ih (A ⧸ Ideal.span {x}) hdimB
    have hprime : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hdomB
    obtain ⟨p, hp, hpx⟩ :=
      Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := Ideal.span {x}) bot_le
    have hxp : x ∉ p := hx.2 p hp
    have hpp : p.IsPrime := hp.1.1
    have hle : p ≤ maximalIdeal A • p := by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 (hpx ha)
      have hb : b ∈ p := (hpp.mem_or_mem ha).resolve_right hxp
      rw [smul_eq_mul, mul_comm b x]
      exact Ideal.mul_mem_mul hxm hb
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) p
      p.fg_of_isNoetherianRing hle (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    rw [hbot] at hpp
    have : NoZeroDivisors A := ⟨fun {a b} hab => by
      have : a * b ∈ (⊥ : Ideal A) := by
        rw [hab]
        exact Ideal.zero_mem _
      rcases hpp.mem_or_mem this with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)⟩
    exact NoZeroDivisors.to_isDomain A

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.span_parameter_isPrime {A : Type u} [CommRing A] [IsRegularLocalRing A] {d : ℕ} (y : Fin d → A)
    (hy : Ideal.span (Set.range y) = maximalIdeal A) (hd : ringKrullDim A = d) (j : Fin d) :
    (Ideal.span {y j}).IsPrime := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := j.2; omega⟩
  obtain ⟨hreg, hdimB⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isRegularLocalRing_quotient_parameter n y hy hd j
  exact (Ideal.Quotient.isDomain_iff_prime _).1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isDomain_of_isRegularLocalRing n _ hdimB)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.RegularQuotient
