import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocalRingOfQuasiRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (x : ι → A) (hx : ∀ i, x i ∈ maximalIdeal A) (hQ : IsQuasiRegular x ⊥ Finset.univ)
include hx hQ

theorem exists_sum_monomial_mul_not_mem_monomialDegreeIdeal (g : A) : ∃ (T : Finset (ι → ℕ)) (c : (ι → ℕ) → A),
    g = ∑ a ∈ T, monomial x a * c a ∧ ∀ a ∈ T, c a ∉ monomialDegreeIdeal x Finset.univ 1 := by
  classical
  have hK : ∀ (I : Ideal A) (g : A), (∀ n, g ∈ I ⊔ monomialDegreeIdeal x Finset.univ n) → g ∈ I := fun I g h =>
    mem_of_forall_mem_sup_maximalIdeal_pow I g fun n => sup_le_sup_left (monomialDegreeIdeal_le_maximalIdeal_pow hx n) _ (h n)
  set 𝓔 := {E : Set (ι → ℕ) | Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.IsUpperSet E ∧ g ∈ monomialIdeal x E} with h𝓔
  set E0 := ⋂₀ 𝓔 with hE0
  have hup : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.IsUpperSet E0 := by
    intro a ha b hab
    rw [hE0, Set.mem_sInter] at ha ⊢
    intro E hE
    exact hE.1 a (ha E hE) b hab
  have huniv : Set.univ ∈ 𝓔 := by
    refine ⟨fun _ _ _ _ => trivial, ?_⟩
    have : monomialIdeal x Set.univ = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← monomial_zero x]; exact monomial_mem_monomialIdeal x (Set.mem_univ _)
    rw [this]; exact Submodule.mem_top
  have hinter : ∀ E ∈ 𝓔, ∀ E' ∈ 𝓔, E ∩ E' ∈ 𝓔 := by
    rintro E ⟨hE, hgE⟩ E' ⟨hE', hgE'⟩
    exact ⟨fun a ha b hab => ⟨hE a ha.1 b hab, hE' a ha.2 b hab⟩, mem_monomialIdeal_inter x hQ hK hE hE' hgE hgE'⟩
  have havoid : ∀ s : Finset (ι → ℕ), (∀ a ∈ s, a ∉ E0) → ∃ E ∈ 𝓔, ∀ a ∈ s, a ∉ E := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨Set.univ, huniv, fun a ha => absurd ha (Finset.notMem_empty a)⟩
    | insert t s ht ih =>
      intro hs
      obtain ⟨E, hE, hEs⟩ := ih fun a ha => hs a (Finset.mem_insert_of_mem ha)
      have := hs t (Finset.mem_insert_self _ _)
      rw [hE0, Set.mem_sInter] at this; push Not at this
      obtain ⟨Et, hEt, htE⟩ := this
      refine ⟨E ∩ Et, hinter E hE Et hEt, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · subst h; exact fun h' => htE h'.2
      · exact fun h' => hEs a h h'.1
  have hgE0 : g ∈ monomialIdeal x E0 := by
    refine hK _ g fun n => ?_
    have hfin : {a : ι → ℕ | totalDegree a < n}.Finite := by
      refine (Set.Finite.pi (t := fun _ => Set.Iio n) fun _ => Set.finite_Iio n).subset ?_
      intro a ha i _
      have : a i ≤ totalDegree a := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
      exact lt_of_le_of_lt this ha
    obtain ⟨E, ⟨-, hE⟩, hEs⟩ := havoid (hfin.toFinset.filter (fun a => a ∉ E0))
      (fun a ha => (Finset.mem_filter.mp ha).2)
    have hle : monomialIdeal x E ≤ monomialIdeal x E0 ⊔ monomialDegreeIdeal x Finset.univ n := by
      unfold monomialIdeal; rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      by_cases hdeg : totalDegree a < n
      · by_cases hin : a ∈ E0
        · exact Submodule.mem_sup_left (monomial_mem_monomialIdeal x hin)
        · exact absurd ha (hEs a (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hdeg, hin⟩))
      · exact Submodule.mem_sup_right (monomial_mem_monomialDegreeIdeal x (supportedIn_univ a) (not_lt.mp hdeg))
    exact hle hE
  set M := {a : ι → ℕ | Minimal (· ∈ E0) a} with hM
  have hgM : g ∈ Ideal.span (monomial x '' M) := by
    have : monomialIdeal x E0 ≤ Ideal.span (monomial x '' M) := by
      unfold monomialIdeal; rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hba, hbm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E0) a ha
      have e : monomial x a = monomial x b * monomial x (a - b) := by
        rw [← monomial_add]; congr 1; ext i; simp [Nat.add_sub_cancel' (hba i)]
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨b, hbm, rfl⟩)
    exact this hgE0
  obtain ⟨T, hTM, c, hgT⟩ := exists_finset_sum_of_mem_span_monomial x hgM
  refine ⟨T, c, hgT, fun a0 ha0 hc0 => ?_⟩
  have hmin : Minimal (· ∈ E0) a0 := hTM ha0
  set E1 := E0 \ {a0} with hE1
  have hup1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.IsUpperSet E1 := by
    rintro b ⟨hbE, hba⟩ b' hbb'
    refine ⟨hup b hbE b' hbb', fun h => hba ?_⟩
    rw [Set.mem_singleton_iff] at h ⊢
    subst h
    exact le_antisymm hbb' (hmin.2 hbE hbb')
  have hmem : g ∈ monomialIdeal x E1 := by
    rw [hgT]
    refine Submodule.sum_mem _ fun a ha => ?_
    by_cases haa : a = a0
    · subst haa
      refine monomialIdeal_mono x ?_ (monomial_mul_mem_monomialIdeal_inter_totalDegree x hup hmin.1 hc0)
      rintro b ⟨hbE, hbd⟩
      refine ⟨hbE, fun h => ?_⟩
      rw [Set.mem_singleton_iff] at h
      subst h
      simp at hbd
    · exact Ideal.mul_mem_right _ _ (monomial_mem_monomialIdeal x ⟨(hTM ha).1, haa⟩)
  have hsub : E0 ⊆ E1 := Set.sInter_subset_of_mem ⟨hup1, hmem⟩
  exact (hsub hmin.1).2 rfl

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal
