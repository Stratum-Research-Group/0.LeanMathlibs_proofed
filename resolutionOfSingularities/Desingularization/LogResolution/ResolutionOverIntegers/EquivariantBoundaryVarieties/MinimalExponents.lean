import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryStratumIdeal
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUpperSet_exponentUpperSet (R : Subalgebra k K) {r : ℕ} (x : Fin r → K) (f : K) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet (exponentUpperSet R x f) := by
  intro a ha b hab
  rw [exponentUpperSet, Set.mem_sInter] at ha ⊢
  intro E hE
  exact hE.1 a (ha E hE) b hab

theorem minimalElements_finite {r : ℕ} (E : Set (Fin r → ℕ)) : (minimalElements E).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a ha b hb hab hle
  exact hab (hb.2 a ha.1 hle)

theorem mul_mem_span {R : Subalgebra k K} {G : Set K} {g c : K} (hg : g ∈ G) (hc : c ∈ R) :
    g * c ∈ (Submodule.span R G : Set K) := by
  have : g * c = (⟨c, hc⟩ : R) • g := by rw [Subalgebra.smul_def]; simp [mul_comm]
  rw [SetLike.mem_coe, this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hg)

theorem coeff_notMem_boundaryStratumIdeal_univ_of_minimal (R : Subalgebra k K) {r : ℕ} (x : Fin r → K) (f : K) (s : Finset (Fin r → ℕ))
    (c : (Fin r → ℕ) → K) (hs : (s : Set (Fin r → ℕ)) = minimalElements (exponentUpperSet R x f)) (hc : ∀ a ∈ s, c a ∈ R)
    (hf : f = ∑ a ∈ s, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x a * c a) : ∀ a ∈ s, c a ∉ boundaryStratumIdeal R x Set.univ := by
  intro a0 ha0 hc0
  set E := exponentUpperSet R x f with hEdef
  have hmin : a0 ∈ minimalElements E := by rw [← hs]; exact ha0
  set E0 := E \ {a0} with hE0
  have hup : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E := isUpperSet_exponentUpperSet R x f
  have hup0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E0 := by
    rintro b ⟨hbE, hba⟩ b' hbb'
    refine ⟨hup b hbE b' hbb', fun h => hba ?_⟩
    rw [Set.mem_singleton_iff] at h ⊢
    subst h
    exact hmin.2 b hbE hbb'
  have hmem : f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R x E0 := by
    rw [hf]
    unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal spanIn
    refine Submodule.sum_mem _ fun a ha => ?_
    by_cases haa : a = a0
    · subst haa
      have hcz := hc0
      unfold boundaryStratumIdeal spanIn at hcz
      rw [SetLike.mem_coe] at hcz
      suffices key : ∀ z ∈ Submodule.span R (x '' Set.univ),
          Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x a * z ∈ Submodule.span R {f | ∃ b ∈ E0, f = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x b} from key _ hcz
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, -, rfl⟩ := hz
        refine Submodule.subset_span ⟨a + Pi.single i 1, ⟨hup a hmin.1 _ (by intro j; simp), ?_⟩, ?_⟩
        · intro h; rw [Set.mem_singleton_iff] at h
          have := congr_fun h i; simp at this
        · show monomial x a * x i = monomial x (a + Pi.single i 1)
          rw [monomial_add, monomial_single]
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
    · have haE : a ∈ E := by
        have : a ∈ minimalElements E := by rw [← hs]; exact ha
        exact this.1
      exact mul_mem_span ⟨a, ⟨haE, haa⟩, rfl⟩ (hc a ha)
  have hsub : E ⊆ E0 := Set.sInter_subset_of_mem ⟨hup0, hmem⟩
  exact (hsub hmin.1).2 rfl
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} [IsLocalRing R]
  [IsNoetherianRing R] {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C)
include hS

theorem mem_monomialIdeal_exponentUpperSet (f : K) (hf : f ∈ R) : f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation (exponentUpperSet R C.boundaryEquation f) := by
  classical
  have hx := boundaryEquation_mem C hS
  set xs : Fin C.r → R := fun i => ⟨C.boundaryEquation i, hx i⟩ with hxs
  set y : R := ⟨f, hf⟩ with hy
  have hfy : f = (y : K) := rfl
  set 𝓔 := {E | Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E ∧ f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation E} with h𝓔
  have hmemE : ∀ E, f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation E ↔ y ∈ monomialIdeal xs E := fun E => by
    rw [monomialIdeal_eq_spanIn_image_monomial hx, hfy, coe_mem_spanIn_iff]; rfl
  have huniv : Set.univ ∈ 𝓔 := by
    refine ⟨fun _ _ _ _ => trivial, (hmemE _).mpr ?_⟩
    have : monomialIdeal xs Set.univ = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← monomial_zero xs]; exact monomial_mem_monomialIdeal xs (Set.mem_univ _)
    rw [this]; exact Submodule.mem_top
  have hinter : ∀ E ∈ 𝓔, ∀ E' ∈ 𝓔, E ∩ E' ∈ 𝓔 := by
    rintro E ⟨hE, hfE⟩ E' ⟨hE', hfE'⟩
    refine ⟨fun a ha b hab => ⟨hE a ha.1 b hab, hE' a ha.2 b hab⟩, ?_⟩
    rw [← monomialIdeal_inter C hS E E' hE hE']; exact ⟨hfE, hfE'⟩
  have havoid : ∀ s : Finset (Fin C.r → ℕ), (∀ a ∈ s, a ∉ ⋂₀ 𝓔) → ∃ E ∈ 𝓔, ∀ a ∈ s, a ∉ E := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨Set.univ, huniv, fun a ha => absurd ha (Finset.notMem_empty a)⟩
    | insert t s ht ih =>
      intro hs
      obtain ⟨E, hE, hEs⟩ := ih fun a ha => hs a (Finset.mem_insert_of_mem ha)
      have := hs t (Finset.mem_insert_self _ _)
      rw [Set.mem_sInter] at this; push Not at this
      obtain ⟨Et, hEt, htE⟩ := this
      refine ⟨E ∩ Et, hinter E hE Et hEt, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · subst h; exact fun h' => htE h'.2
      · exact fun h' => hEs a h h'.1
  rw [hmemE]
  refine mem_of_forall_mem_sup_monomialDegreeIdeal (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hS) (span_maximalIdealGenerators C hS) C.dim _ y fun n => ?_
  have hfin : {a : Fin C.r → ℕ | totalDegree a < n}.Finite := by
    refine (Set.Finite.pi (t := fun _ => Set.Iio n) fun _ => Set.finite_Iio n).subset ?_
    intro a ha i _
    have : a i ≤ totalDegree a := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    exact lt_of_le_of_lt this ha
  obtain ⟨E, ⟨-, hE⟩, hEs⟩ := havoid (hfin.toFinset.filter (fun a => a ∉ ⋂₀ 𝓔))
    (fun a ha => (Finset.mem_filter.mp ha).2)
  have hle : monomialIdeal xs E ≤ monomialIdeal xs (⋂₀ 𝓔) ⊔ monomialDegreeIdeal (fun i => maximalIdealGenerators C hx (Sum.inl i)) Finset.univ n := by
    unfold monomialIdeal; rw [Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    by_cases hdeg : totalDegree a < n
    · by_cases hin : a ∈ ⋂₀ 𝓔
      · exact Submodule.mem_sup_left (monomial_mem_monomialIdeal xs hin)
      · exact absurd ha (hEs a (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hdeg, hin⟩))
    · exact Submodule.mem_sup_right (monomial_mem_monomialDegreeIdeal _ (supportedIn_univ a) (not_lt.mp hdeg))
  exact hle ((hmemE E).mp hE)
end

theorem monomialExpansionMinimalExponents_of_isNoetherianRing (k : Type u) [CommRing k] [IsNoetherianRing k] : MonomialExpansionMinimalExponents k := by
  intro K _ _ _ π R C hR hS f hf _
  have := isLocalRing_of_isChartPoint hR
  have := isNoetherianRing_of_isChartPoint hR
  exact ⟨isUpperSet_exponentUpperSet R C.boundaryEquation f, mem_monomialIdeal_exponentUpperSet C hS f hf, minimalElements_finite _,
    fun s c hs hc hfs => coeff_notMem_boundaryStratumIdeal_univ_of_minimal R C.boundaryEquation f s c hs hc hfs⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe v
theorem isRegularLocalRingOfSnc_of_isNoetherianRing (k : Type v) [CommRing k] [IsNoetherianRing k] : IsRegularLocalRingOfSnc k := MonomialDegreeIdeal.isRegularLocalRingOfSnc k
theorem monomialIdealIntersectColonPrime_of_isNoetherianRing (k : Type v) [CommRing k] [IsNoetherianRing k] : MonomialIdealIntersectColonPrime k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.monomialIdealIntersectColonPrime_of_isNoetherianRing k
theorem monomialExpansionMinimalExponents_of_isNoetherianRing (k : Type v) [CommRing k] [IsNoetherianRing k] : MonomialExpansionMinimalExponents k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.monomialExpansionMinimalExponents_of_isNoetherianRing k
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
