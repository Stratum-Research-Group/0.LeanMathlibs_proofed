import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialUnit
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def exponentsIn {r : ℕ} (x : Fin r → K) (N : Set K) : Set (Fin r → ℕ) := {a | monomial x a ∈ N}

theorem exponentUpperSet_subset_of_mem_monomialIdeal {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} {E : Set (Fin r → ℕ)} {f : K} (hE : IsUpperSet E)
    (hf : f ∈ monomialIdeal R x E) : exponentUpperSet R x f ⊆ E := Set.sInter_subset_of_mem ⟨hE, hf⟩

theorem monomialIdeal_mono {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} {E E' : Set (Fin r → ℕ)} (h : E ⊆ E') :
    monomialIdeal R x E ⊆ monomialIdeal R x E' := spanIn_mono fun _ ⟨a, ha, hy⟩ => ⟨a, h ha, hy⟩

theorem monomial_mem_monomialIdeal {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} {E : Set (Fin r → ℕ)} {a : Fin r → ℕ}
    (ha : a ∈ E) : monomial x a ∈ monomialIdeal R x E := subset_spanIn R _ ⟨a, ha, rfl⟩

theorem monomialIdeal_subset_spanIn {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} {E : Set (Fin r → ℕ)} {N : Set K}
    (hE : ∀ a ∈ E, monomial x a ∈ spanIn R N) : monomialIdeal R x E ⊆ spanIn R N :=
  spanIn_subset_of_subset_spanIn fun _ ⟨a, ha, hy⟩ => hy ▸ hE a ha

section
variable {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R))

theorem monomial_mem_boundaryMonoid (hs : IsPositiveOrthant C) (hπ : π R ⊆ R) (b : Fin C.r → ℕ) : monomial C.boundaryEquation b ∈ boundaryMonoid π R := by
  refine ⟨monomial_mem C hs b, monomial_ne_zero C b, ?_⟩
  intro f hf
  obtain ⟨a₀, -, hcof, hrad⟩ := C.bdry
  have hfR : f ∈ R := hπ hf
  have h1 : f ∈ radicalIn R (π R) := ⟨hfR, 1, by simpa using subset_spanIn R (π R) hf⟩
  rw [hrad] at h1
  obtain ⟨-, N, hN⟩ := h1
  obtain ⟨c, hc, hcN⟩ := mem_spanIn_singleton_iff.1 hN
  obtain ⟨n, hn⟩ := hcof _ (natCast_mem_monoid C hs b)
  refine ⟨hfR, N * n, ?_⟩
  rw [mem_spanIn_singleton_iff]
  refine ⟨c ^ n * ((monomialUnit C (n • a₀ - fun i => (b i : ℤ)) : Kˣ) : K), R.mul_mem (R.pow_mem hc n) (C.mem _ hn), ?_⟩
  rw [pow_mul, hcN, mul_pow, monomial_eq_monomialUnit, mul_assoc, ← Units.val_mul, ← monomialUnit_add, sub_add_cancel, monomialUnit_nsmul,
    Units.val_pow_eq_pow_val]
  rfl

theorem exists_eq_mul_monomial_of_mem_boundaryMonoid (hs : IsPositiveOrthant C) {m : K} (hm : m ∈ boundaryMonoid π R) :
    ∃ b : Fin C.r → ℕ, ∃ u, IsUnitIn R u ∧ m = u * monomial C.boundaryEquation b := by
  obtain ⟨hmR, hm0, hmπ⟩ := hm
  obtain ⟨a, ha, u, hu, rfl⟩ := C.mono m hmR hm0 hmπ
  have ha' : (fun i => ((a i).toNat : ℤ)) = a := funext fun i => Int.toNat_of_nonneg ((hs a).1 ha i)
  refine ⟨fun i => (a i).toNat, u, hu, ?_⟩
  rw [monomial_eq_monomialUnit, ha']; rfl

variable {N : Set K}

theorem mul_mem_of_eq_spanIn_boundaryMonoid (hN : N = spanIn R (N ∩ boundaryMonoid π R)) {r f : K} (hr : r ∈ R) (hf : f ∈ N) : r * f ∈ N := by
  rw [hN] at hf ⊢; exact mul_mem_spanIn hr hf

theorem add_mem_of_eq_spanIn_boundaryMonoid (hN : N = spanIn R (N ∩ boundaryMonoid π R)) {f g : K} (hf : f ∈ N) (hg : g ∈ N) : f + g ∈ N := by
  rw [hN] at hf hg ⊢; exact add_mem_spanIn hf hg

theorem zero_mem_of_eq_spanIn_boundaryMonoid (hN : N = spanIn R (N ∩ boundaryMonoid π R)) : (0 : K) ∈ N := by rw [hN]; exact zero_mem_spanIn _ _

theorem isUpperSet_exponentsIn (hs : IsPositiveOrthant C) (hN : N = spanIn R (N ∩ boundaryMonoid π R)) : IsUpperSet (exponentsIn C.boundaryEquation N) := by
  intro a ha b hab
  have e : b = a + (b - a) := (add_tsub_cancel_of_le hab).symm
  show monomial C.boundaryEquation b ∈ N
  rw [e, monomial_add, mul_comm]
  exact mul_mem_of_eq_spanIn_boundaryMonoid hN (monomial_mem C hs _) ha

theorem subset_monomialIdeal_exponentsIn (hs : IsPositiveOrthant C) (hN : N = spanIn R (N ∩ boundaryMonoid π R)) : N ⊆ monomialIdeal R C.boundaryEquation (exponentsIn C.boundaryEquation N) := by
  intro f hf
  rw [hN] at hf
  refine spanIn_subset_of_subset_spanIn ?_ hf
  rintro m ⟨hmN, hm⟩
  obtain ⟨b, u, hu, rfl⟩ := exists_eq_mul_monomial_of_mem_boundaryMonoid C hs hm
  have hb : monomial C.boundaryEquation b ∈ N := by
    have := mul_mem_of_eq_spanIn_boundaryMonoid hN hu.2.2 hmN
    rwa [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul] at this
  exact mul_mem_spanIn hu.1 (subset_spanIn R _ ⟨b, hb, rfl⟩)

theorem monomialIdeal_exponentsIn_subset (hN : N = spanIn R (N ∩ boundaryMonoid π R)) : monomialIdeal R C.boundaryEquation (exponentsIn C.boundaryEquation N) ⊆ N :=
  spanIn_subset_of_closed (fun _ ⟨_, ha, hy⟩ => hy ▸ ha) (zero_mem_of_eq_spanIn_boundaryMonoid hN) (fun _ hx _ hy => add_mem_of_eq_spanIn_boundaryMonoid hN hx hy)
    (fun _ hr _ hx => mul_mem_of_eq_spanIn_boundaryMonoid hN hr hx)

theorem monomialHullInChart_subset_of_subset (hs : IsPositiveOrthant C) {J : Set K} (hN : N = spanIn R (N ∩ boundaryMonoid π R)) (hJ : J ⊆ N) :
    monomialHullInChart R C.boundaryEquation J ⊆ N := by
  unfold monomialHullInChart
  refine spanIn_subset_of_closed ?_ (zero_mem_of_eq_spanIn_boundaryMonoid hN) (fun _ hx _ hy => add_mem_of_eq_spanIn_boundaryMonoid hN hx hy) (fun _ hr _ hx => mul_mem_of_eq_spanIn_boundaryMonoid hN hr hx)
  intro g hg
  simp only [Set.mem_iUnion] at hg
  obtain ⟨f, hf, hg⟩ := hg
  have h1 : exponentUpperSet R C.boundaryEquation f ⊆ exponentsIn C.boundaryEquation N := exponentUpperSet_subset_of_mem_monomialIdeal (isUpperSet_exponentsIn C hs hN) (subset_monomialIdeal_exponentsIn C hs hN (hJ hf))
  exact monomialIdeal_exponentsIn_subset C hN (monomialIdeal_mono h1 hg)

theorem monomialIdeal_exponentUpperSet_subset_monomialHullInChart {J : Set K} {f : K} (hf : f ∈ J) :
    monomialIdeal R C.boundaryEquation (exponentUpperSet R C.boundaryEquation f) ⊆ monomialHullInChart R C.boundaryEquation J := by
  intro g hg; exact subset_spanIn R _ (Set.mem_biUnion hf hg)

theorem monomialHullInChart_eq_spanIn (hs : IsPositiveOrthant C) (hπ : π R ⊆ R) (J : Set K) :
    monomialHullInChart R C.boundaryEquation J = spanIn R (monomialHullInChart R C.boundaryEquation J ∩ boundaryMonoid π R) := by
  apply subset_antisymm
  · unfold monomialHullInChart
    refine spanIn_subset_of_subset_spanIn ?_
    intro g hg
    simp only [Set.mem_iUnion] at hg
    obtain ⟨f, hf, hg⟩ := hg
    refine monomialIdeal_subset_spanIn (fun a ha => subset_spanIn R (monomialHullInChart R C.boundaryEquation J ∩ boundaryMonoid π R)
      ⟨monomialIdeal_exponentUpperSet_subset_monomialHullInChart C hf (monomial_mem_monomialIdeal ha), monomial_mem_boundaryMonoid C hs hπ a⟩) hg
  · exact spanIn_subset_of_subset_spanIn fun _ h => h.1

theorem monomialHullInChart_subset_subalgebra (hs : IsPositiveOrthant C) (J : Set K) : monomialHullInChart R C.boundaryEquation J ⊆ R := by
  unfold monomialHullInChart
  refine spanIn_subset_of_subset ?_
  intro g hg
  simp only [Set.mem_iUnion] at hg
  obtain ⟨f, -, hg⟩ := hg
  exact spanIn_subset_of_subset (by rintro _ ⟨a, _, rfl⟩; exact monomial_mem C hs a) hg

def MemSpanMinimalExponents (R : Subalgebra k K) {r : ℕ} (x : Fin r → K) : Prop := ∀ f ∈ R, f ≠ 0 → f ∈ monomialIdeal R x (exponentUpperSet R x f)

theorem subset_monomialHullInChart {J : Set K} (h1 : MemSpanMinimalExponents R C.boundaryEquation) (hJ : J ⊆ R) : J ⊆ monomialHullInChart R C.boundaryEquation J := by
  intro f hf
  by_cases h0 : f = 0
  · rw [h0]; exact zero_mem_spanIn _ _
  · exact monomialIdeal_exponentUpperSet_subset_monomialHullInChart C hf (h1 f (hJ hf) h0)

theorem monomialHullInChart_eq_of_isPositiveOrthant (C' : LogCoordinates R (π R)) (hs : IsPositiveOrthant C) (hs' : IsPositiveOrthant C') (hπ : π R ⊆ R)
    (h1 : MemSpanMinimalExponents R C.boundaryEquation) (h1' : MemSpanMinimalExponents R C'.boundaryEquation) {J : Set K} (hJ : J ⊆ R) : monomialHullInChart R C.boundaryEquation J = monomialHullInChart R C'.boundaryEquation J :=
  subset_antisymm (monomialHullInChart_subset_of_subset C hs (monomialHullInChart_eq_spanIn C' hs' hπ J) (subset_monomialHullInChart C' h1' hJ))
    (monomialHullInChart_subset_of_subset C' hs' (monomialHullInChart_eq_spanIn C hs hπ J) (subset_monomialHullInChart C h1 hJ))

theorem inter_eq_spanIn_inter_boundaryMonoid (hs : IsPositiveOrthant C) (hπ : π R ⊆ R) (h1 : MemSpanMinimalExponents R C.boundaryEquation) {ι : Sort*} (Nf : ι → Set K)
    (hN : ∀ i, Nf i = spanIn R (Nf i ∩ boundaryMonoid π R)) :
    {f | f ∈ R ∧ ∀ i, f ∈ Nf i} = spanIn R ({f | f ∈ R ∧ ∀ i, f ∈ Nf i} ∩ boundaryMonoid π R) := by
  apply subset_antisymm
  · rintro f ⟨hfR, hfN⟩
    by_cases h0 : f = 0
    · rw [h0]; exact zero_mem_spanIn _ _
    refine monomialIdeal_subset_spanIn (fun a ha => subset_spanIn R ({f | f ∈ R ∧ ∀ i, f ∈ Nf i} ∩ boundaryMonoid π R)
      ⟨⟨monomial_mem C hs a, fun i => exponentUpperSet_subset_of_mem_monomialIdeal (isUpperSet_exponentsIn C hs (hN i)) (subset_monomialIdeal_exponentsIn C hs (hN i) (hfN i)) ha⟩,
        monomial_mem_boundaryMonoid C hs hπ a⟩) (h1 f hfR h0)
  · refine spanIn_subset_of_closed (fun _ h => h.1) ⟨R.zero_mem, fun i => zero_mem_of_eq_spanIn_boundaryMonoid (hN i)⟩
      (fun _ hx _ hy => ⟨R.add_mem hx.1 hy.1, fun i => add_mem_of_eq_spanIn_boundaryMonoid (hN i) (hx.2 i) (hy.2 i)⟩)
      (fun _ hr _ hx => ⟨R.mul_mem hr hx.1, fun i => mul_mem_of_eq_spanIn_boundaryMonoid (hN i) hr (hx.2 i)⟩)

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
