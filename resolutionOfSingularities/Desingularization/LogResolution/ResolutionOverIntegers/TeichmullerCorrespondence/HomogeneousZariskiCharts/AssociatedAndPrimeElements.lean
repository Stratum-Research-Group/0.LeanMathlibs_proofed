import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

def AssociatedIn (R : Subalgebra Λ K) (a b : K) : Prop := ∃ u, IsUnitIn R u ∧ a = u * b

theorem AssociatedIn.refl (R : Subalgebra Λ K) (a : K) : AssociatedIn R a a := ⟨1, NormalAffineChart.isUnitIn_one R, (one_mul a).symm⟩

theorem AssociatedIn.mul {R : Subalgebra Λ K} {a b c d : K} (h1 : AssociatedIn R a b) (h2 : AssociatedIn R c d) :
    AssociatedIn R (a * c) (b * d) := by
  obtain ⟨u, hu, rfl⟩ := h1
  obtain ⟨v, hv, rfl⟩ := h2
  exact ⟨u * v, AwayLocalization.isUnitIn_mul hu hv, by ring⟩

theorem AssociatedIn.pow {R : Subalgebra Λ K} {a b : K} (h : AssociatedIn R a b) (n : ℕ) : AssociatedIn R (a ^ n) (b ^ n) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u ^ n, AwayLocalization.isUnitIn_pow hu n, by rw [mul_pow]⟩

theorem associatedIn_prod {ι : Type*} (R : Subalgebra Λ K) (s : Finset ι) (f g : ι → K)
    (h : ∀ i ∈ s, AssociatedIn R (f i) (g i)) : AssociatedIn R (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AssociatedIn.refl R 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem AssociatedIn.spanIn_eq {R : Subalgebra Λ K} {a b : K} (h : AssociatedIn R a b) : spanIn R {a} = spanIn R {b} := by
  obtain ⟨u, hu, rfl⟩ := h
  apply Set.Subset.antisymm
  · refine spanIn_subset_spanIn ?_
    rw [Set.singleton_subset_iff]
    exact mul_mem_spanIn hu.1 (mem_spanIn_of_mem rfl)
  · refine spanIn_subset_spanIn ?_
    rw [Set.singleton_subset_iff]
    have key : u⁻¹ * (u * b) ∈ spanIn R {u * b} := mul_mem_spanIn hu.2.2 (mem_spanIn_of_mem rfl)
    rwa [inv_mul_cancel_left₀ hu.2.1] at key

theorem associatedIn_of_spanIn_eq {R : Subalgebra Λ K} {a b : K} (ha : a ≠ 0) (h : spanIn R {a} = spanIn R {b}) :
    AssociatedIn R a b := by
  have h1 : a ∈ spanIn R {b} := h ▸ mem_spanIn_of_mem rfl
  have h2 : b ∈ spanIn R {a} := h.symm ▸ mem_spanIn_of_mem rfl
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 h1
  obtain ⟨s, hs, hse⟩ := mem_spanIn_singleton_iff.1 h2
  have hb : b ≠ 0 := right_ne_zero_of_mul ha
  have hrs : r * s = 1 := by
    have : b = (r * s) * b := by linear_combination hse
    exact (mul_eq_right₀ hb).1 this.symm
  have hr0 : r ≠ 0 := left_ne_zero_of_mul_eq_one hrs
  refine ⟨r, ⟨hr, hr0, ?_⟩, rfl⟩
  rw [inv_eq_of_mul_eq_one_right hrs]
  exact hs

def IsPrimeIn (R : Subalgebra Λ K) (Q : Set K) : Prop :=
  (1 : K) ∉ Q ∧ ∀ f ∈ R, ∀ g ∈ R, f * g ∈ Q → f ∈ Q ∨ g ∈ Q

theorem IsPrimeIn.ne_zero_and_mem_of_pow_mem {R : Subalgebra Λ K} {Q : Set K} (hQ : IsPrimeIn R Q) {x : K} (hx : x ∈ R) (n : ℕ)
    (h : x ^ n ∈ Q) : n ≠ 0 ∧ x ∈ Q := by
  induction n with
  | zero => exact absurd (by simpa using h) hQ.1
  | succ n ih =>
    refine ⟨Nat.succ_ne_zero n, ?_⟩
    rw [pow_succ] at h
    rcases hQ.2 _ (pow_mem hx n) _ hx h with h' | h'
    · exact (ih h').2
    · exact h'

theorem IsPrimeIn.exists_mem_of_prod_pow_mem {R : Subalgebra Λ K} {Q : Set K} (hQ : IsPrimeIn R Q) {n : ℕ} {x : Fin n → K}
    (hx : ∀ c, x c ∈ R) (e : Fin n → ℕ) (s : Finset (Fin n)) (h : ∏ c ∈ s, x c ^ e c ∈ Q) :
    ∃ c ∈ s, e c ≠ 0 ∧ x c ∈ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (by simpa using h) hQ.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hQ.2 _ (pow_mem (hx a) _) _ (Subalgebra.prod_mem _ fun c _ => pow_mem (hx c) _) h with h' | h'
    · exact ⟨a, Finset.mem_insert_self a s, hQ.ne_zero_and_mem_of_pow_mem (hx a) _ h'⟩
    · obtain ⟨c, hc, hc'⟩ := ih h'
      exact ⟨c, Finset.mem_insert_of_mem hc, hc'⟩

theorem isPrimeIn_spanIn_idealSet {A : Subalgebra Λ K} {p P : Ideal A} (hp : p.IsPrime) (hP : P.IsPrime) (hPp : P ≤ p) :
    IsPrimeIn (localizationAt A p) (spanIn (localizationAt A p) (idealSet P)) := by
  constructor
  · intro h1
    have : (1 : A) ∈ P := mem_of_mem_spanIn_localizationAt_idealSet hp hP hPp (by simpa using h1)
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)
  · intro f hf g hg hfg
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hp).1 hf
    obtain ⟨a', b', hb', rfl⟩ := (mem_localizationAt hp).1 hg
    have hbb : ((b * b' : A) : K) ∈ localizationAt A p := le_localizationAt A p (b * b').2
    have h1 := mul_mem_spanIn hbb hfg
    have e : ((b * b' : A) : K) * ((a : K) / b * (a' / b')) = ((a * a' : A) : K) := by
      push_cast
      field_simp [coe_ne_zero_of_not_mem hb, coe_ne_zero_of_not_mem hb']
    rw [e] at h1
    have := mem_of_mem_spanIn_localizationAt_idealSet hp hP hPp h1
    rcases hP.mem_or_mem this with h | h
    · left
      rw [div_eq_inv_mul]
      exact mul_mem_spanIn (isUnitIn_localizationAt hb).2.2 (mem_spanIn_of_mem ⟨a, h, rfl⟩)
    · right
      rw [div_eq_inv_mul]
      exact mul_mem_spanIn (isUnitIn_localizationAt hb').2.2 (mem_spanIn_of_mem ⟨a', h, rfl⟩)

def contractSpan (A R : Subalgebra Λ K) (h : A ≤ R) (T : Set K) : Ideal A where
  carrier := {a | (a : K) ∈ spanIn R T}
  add_mem' := fun {a b} ha hb => by
    show ((a + b : A) : K) ∈ spanIn R T
    push_cast; exact add_mem ha hb
  zero_mem' := by show ((0 : A) : K) ∈ spanIn R T; push_cast; exact zero_mem _
  smul_mem' := fun c a ha => by
    show ((c * a : A) : K) ∈ spanIn R T
    push_cast; exact mul_mem_spanIn (h c.2) ha

theorem mem_contractSpan {A R : Subalgebra Λ K} {h : A ≤ R} {T : Set K} {a : A} :
    a ∈ contractSpan A R h T ↔ (a : K) ∈ spanIn R T := Iff.rfl

theorem isPrime_contractSpan {A R : Subalgebra Λ K} (h : A ≤ R) {T : Set K} (hT : IsPrimeIn R (spanIn R T)) :
    (contractSpan A R h T).IsPrime := by
  refine ⟨fun ht => hT.1 ?_, fun {a b} hab => ?_⟩
  · have : (1 : A) ∈ contractSpan A R h T := ht ▸ Submodule.mem_top
    simpa [mem_contractSpan] using this
  · have : (a : K) * b ∈ spanIn R T := by simpa [mem_contractSpan] using hab
    exact hT.2 _ (h a.2) _ (h b.2) this

theorem prod_pow_mem_spanIn_singleton {R : Subalgebra Λ K} {n : ℕ} {x : Fin n → K} (hx : ∀ c, x c ∈ R) (e : Fin n → ℕ)
    {c : Fin n} (hc : e c ≠ 0) : ∏ d, x d ^ e d ∈ spanIn R {x c} := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun d => x d ^ e d) (Finset.mem_univ c)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hc
  refine mem_spanIn_singleton_iff.2 ⟨x c ^ m * ∏ d ∈ Finset.univ.erase c, x d ^ e d,
    mul_mem (pow_mem (hx c) _) (Subalgebra.prod_mem _ fun d _ => pow_mem (hx d) _), ?_⟩
  rw [hm, pow_succ]
  ring

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
