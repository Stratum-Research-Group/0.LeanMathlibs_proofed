import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadicalIn
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra k K) (f : K) : f⁻¹ ∈ away A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem away_le_away_mul {A : Subalgebra k K} {b c : K} (hc : c ∈ A) (h0 : b * c ≠ 0) :
    away A b ≤ away A (b * c) := by
  unfold away
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    have hb : b ≠ 0 := left_ne_zero_of_mul h0
    have hc0 : c ≠ 0 := right_ne_zero_of_mul h0
    have key : b⁻¹ = c * (b * c)⁻¹ := by field_simp
    rw [key]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hc))
      (Algebra.subset_adjoin (Or.inr rfl))

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem exists_isUnitIn_forall_finset_away {A R : Subalgebra k K} {ι : Type*} (s : Finset ι)
    (P : ι → Subalgebra k K → Prop) (hmono : ∀ i, ∀ B B' : Subalgebra k K, B ≤ B' → P i B → P i B')
    (hloc : ∀ i ∈ s, ∃ b ∈ A, IsUnitIn R b ∧ P i (away A b)) :
    ∃ u ∈ A, IsUnitIn R u ∧ ∀ i ∈ s, P i (away A u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, A.one_mem, ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, hu, huR, hP⟩ := ih (fun i hi => hloc i (Finset.mem_insert_of_mem hi))
    obtain ⟨b, hb, hbR, hPb⟩ := hloc a (Finset.mem_insert_self a s)
    have h0 : u * b ≠ 0 := mul_ne_zero huR.2.1 hbR.2.1
    refine ⟨u * b, A.mul_mem hu hb, isUnitIn_mul huR hbR, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · refine hmono _ _ _ ?_ hPb
      rw [mul_comm] at h0 ⊢
      exact away_le_away_mul hu h0
    · exact hmono _ _ _ (away_le_away_mul hb h0) (hP i hi)

theorem exists_isUnitIn_mem_spanIn_away {A R : Subalgebra k K} (hR : R ∈ spec A) {T : Set K} {x : K}
    (hx : x ∈ spanIn R T) :
    ∃ b ∈ A, IsUnitIn R b ∧ x ∈ spanIn (away A b) T := by
  have hL := ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hR).2
  obtain ⟨b, hb, hbR, hbx⟩ := ((chartAxioms_of_isNoetherianRing k).span_loc hL).1 hx
  exact ⟨b, hb, hbR, ((chartAxioms_of_isNoetherianRing k).span_away hb hbR.2.1).2 ⟨1, by rw [pow_one]; exact hbx⟩⟩

theorem exists_isUnitIn_mem_away {A R : Subalgebra k K} (hR : R ∈ spec A) {x : K} (hx : x ∈ R) :
    ∃ b ∈ A, IsUnitIn R b ∧ x ∈ away A b := by
  obtain ⟨b, hb, hbR, h⟩ :=
    (chartAxioms_of_isNoetherianRing k).spread hR (Set.finite_singleton x) (by simpa using hx)
  exact ⟨b, hb, hbR, h rfl⟩

theorem exists_away_away_eq {A : Subalgebra k K} {s g : K} (hs : s ∈ A) (hg : g ∈ away A s) (hs0 : s ≠ 0)
    (hg0 : g ≠ 0) :
    ∃ m : ℕ, s ^ m * g ∈ A ∧ away (away A s) g = away A (s * (s ^ m * g)) := by
  obtain ⟨m, hm⟩ := ((chartAxioms_of_isNoetherianRing k).mem_away hs hs0).1 hg
  refine ⟨m, hm, ?_⟩
  have ha0 : s * (s ^ m * g) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero (pow_ne_zero _ hs0) hg0)
  ext x
  rw [(chartAxioms_of_isNoetherianRing k).mem_away hg hg0, (chartAxioms_of_isNoetherianRing k).mem_away (A.mul_mem hs hm) ha0]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨l, hl⟩ := ((chartAxioms_of_isNoetherianRing k).mem_away hs hs0).1 hn
    refine ⟨n + l, ?_⟩
    have e : (s * (s ^ m * g)) ^ (n + l) * x =
        (s ^ (n + l - l) * (s ^ m * g) ^ l * s ^ (m * n)) * (s ^ l * (g ^ n * x)) := by
      rw [Nat.add_sub_cancel]
      have h2 : (s ^ m * g) ^ (n + l) = (s ^ m * g) ^ l * (s ^ (m * n) * g ^ n) := by
        rw [pow_add, mul_pow, pow_mul]; ring
      rw [mul_pow, h2]; ring
    rw [e]
    exact A.mul_mem (A.mul_mem (A.mul_mem (A.pow_mem hs _) (A.pow_mem hm _)) (A.pow_mem hs _)) hl
  · rintro ⟨n, hn⟩
    refine ⟨n, ((chartAxioms_of_isNoetherianRing k).mem_away hs hs0).2 ⟨n + m * n, ?_⟩⟩
    have e : s ^ (n + m * n) * (g ^ n * x) = (s * (s ^ m * g)) ^ n * x := by
      rw [mul_pow, mul_pow, ← pow_mul, pow_add, mul_comm m n]; ring
    rw [e]; exact hn

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
