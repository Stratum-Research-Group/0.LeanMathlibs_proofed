import Mathlib

open IsLocalRing

namespace Desingularization.LogResolution.PBasisDegree.SubringOfPowers

abbrev subringOfPowers (R : Type*) [CommRing R] (p : ℕ) : Subring R := Subring.closure (Set.range fun x : R => x ^ p)

theorem mem_subringOfPowers_iff {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (s : R) :
    s ∈ subringOfPowers R p ↔ ∃ x : R, x ^ p = s := by
  have : subringOfPowers R p = (frobenius R p).range := by
    rw [subringOfPowers, ← Subring.closure_eq (frobenius R p).range, RingHom.coe_range]; rfl
  rw [this, RingHom.mem_range]; rfl

theorem isLocalRing_subringOfPowers {R : Type*} [CommRing R] [IsLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsLocalRing (subringOfPowers R p) := by
  let φ : R →+* subringOfPowers R p := (frobenius R p).codRestrict (subringOfPowers R p)
    (fun x => Subring.subset_closure ⟨x, rfl⟩)
  refine IsLocalRing.of_surjective' φ ?_
  intro s
  obtain ⟨x, hx⟩ := (mem_subringOfPowers_iff p s.1).1 s.2
  exact ⟨x, Subtype.ext hx⟩

theorem mem_adjoin_subringOfPowers {R : Type*} [CommRing R] [IsLocalRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (g d : ℕ) (z : Fin g → R) (W : Fin d → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (hfin : Module.Finite (subringOfPowers R p) R)
    (hW : ∀ f : R, ∃ c : (Fin d → Fin p) → R,
      f - ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p ∈ maximalIdeal R) :
    ∀ f : R, f ∈ Algebra.adjoin (subringOfPowers R p) (Set.range z ∪ Set.range W) := by
  have := isLocalRing_subringOfPowers (R := R) p
  set S := subringOfPowers R p with hS
  set A := Algebra.adjoin S (Set.range z ∪ Set.range W) with hA
  set m := maximalIdeal R with hm
  let R' : Submodule S R := Subalgebra.toSubmodule A
  have hzA : ∀ i, z i ∈ A := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hWA : ∀ i, W i ∈ A := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hpowA : ∀ x : R, x ^ p ∈ A := fun x => by
    have : x ^ p = algebraMap S R ⟨x ^ p, Subring.subset_closure ⟨x, rfl⟩⟩ := rfl
    rw [this]; exact A.algebraMap_mem _
  have hbase : ∀ f : R, ∃ a ∈ A, f - a ∈ m := by
    intro f
    obtain ⟨c, hc⟩ := hW f
    refine ⟨_, ?_, hc⟩
    refine Subalgebra.sum_mem _ fun β _ => A.mul_mem (Subalgebra.prod_mem _ fun i _ =>
      A.pow_mem (hWA i) _) (hpowA _)
  have hstep : ∀ n : ℕ, ∀ x ∈ m ^ n, ∃ a ∈ A, x - a ∈ m ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro x _
      simpa using hbase x
    | succ n ih =>
      intro x hx
      rw [pow_succ'] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [← hz] at ha
        refine Submodule.span_induction (p := fun a _ => ∀ b ∈ m ^ n, ∃ a' ∈ A, a * b - a' ∈ m ^ (n + 1 + 1))
          ?_ ?_ ?_ ?_ ha b hb
        · rintro _ ⟨i, rfl⟩ b hb
          obtain ⟨a', ha', hb'⟩ := ih b hb
          refine ⟨z i * a', A.mul_mem (hzA i) ha', ?_⟩
          have : z i * b - z i * a' = z i * (b - a') := by ring
          rw [this, pow_succ' m (n + 1)]
          exact Ideal.mul_mem_mul (by rw [← hz]; exact Ideal.subset_span ⟨i, rfl⟩) hb'
        · intro b _; exact ⟨0, A.zero_mem, by simp⟩
        · intro u v _ _ hu hv b hb
          obtain ⟨a1, h1, e1⟩ := hu b hb
          obtain ⟨a2, h2, e2⟩ := hv b hb
          refine ⟨a1 + a2, A.add_mem h1 h2, ?_⟩
          have : (u + v) * b - (a1 + a2) = (u * b - a1) + (v * b - a2) := by ring
          rw [this]; exact Ideal.add_mem _ e1 e2
        · intro r u _ hu b hb
          obtain ⟨a1, h1, e1⟩ := hu (r * b) (Ideal.mul_mem_left _ _ hb)
          refine ⟨a1, h1, ?_⟩
          have : r • u * b = u * (r * b) := by rw [smul_eq_mul]; ring
          rw [this]; exact e1
      · intro x y hx hy
        obtain ⟨a1, h1, e1⟩ := hx
        obtain ⟨a2, h2, e2⟩ := hy
        refine ⟨a1 + a2, A.add_mem h1 h2, ?_⟩
        have : x + y - (a1 + a2) = (x - a1) + (y - a2) := by ring
        rw [this]; exact Ideal.add_mem _ e1 e2
  have hall : ∀ n : ℕ, ∀ f : R, ∃ a ∈ A, f - a ∈ m ^ n := by
    intro n
    induction n with
    | zero => intro f; exact ⟨0, A.zero_mem, by simp⟩
    | succ n ih =>
      intro f
      obtain ⟨a, ha, e⟩ := ih f
      obtain ⟨a', ha', e'⟩ := hstep n _ e
      refine ⟨a + a', A.add_mem ha ha', ?_⟩
      have : f - (a + a') = f - a - a' := by ring
      rw [this]; exact e'
  let J : Ideal R := Ideal.span (Set.range fun i => z i ^ p)
  have hmJ : m ≤ J.radical := by
    rw [← hz, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨p, Ideal.subset_span ⟨i, rfl⟩⟩
  have hmfg : m.FG := by
    rw [← hz]; exact Submodule.fg_span (Set.finite_range z)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hmJ hmfg
  let mS : Ideal S := maximalIdeal S
  have hstable : ∀ y ∈ mS • (⊤ : Submodule S R), ∀ r : R, r * y ∈ mS • (⊤ : Submodule S R) := by
    intro y hy r
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro s hs t _
      have : r * (s • t) = s • (r * t) := by
        rw [Subring.smul_def, Subring.smul_def, smul_eq_mul, smul_eq_mul]; ring
      rw [this]; exact Submodule.smul_mem_smul hs Submodule.mem_top
    · intro u w hu hw; rw [mul_add]; exact Submodule.add_mem _ hu hw
  have hJ : ∀ x ∈ J, x ∈ mS • (⊤ : Submodule S R) := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ mS • (⊤ : Submodule S R)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      have hmem : (⟨z i ^ p, Subring.subset_closure ⟨z i, rfl⟩⟩ : S) ∈ mS := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        have hu' : IsUnit (z i ^ p) := hu.map S.subtype
        rw [isUnit_pow_iff hp.out.ne_zero] at hu'
        have : z i ∈ m := by rw [← hz]; exact Ideal.subset_span ⟨i, rfl⟩
        exact (IsLocalRing.mem_maximalIdeal _).1 this hu'
      have : z i ^ p = (⟨z i ^ p, Subring.subset_closure ⟨z i, rfl⟩⟩ : S) • (1 : R) := by
        rw [Subring.smul_def, smul_eq_mul, mul_one]
      show z i ^ p ∈ _
      rw [this]; exact Submodule.smul_mem_smul hmem Submodule.mem_top
    · exact Submodule.zero_mem _
    · intro u w _ _ hu hw; exact Submodule.add_mem _ hu hw
    · intro r u _ hu; rw [smul_eq_mul]; exact hstable u hu r
  have hNak : (⊤ : Submodule S R) ≤ R' ⊔ mS • ⊤ := by
    intro f _
    obtain ⟨a, ha, e⟩ := hall N f
    rw [Submodule.mem_sup]
    exact ⟨a, ha, f - a, hJ _ (hN e), by ring⟩
  have := Submodule.le_of_le_smul_of_le_jacobson_bot (Module.finite_def.1 hfin)
    (maximalIdeal_le_jacobson ⊥) hNak
  intro f
  exact this Submodule.mem_top

end Desingularization.LogResolution.PBasisDegree.SubringOfPowers
