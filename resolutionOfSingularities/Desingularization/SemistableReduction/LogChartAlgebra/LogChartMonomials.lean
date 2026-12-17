import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  simp only [laurentMonomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ Desingularization.LogRegularModels.spanIn R T ↔ (⟨x, hx⟩ : R) ∈ Ideal.span ((Subtype.val : R → K) ⁻¹' T) := by
  have key : (Submodule.span R T : Submodule R K) =
      Submodule.map (Algebra.linearMap R K) (Submodule.span R ((Subtype.val : R → K) ⁻¹' T)) := by
    rw [Submodule.map_span]
    congr 1
    ext y; constructor
    · intro hy; exact ⟨⟨y, hT hy⟩, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  unfold Desingularization.LogRegularModels.spanIn
  rw [key]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have : z = ⟨x, hx⟩ := Subtype.ext (by simpa using hzx)
    rwa [← this]
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_rad_iff_mem_radical {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ Desingularization.LogRegularModels.radical R T ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span ((Subtype.val : R → K) ⁻¹' T)).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    have := (mem_spanIn_iff_mem_span hT hxn).1 hn
    convert this using 1
  · rintro ⟨n, hn⟩
    refine ⟨hx, n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    rw [mem_spanIn_iff_mem_span hT hxn]
    convert hn using 1

theorem rad_eq_of_mem_rad {R : Subalgebra k K} {T₁ T₂ : Set K} (h₁ : T₁ ⊆ R) (h₂ : T₂ ⊆ R)
    (a : ∀ t ∈ T₁, t ∈ Desingularization.LogRegularModels.radical R T₂) (b : ∀ t ∈ T₂, t ∈ Desingularization.LogRegularModels.radical R T₁) : Desingularization.LogRegularModels.radical R T₁ = Desingularization.LogRegularModels.radical R T₂ := by
  have le : ∀ {U V : Set K}, U ⊆ R → V ⊆ R → (∀ t ∈ U, t ∈ Desingularization.LogRegularModels.radical R V) →
      (Ideal.span ((Subtype.val : R → K) ⁻¹' U)).radical ≤
        (Ideal.span ((Subtype.val : R → K) ⁻¹' V)).radical := by
    intro U V hU hV h
    rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    intro z hz
    exact (mem_rad_iff_mem_radical hV z.2).1 (h z hz)
  ext x
  constructor
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_rad_iff_mem_radical h₁ hxR] at hx
    rw [mem_rad_iff_mem_radical h₂ hxR]
    exact le h₁ h₂ a hx
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_rad_iff_mem_radical h₂ hxR] at hx
    rw [mem_rad_iff_mem_radical h₁ hxR]
    exact le h₂ h₁ b hx

section
variable {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR)

theorem generators_subset_nonunits : ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) ⊆ Desingularization.LogRegularModels.nonUnits R := by
  intro x hx; rw [C.maxl]; exact Submodule.subset_span hx

theorem laurentMonomial_mem_nonunits {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R :=
  generators_subset_nonunits C (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonunits C ha h0).1

theorem y_mem_nonunits (i : Fin C.c) : C.y i ∈ Desingularization.LogRegularModels.nonUnits R := generators_subset_nonunits C (Or.inr ⟨i, rfl⟩)

theorem y_mem (i : Fin C.c) : C.y i ∈ R := (y_mem_nonunits C i).1

theorem W_mem (i : Fin C.d) : C.W i ∈ R := by
  have := (C.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)).1
  simpa using this

theorem mul_mem_nonunits (C : Desingularization.LogRegularModels.LogCoordinates R πR) {x f : K} (hx : x ∈ R) (hf : f ∈ Desingularization.LogRegularModels.nonUnits R) : x * f ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl] at hf ⊢
  have := Submodule.smul_mem _ (⟨x, hx⟩ : R) hf
  rw [Subalgebra.smul_def] at this
  exact this

theorem eq_zero_of_neg_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (hna : -a ∈ C.Q) : a = 0 := by
  by_contra h0
  have h1 := mul_mem_nonunits C (laurentMonomial_mem C hna) (laurentMonomial_mem_nonunits C ha h0)
  rw [← laurentMonomial_add, neg_add_cancel, laurentMonomial_zero] at h1
  exact h1.2 ⟨R.one_mem, one_ne_zero, by simp⟩
end

theorem laurentMonomial_mem_of_closure_eq {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (B : Subalgebra k K)
    {G : Set (Fin r → ℤ)} (hG : AddSubmonoid.closure G = Q) (h : ∀ g ∈ G, laurentMonomial e g ∈ B) :
    ∀ a ∈ Q, laurentMonomial e a ∈ B := by
  intro a ha
  rw [← hG] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [laurentMonomial_zero]; exact B.one_mem
  | add x y _ _ hx hy => rw [laurentMonomial_add]; exact B.mul_mem hx hy

theorem monomialSubalgebra_le {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (B : Subalgebra k K) (hQ : ∀ a ∈ Q, laurentMonomial e a ∈ B) (hy : ∀ i, y i ∈ B) (hW : ∀ i, W i ∈ B) :
    monomialSubalgebra e Q y W ≤ B := by
  unfold monomialSubalgebra
  rw [Algebra.adjoin_le_iff]
  rintro x ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hQ a ha
  · exact hy i
  · exact hW i

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {B R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec B) : B ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isU_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isU_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem exists_away_away_eq (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (hs0 : s ≠ 0)
    (ht : t ∈ away A s) (ht0 : t ≠ 0) :
    ∃ n : ℕ, s ^ n * t ∈ A ∧ away (away A s) t = away A (s * (s ^ n * t)) := by
  obtain ⟨n, hn⟩ := (hB.mem_away hs hs0).1 ht
  refine ⟨n, hn, ?_⟩
  have hu : s * (s ^ n * t) ∈ A := A.mul_mem hs hn
  have hu0 : s * (s ^ n * t) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero (pow_ne_zero _ hs0) ht0)
  ext x
  rw [hB.mem_away ht ht0, hB.mem_away hu hu0]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨j, hj⟩ := (hB.mem_away hs hs0).1 hm
    refine ⟨m + j, ?_⟩
    have e : (s * (s ^ n * t)) ^ (m + j) * x =
        (s ^ (m + n * m) * (s ^ n * t) ^ j) * (s ^ j * (t ^ m * x)) := by ring
    rw [e]
    exact A.mul_mem (A.mul_mem (pow_mem hs _) (pow_mem hn _)) hj
  · rintro ⟨m, hm⟩
    refine ⟨m, (hB.mem_away hs hs0).2 ⟨m + n * m, ?_⟩⟩
    have e : s ^ (m + n * m) * (t ^ m * x) = (s * (s ^ n * t)) ^ m * x := by ring
    rw [e]; exact hm

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
