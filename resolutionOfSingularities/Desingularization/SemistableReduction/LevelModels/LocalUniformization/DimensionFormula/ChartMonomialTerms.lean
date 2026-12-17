import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  simp only [laurentMonomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

theorem mem_span_iff {R : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ span R T ↔ (⟨x, hx⟩ : R) ∈ Ideal.span ((Subtype.val : R → K) ⁻¹' T) := by
  have key : (Submodule.span R T : Submodule R K) =
      Submodule.map (Algebra.linearMap R K) (Submodule.span R ((Subtype.val : R → K) ⁻¹' T)) := by
    rw [Submodule.map_span]
    congr 1
    ext y; constructor
    · intro hy; exact ⟨⟨y, hT hy⟩, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  unfold span
  rw [key]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have : z = ⟨x, hx⟩ := Subtype.ext (by simpa using hzx)
    rwa [← this]
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_radical_iff {R : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ radical R T ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span ((Subtype.val : R → K) ⁻¹' T)).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    have := (mem_span_iff hT hxn).1 hn
    convert this using 1
  · rintro ⟨n, hn⟩
    refine ⟨hx, n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    rw [mem_span_iff hT hxn]
    convert hn using 1

theorem radical_eq_of_mem_radical {R : Subalgebra vk.integer K} {T₁ T₂ : Set K} (h₁ : T₁ ⊆ R) (h₂ : T₂ ⊆ R)
    (a : ∀ t ∈ T₁, t ∈ radical R T₂) (b : ∀ t ∈ T₂, t ∈ radical R T₁) : radical R T₁ = radical R T₂ := by
  have le : ∀ {U V : Set K}, U ⊆ R → V ⊆ R → (∀ t ∈ U, t ∈ radical R V) →
      (Ideal.span ((Subtype.val : R → K) ⁻¹' U)).radical ≤
        (Ideal.span ((Subtype.val : R → K) ⁻¹' V)).radical := by
    intro U V hU hV h
    rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    intro z hz
    exact (mem_radical_iff hV z.2).1 (h z hz)
  ext x
  constructor
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_radical_iff h₁ hxR] at hx
    rw [mem_radical_iff h₂ hxR]
    exact le h₁ h₂ a hx
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_radical_iff h₂ hxR] at hx
    rw [mem_radical_iff h₁ hxR]
    exact le h₂ h₁ b hx

theorem monomialTerm_mul {r : ℕ} (e : Fin r → Kˣ) (p q : k × (Fin r → ℤ)) :
    monomialTerm e (p.1 * q.1, p.2 + q.2) = monomialTerm e p * monomialTerm e q := by
  simp only [monomialTerm, map_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]; ring

theorem monomialTerm_const {r : ℕ} (e : Fin r → Kˣ) (c : k) : monomialTerm e (c, 0) = algebraMap k K c := by
  simp [monomialTerm]

theorem monomialTerm_zero_fst {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : monomialTerm e ((0 : k), a) = 0 := by
  simp [monomialTerm]

theorem isPrimitive_X {d : ℕ} (i : Fin d) : IsPrimitive vk (MvPolynomial.X i : MvPolynomial (Fin d) k) := by
  classical
  refine ⟨fun m => ?_, Finsupp.single i 1, by simp [MvPolynomial.coeff_X]⟩
  rw [MvPolynomial.coeff_X']; split_ifs <;> simp

section
variable {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR)

theorem nonunitGenerators_subset_nonunitsIn : ({f | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ C.monoid ∧ f = monomialTerm C.e q} ∪ Set.range C.y) ⊆ nonunitsIn R := by
  intro x hx; rw [C.maxl]; exact Submodule.subset_span hx

theorem monomialTerm_mem_nonunitsIn_of_inv_not_mem_monoid {q : k × (Fin C.r → ℤ)} (hq : q ∈ C.monoid) (h0 : q.1 ≠ 0) (hu : (q.1⁻¹, -q.2) ∉ C.monoid) :
    monomialTerm C.e q ∈ nonunitsIn R :=
  nonunitGenerators_subset_nonunitsIn C (Or.inl ⟨q, hq, h0, hu, rfl⟩)

theorem monomialTerm_mem {q : k × (Fin C.r → ℤ)} (hq : q ∈ C.monoid) : monomialTerm C.e q ∈ R := by
  by_cases h0 : q.1 = 0
  · obtain ⟨c, a⟩ := q; simp only at h0; subst h0; rw [monomialTerm_zero_fst]; exact R.zero_mem
  by_cases hu : (q.1⁻¹, -q.2) ∈ C.monoid
  · have h2 : q.2 = 0 := C.sharp q hq h0 hu
    obtain ⟨c, a⟩ := q; simp only at h2; subst h2
    rw [monomialTerm_const]
    by_cases hm : C.m = 0
    · exact (C.hor hm).2 c
    · have hs := hq ⟨0, Nat.pos_of_ne_zero hm⟩
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one] at hs
      exact R.algebraMap_mem (⟨c, hs⟩ : vk.integer)
  · exact (monomialTerm_mem_nonunitsIn_of_inv_not_mem_monoid C hq h0 hu).1

theorem freeParameters_mem_nonunitsIn (i : Fin C.c) : C.y i ∈ nonunitsIn R := nonunitGenerators_subset_nonunitsIn C (Or.inr ⟨i, rfl⟩)

theorem freeParameters_mem (i : Fin C.c) : C.y i ∈ R := (freeParameters_mem_nonunitsIn C i).1

theorem residueLifts_mem (i : Fin C.d) : C.W i ∈ R := by
  have := (C.res.1 (MvPolynomial.X i) (isPrimitive_X i)).1
  simpa using this

theorem mul_mem_nonunitsIn (C : LogCoordinates R πR) {x f : K} (hx : x ∈ R) (hf : f ∈ nonunitsIn R) : x * f ∈ nonunitsIn R := by
  rw [C.maxl] at hf ⊢
  have := Submodule.smul_mem _ (⟨x, hx⟩ : R) hf
  rw [Subalgebra.smul_def] at this
  exact this

end

theorem monoidTermAlgebra_le {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
    (B : Subalgebra vk.integer K) (hQ : ∀ q ∈ Q, monomialTerm e q ∈ B) (hy : ∀ i, y i ∈ B) (hW : ∀ i, W i ∈ B) :
    monoidTermAlgebra (vk := vk) e Q y W ≤ B := by
  unfold monoidTermAlgebra
  rw [Algebra.adjoin_le_iff]
  rintro x ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hQ a ha
  · exact hy i
  · exact hW i

theorem le_away (A : Subalgebra vk.integer K) (f : K) : A ≤ away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {B R : Subalgebra vk.integer K} (h : R ∈ spec B) : B ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem away_away_eq (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} {s t : K} (hs : s ∈ A) (hs0 : s ≠ 0)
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

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
