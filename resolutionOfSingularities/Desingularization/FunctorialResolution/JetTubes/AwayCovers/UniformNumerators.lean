import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.FunctorialResolution.JetTubes.AwayCovers.RefinementOfCovers
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.AwayCovers

open Desingularization.SemistableReduction.BirationalAlgebra

variable {k L B : Type u} [Field k] [Field L] [Algebra k L] [CommRing B] [Algebra k B]

theorem le_away (R : Subalgebra k L) (W : L) : R ≤ Desingularization.SemistableReduction.BirationalAlgebra.away R W := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (R : Subalgebra k L) (W : L) : W⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away R W := by
  exact Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))

theorem exists_pow_mul_mem {R : Subalgebra k L} {W : L} (hW : W ∈ R) (h0 : W ≠ 0) {x : L}
    (hx : x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away R W) : ∃ n : ℕ, W ^ n * x ∈ R := by
  let S : Subalgebra k L :=
    { carrier := {x | ∃ n : ℕ, W ^ n * x ∈ R}
      mul_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have e : W ^ (n + m) * (x * y) = (W ^ n * x) * (W ^ m * y) := by ring
        rw [e]
        exact R.mul_mem hn hm
      one_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have e : W ^ (n + m) * (x + y) = W ^ m * (W ^ n * x) + W ^ n * (W ^ m * y) := by ring
        rw [e]
        exact R.add_mem (R.mul_mem (R.pow_mem hW m) hn) (R.mul_mem (R.pow_mem hW n) hm)
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c => ⟨0, by simp⟩ }
  have hS : Desingularization.SemistableReduction.BirationalAlgebra.away R W ≤ S := by
    show Algebra.adjoin k _ ≤ S
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · exact ⟨0, by simpa using hy⟩
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact R.one_mem⟩
  exact hS hx

theorem exists_uniform_numerator (ι : B →ₐ[k] L) (w : B) (h0 : ι w ≠ 0) {γ : Type*} [Fintype γ] (x : γ → L)
    (hx : ∀ i, x i ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι w)) : ∃ (n : ℕ) (b : γ → B), ∀ i, ι (b i) = ι w ^ n * x i := by
  classical
  have hw : ι w ∈ ι.range := AlgHom.mem_range_self ι w
  choose n hn using fun i => exists_pow_mul_mem hw h0 (hx i)
  choose b hb using fun i => (AlgHom.mem_range ι).mp (hn i)
  refine ⟨∑ j, n j, fun i => w ^ (∑ j, n j - n i) * b i, fun i => ?_⟩
  have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  rw [map_mul, map_pow, hb i, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

theorem away_le_range (ι : B →ₐ[k] L) {s : B} (φ : Localization.Away s →ₐ[k] L)
    (hφ : ∀ b, φ (algebraMap B (Localization.Away s) b) = ι b) : Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι s) ≤ φ.range := by
  show Algebra.adjoin k _ ≤ _
  refine Algebra.adjoin_le ?_
  rintro y (hy | hy)
  · obtain ⟨b, rfl⟩ := (AlgHom.mem_range ι).mp hy
    exact ⟨algebraMap B (Localization.Away s) b, hφ b⟩
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨IsLocalization.Away.invSelf s, ?_⟩
    have h1 : ι s * φ (IsLocalization.Away.invSelf s) = 1 := by
      rw [← hφ, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    exact eq_inv_of_mul_eq_one_right h1

theorem range_eq_away (ι : B →ₐ[k] L) {s : B} (hs0 : ι s ≠ 0) (φ : Localization.Away s →ₐ[k] L)
    (hφ : ∀ b, φ (algebraMap B (Localization.Away s) b) = ι b) : φ.range = Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι s) := by
  refine le_antisymm ?_ (away_le_range ι φ hφ)
  intro y hy
  obtain ⟨z, rfl⟩ := (AlgHom.mem_range φ).mp hy
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S := Localization.Away s) (Submonoid.powers s) z
  show φ (IsLocalization.mk' (Localization.Away s) b t) ∈ _
  obtain ⟨n, hn⟩ := t.2
  replace hn : s ^ n = (t : B) := hn
  have hspec := IsLocalization.mk'_spec (Localization.Away s) b t
  have h1 : φ (IsLocalization.mk' (Localization.Away s) b t) * ι s ^ n = ι b := by
    rw [← map_pow, hn, ← hφ (t : B), ← hφ b, ← map_mul, hspec]
  have h2 := eq_div_of_mul_eq (pow_ne_zero n hs0) h1
  rw [h2, div_eq_mul_inv, ← inv_pow]
  exact Subalgebra.mul_mem _ (le_away _ _ (AlgHom.mem_range_self ι b))
    (Subalgebra.pow_mem _ (inv_mem_away _ _) n)

theorem exists_refined_cover (ι : B →ₐ[k] L) (hι : Function.Injective ι) {α : Type*} {βι γι : α → Type*}
    [∀ a, Fintype (βι a)] [∀ a, Fintype (γι a)] (T : B) (w : α → B)
    (hw : Ideal.span (Set.range w) ⊔ Ideal.span {T} = ⊤) (hw0 : ∀ a, w a ≠ 0)
    (R : α → Subalgebra k L) (hR : ∀ a, R a ≤ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι (w a)))
    (β : ∀ a, βι a → R a) (ν : ∀ a, γι a → R a)
    (hspan : ∀ a, Ideal.span (Set.range fun x : βι a × γι a => β a x.1 * ν a x.2) = ⊤)
    (hne : ∀ a j e, (β a j : L) * ν a e ≠ 0) :
    ∃ (m : α → ℕ) (s : (Σ a, βι a × γι a) → B),
      Ideal.span (Set.range s) ⊔ Ideal.span {T} = ⊤ ∧
      ∀ i, s i ≠ 0 ∧ ι (s i) = ι (w i.1) ^ (m i.1 + 1) * ((β i.1 i.2.1 : L) * ν i.1 i.2.2) ∧
        Desingularization.SemistableReduction.BirationalAlgebra.away (R i.1) ((β i.1 i.2.1 : L) * ν i.1 i.2.2) ≤ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι (s i)) := by
  classical
  have hwne : ∀ a, ι (w a) ≠ 0 := fun a h => hw0 a (hι (by rw [h, map_zero]))
  have hP : ∀ a (x : βι a × γι a), (β a x.1 : L) * ν a x.2 ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι (w a)) :=
    fun a x => hR a ((R a).mul_mem (β a x.1).2 (ν a x.2).2)
  choose n b hb using fun a => exists_uniform_numerator ι (w a) (hwne a)
    (fun x : βι a × γι a => (β a x.1 : L) * ν a x.2) (hP a)
  refine ⟨n, fun i => w i.1 * b i.1 i.2, ?_, fun i => ?_⟩
  · have hpow : ∀ a, ∃ N : ℕ, w a ^ N ∈
        Ideal.span (Set.range fun i : (Σ a, βι a × γι a) => w i.1 * b i.1 i.2) ⊔ Ideal.span {T} := by
      intro a
      have h1 : (1 : R a) ∈ Ideal.span (Set.range fun x : βι a × γι a => β a x.1 * ν a x.2) := by
        rw [hspan a]
        exact Submodule.mem_top
      obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
      have hrL : ∑ x, (r x : L) * ((β a x.1 : L) * ν a x.2) = 1 := by
        have := congrArg (R a).val hr
        simpa using this
      obtain ⟨K, c, hc⟩ := exists_uniform_numerator ι (w a) (hwne a) (fun x => (r x : L))
        (fun x => hR a (r x).2)
      have key : w a ^ (K + (n a + 1)) = ∑ x, c x * (w a * b a x) := by
        apply hι
        rw [map_pow, map_sum]
        simp only [map_mul, hc, hb a]
        calc ι (w a) ^ (K + (n a + 1))
            = ι (w a) ^ (K + (n a + 1)) * ∑ x, (r x : L) * ((β a x.1 : L) * ν a x.2) := by
              rw [hrL, mul_one]
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              ring
      refine ⟨K + (n a + 1), ?_⟩
      rw [key]
      apply Ideal.mem_sup_left
      exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨a, x⟩, rfl⟩)
    rw [← Ideal.radical_eq_top, eq_top_iff, ← hw]
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨N, hN⟩ := hpow a
      exact ⟨N, hN⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton T)))
  · rcases i with ⟨a, j, e⟩
    have hba : ι (b a (j, e)) = ι (w a) ^ n a * ((β a j : L) * ν a e) := hb a (j, e)
    have hp : (β a j : L) * ν a e ≠ 0 := hne a j e
    have hwa := hwne a
    have hβ : (β a j : L) ≠ 0 := left_ne_zero_of_mul hp
    have hν : (ν a e : L) ≠ 0 := right_ne_zero_of_mul hp
    have hs : ι (w a * b a (j, e)) = ι (w a) ^ (n a + 1) * ((β a j : L) * ν a e) := by
      rw [map_mul, hba, pow_succ]
      ring
    have hsne : ι (w a * b a (j, e)) ≠ 0 := by
      rw [hs]
      exact mul_ne_zero (pow_ne_zero _ hwa) hp
    have hmono : Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι (w a)) ≤ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι (w a * b a (j, e))) := by
      show Algebra.adjoin k _ ≤ _
      refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · exact le_away _ _ hy
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        have e1 : (ι (w a))⁻¹ = ι (b a (j, e)) * (ι (w a * b a (j, e)))⁻¹ := by
          rw [hs, hba]
          field_simp
          ring
        rw [e1]
        exact Subalgebra.mul_mem _ (le_away _ _ (AlgHom.mem_range_self ι _)) (inv_mem_away _ _)
    refine ⟨fun h => hsne (by rw [show w a * b a (j, e) = 0 from h, map_zero]), hs, ?_⟩
    show Algebra.adjoin k _ ≤ _
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · exact hmono (hR a hy)
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      have e2 : ((β a j : L) * ν a e)⁻¹ = ι (w a) ^ (n a + 1) * (ι (w a * b a (j, e)))⁻¹ := by
        rw [hs]
        field_simp
      rw [e2]
      exact Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (le_away _ _ (AlgHom.mem_range_self ι (w a))) _) (inv_mem_away _ _)

end Desingularization.FunctorialResolution.JetTubes.AwayCovers
