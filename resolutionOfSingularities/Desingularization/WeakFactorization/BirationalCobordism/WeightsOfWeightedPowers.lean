import Desingularization.WeakFactorization.BirationalCobordism.LocalChartGenerators
import Desingularization.WeakFactorization.BirationalCobordism.ChartsHaveHomogeneousUnit
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]
  {i : K →ₐ[k] L} {z : L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ}

theorem homogenizedGenerator_mem {R : Subalgebra k L} {R0 : Subalgebra k K} (hR0 : R0 ∈ Y) (ho : LiesOver i R R0) {c : ℕ}
    (hc : c ≤ n) {g : K} (hg : g ∈ E c R0) : i g * z ^ c ∈ extendedIdeal i z Y E n R := by
  refine Submodule.subset_span ⟨c, hc, R0, hR0, ho, g, hg, ?_⟩
  simp

theorem homogenizedIdeal_pow_eq_span {R : Subalgebra k L} {γ : L} (hE : extendedIdeal i z Y E n R = _root_.Desingularization.LogRegularModels.spanIn R {γ}) (d : ℕ) :
    Desingularization.SemistableReduction.BallPresentations.powIdeal (extendedIdeal i z Y E n) d R = _root_.Desingularization.LogRegularModels.spanIn R {γ ^ d} := by
  simp only [Desingularization.SemistableReduction.BallPresentations.powIdeal, hE,
    _root_.Desingularization.LogRegularModels.spanIn, Submodule.span_span, Submodule.span_pow,
    Set.singleton_pow]

theorem exists_prod_eq_mul_pow {R : Subalgebra k L} {γ : L} {d : ℕ} (x : Fin d → L) (hx : ∀ l, x l ∈ _root_.Desingularization.LogRegularModels.spanIn R {γ}) :
    ∃ ρ ∈ R, ∏ l, x l = ρ * γ ^ d := by
  choose r hr using fun l => Submodule.mem_span_singleton.mp (hx l)
  refine ⟨∏ l, (r l : L), prod_mem (fun l _ => (r l).2), ?_⟩
  simp only [← hr, Subalgebra.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem mem_weights_of_factors {R : Subalgebra k L} {R0 : Subalgebra k K} (hR0 : R0 ∈ Y) (ho : LiesOver i R R0) {γ : L}
    (hγ : γ ≠ 0) (hE : extendedIdeal i z Y E n R = _root_.Desingularization.LogRegularModels.spanIn R {γ}) {d : ℕ} (a : Fin d → ℕ) (ha : ∀ l, a l ≤ n)
    (g : Fin d → K) (hg : ∀ l, g l ∈ E (a l) R0) (hg0 : ∀ l, g l ≠ 0)
    (hp : γ ^ d ∈ _root_.Desingularization.LogRegularModels.spanIn R {∏ l, (i (g l) * z ^ a l)}) (l : Fin d) : a l ∈ weightSet i z Y E n R := by
  have hy : ∀ m, i (g m) * z ^ a m ∈ _root_.Desingularization.LogRegularModels.spanIn R {γ} := by
    intro m
    have h := homogenizedGenerator_mem (z := z) hR0 ho (ha m) (hg m)
    rwa [hE] at h
  choose r hr using fun m => Submodule.mem_span_singleton.mp (hy m)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hp
  have hprod : ∏ m, (i (g m) * z ^ a m) = (∏ m, (r m : L)) * γ ^ d := by
    simp only [← hr, Subalgebra.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hγd : γ ^ d ≠ 0 := pow_ne_zero _ hγ
  rw [Subalgebra.smul_def, smul_eq_mul, hprod] at ht
  have h1 : t * ∏ m, r m = 1 := by
    apply Subtype.ext
    push_cast
    apply mul_right_cancel₀ hγd
    rw [one_mul]
    calc (↑t * ∏ m, (r m : L)) * γ ^ d = ↑t * ((∏ m, (r m : L)) * γ ^ d) := by ring
      _ = γ ^ d := ht
  have hunit : IsUnit (r l) :=
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem r (Finset.mem_univ l)) (IsUnit.of_mul_eq_one_right t h1)
  refine ⟨ha l, R0, hR0, ho, g l, hg l, hg0 l, ?_⟩
  rw [hE]
  simp only [_root_.Desingularization.LogRegularModels.spanIn]
  rw [← hr l, Submodule.span_singleton_smul_eq hunit]

theorem exists_component_on_side {d : ℕ} (a' : Fin d → ℕ) (e a : ℕ) (hsum : ∑ l, a' l = e) (s : ℤ)
    (hs : 0 < s * ((e : ℤ) - d * a)) : ∃ l, 0 < s * ((a' l : ℤ) - a) := by
  by_contra h
  push Not at h
  have key : ∑ l, s * ((a' l : ℤ) - a) = s * ((e : ℤ) - d * a) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hsum]
    simp
  have hle : ∑ l, s * ((a' l : ℤ) - a) ≤ 0 := Finset.sum_nonpos (fun l _ => h l)
  linarith

private lemma isUnit_of_isUnitIn' {R : Subalgebra k L} {x : R}
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x : L)) : IsUnit x :=
  IsUnit.of_mul_eq_one ⟨(x : L)⁻¹, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))

theorem exists_weight_of_weightedPower (hz : z ≠ 0) {R : Subalgebra k L} {R0 : Subalgebra k K} (hR0 : R0 ∈ Y) (ho : LiesOver i R R0)
    (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {γ : L} (hγ : γ ≠ 0) (hE : extendedIdeal i z Y E n R = _root_.Desingularization.LogRegularModels.spanIn R {γ}) {d e : ℕ} {g : K}
    (hg : g ∈ coefficientPower E n d e R0) (hy0 : i g * z ^ e ≠ 0) (hgen : γ ^ d ∈ _root_.Desingularization.LogRegularModels.spanIn R {i g * z ^ e})
    (s : ℤ) (a : ℕ) (hs : 0 < s * ((e : ℤ) - d * a)) : ∃ b ∈ weightSet i z Y E n R, 0 < s * ((b : ℤ) - a) := by
  classical
  haveI : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x =>
    (hRl (x : L) x.2).imp isUnit_of_isUnitIn' isUnit_of_isUnitIn'
  by_contra hcon
  push Not at hcon
  have hγd : γ ^ d ≠ 0 := pow_ne_zero _ hγ
  have hiR : ∀ c ∈ R0, i c ∈ R := fun c hc => ho.1 (Subalgebra.mem_map.mpr ⟨c, hc, rfl⟩)
  have gen : ∀ f ∈ {f | ∃ a : Fin d → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e ∧
      ∃ g : Fin d → K, (∀ l, g l ∈ E (a l) R0) ∧ f = ∏ l, g l},
      ∃ m ∈ IsLocalRing.maximalIdeal R, i f * z ^ e = (m : L) * γ ^ d := by
    rintro f ⟨b, hb, hbe, g', hg', rfl⟩
    have hy : ∀ l, i (g' l) * z ^ b l ∈ _root_.Desingularization.LogRegularModels.spanIn R {γ} := by
      intro l
      have h := homogenizedGenerator_mem (z := z) hR0 ho (hb l) (hg' l)
      rwa [hE] at h
    obtain ⟨ρ, hρ, hP⟩ := exists_prod_eq_mul_pow _ hy
    have hfe : i (∏ l, g' l) * z ^ e = ∏ l, (i (g' l) * z ^ b l) := by
      rw [map_prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hbe]
    refine ⟨⟨ρ, hρ⟩, ?_, hfe.trans hP⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hρ0 : ρ ≠ 0 := fun h0 => hu.ne_zero (Subtype.ext h0)
    have hne : ∀ l, g' l ≠ 0 := by
      intro l h0
      have h := Finset.prod_eq_zero (f := fun l => i (g' l) * z ^ b l) (Finset.mem_univ l) (by simp [h0])
      rw [hP] at h
      exact mul_ne_zero hρ0 hγd h
    have hp' : γ ^ d ∈ _root_.Desingularization.LogRegularModels.spanIn R {∏ l, (i (g' l) * z ^ b l)} := by
      rw [hP]
      have hs' : ρ * γ ^ d = (⟨ρ, hρ⟩ : R) • γ ^ d := by rw [Subalgebra.smul_def, smul_eq_mul]
      show γ ^ d ∈ Submodule.span R {ρ * γ ^ d}
      rw [hs', Submodule.span_singleton_smul_eq hu]
      exact Submodule.mem_span_singleton_self _
    have hw : ∀ l, b l ∈ weightSet i z Y E n R :=
      mem_weights_of_factors hR0 ho hγ hE b hb g' hg' hne hp'
    obtain ⟨l, hl⟩ := exists_component_on_side b e a hbe s hs
    exact absurd (hcon _ (hw l)) (not_le.mpr hl)
  have hall : ∀ x ∈ Submodule.span R0 {f | ∃ a : Fin d → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e ∧
      ∃ g : Fin d → K, (∀ l, g l ∈ E (a l) R0) ∧ f = ∏ l, g l},
      ∃ m ∈ IsLocalRing.maximalIdeal R, i x * z ^ e = (m : L) * γ ^ d := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem f hf => exact gen f hf
    | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m1, hm1, e1⟩ := hx
      obtain ⟨m2, hm2, e2⟩ := hy
      refine ⟨m1 + m2, Ideal.add_mem _ hm1 hm2, ?_⟩
      rw [map_add, add_mul, e1, e2]
      push_cast
      ring
    | smul c x _ hx =>
      obtain ⟨m, hm, e1⟩ := hx
      refine ⟨⟨i c, hiR c c.2⟩ * m, Ideal.mul_mem_left _ _ hm, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, e1]
      push_cast
      ring
  obtain ⟨m, hm, hgm⟩ := hall g hg
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hgen
  rw [Subalgebra.smul_def, smul_eq_mul, hgm] at ht
  have h1 : t * m = 1 := by
    apply Subtype.ext
    push_cast
    apply mul_right_cancel₀ hγd
    rw [one_mul]
    calc (↑t * ↑m) * γ ^ d = ↑t * (↑m * γ ^ d) := by ring
      _ = γ ^ d := ht
  exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal m).mp hm) (IsUnit.of_mul_eq_one_right t h1)

end

end Desingularization.WeakFactorization.BirationalCobordism
