import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.MonomialLocalization
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem val_injective : Function.Injective (K.val) := Subtype.val_injective

theorem map_comap_val_of_le {S : Subalgebra k Ω} (h : S ≤ K.toSubalgebra) : (S.comap K.val).map K.val = S := by
  ext f
  simp only [Subalgebra.mem_map, Subalgebra.mem_comap]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact hg
  · intro hf; exact ⟨⟨f, h hf⟩, hf, rfl⟩

theorem coe_mem_map_val_iff {S : Subalgebra k K} {f : K} : (f : Ω) ∈ S.map K.val ↔ f ∈ S := by
  simp only [Subalgebra.mem_map]
  constructor
  · rintro ⟨g, hg, hgf⟩
    have : g = f := Subtype.ext hgf
    rwa [← this]
  · intro hf; exact ⟨f, hf, rfl⟩

theorem map_val_le_toSubalgebra (S : Subalgebra k K) : S.map K.val ≤ K.toSubalgebra := by
  rintro _ ⟨g, -, rfl⟩; exact g.2

theorem exists_div_iff_mem_localizationAtCenterSubalgebra (S : Subalgebra k K) (f : K) :
    (∃ g ∈ S, ∃ h ∈ S, Desingularization.restrict w K h = 1 ∧ f = g / h) ↔ (f : Ω) ∈ localizationAtCenterSubalgebra w (S.map K.val) := by
  rw [mem_localizationAtCenterSubalgebra]
  constructor
  · rintro ⟨g, hg, h, hh, h1, rfl⟩
    exact ⟨g, coe_mem_map_val_iff.2 hg, h, coe_mem_map_val_iff.2 hh, h1, by simp⟩
  · rintro ⟨g, hg, h, hh, h1, hf⟩
    obtain ⟨g', hg', rfl⟩ := Subalgebra.mem_map.1 hg
    obtain ⟨h', hh', rfl⟩ := Subalgebra.mem_map.1 hh
    exact ⟨g', hg', h', hh', h1, Subtype.ext (by simpa using hf)⟩

theorem isFractionRing_of_forall_eq_div {S : Subalgebra k K}
    (hS : ∀ f : K, ∃ g ∈ S, ∃ h ∈ S, h ≠ 0 ∧ f = g / h) : IsFractionRing S K := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · have hy : (y : S) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    refine IsUnit.mk0 _ ?_
    intro h0; apply hy; exact Subtype.ext h0
  · obtain ⟨g, hg, h, hh, h0, rfl⟩ := hS z
    have hh0 : (⟨h, hh⟩ : S) ∈ nonZeroDivisors S :=
      mem_nonZeroDivisors_of_ne_zero fun e => h0 (congrArg Subtype.val e)
    refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh0⟩), ?_⟩
    change g / h * h = g
    rw [div_mul_cancel₀ _ h0]
  · have : x = y := Subtype.ext hxy
    rw [this]

theorem valuation_eq_one_of_mul_eq_one {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) (hab : a * b = 1) : w a = 1 := by
  have h : w a * w b = 1 := by rw [← map_mul, hab, map_one]
  refine le_antisymm ha ?_
  calc (1 : ℝ≥0) = w a * w b := h.symm
    _ ≤ w a * 1 := mul_le_mul_of_nonneg_left hb zero_le
    _ = w a := mul_one _

theorem coe_zpow (f : K) (a : ℤ) : ((f ^ a : K) : Ω) = (f : Ω) ^ a := map_zpow₀ K.val f a

theorem prod_fin_cast {α : Type*} [CommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α) :
    ∏ i : Fin n, f (Fin.cast h.symm i) = ∏ i, f i := by
  subst h; rfl

theorem sum_fin_cast {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α) :
    ∑ i : Fin n, f (Fin.cast h.symm i) = ∑ i, f i := by
  subst h; rfl

theorem prop_fin_cast {α : Type*} {m n : ℕ} (h : m = n) (P : ∀ n, (Fin n → α) → Prop) (x : Fin m → α)
    (hx : P m x) : P n (fun i => x (Fin.cast h.symm i)) := by
  subst h; exact hx

theorem isMonomial_of_eq_unit_mul_prod {R' : Subalgebra k K} {n : ℕ} (x : Fin n → R') {e : Ω}
    (he : e ∈ R'.map K.val) (he1 : w e = 1) (hinv : e⁻¹ ∈ R'.map K.val) (a : Fin n → ℤ) (ψ : K)
    (hψ : (ψ : Ω) = e * ∏ i, ((x i : K) : Ω) ^ a i) : Desingularization.IsUnitTimesMonomial R' x ψ := by
  obtain ⟨e', he', rfl⟩ := Subalgebra.mem_map.1 he
  obtain ⟨e'', he'', hinv'⟩ := Subalgebra.mem_map.1 hinv
  have h0 : (e' : Ω) ≠ 0 := by intro h; simp [h] at he1
  have h1 : (⟨e', he'⟩ : R') * ⟨e'', he''⟩ = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change (e' : Ω) * e'' = 1
    rw [show ((e'' : K) : Ω) = (e' : Ω)⁻¹ from hinv', mul_inv_cancel₀ h0]
  refine ⟨⟨⟨e', he'⟩, ⟨e'', he''⟩, h1, by rw [mul_comm]; exact h1⟩, a, ?_⟩
  apply Subtype.ext
  rw [hψ]
  simp [coe_zpow]

theorem exists_unit_mul_prod_of_isMonomial {R' : Subalgebra k K} {n : ℕ} {x : Fin n → R'} {ψ : K}
    (hR : ∀ f : R', Desingularization.restrict w K f ≤ 1) (h : Desingularization.IsUnitTimesMonomial R' x ψ) :
    ∃ e ∈ R'.map K.val, w e = 1 ∧ ∃ a : Fin n → ℤ, (ψ : Ω) = e * ∏ i, ((x i : K) : Ω) ^ a i := by
  obtain ⟨e, a, rfl⟩ := h
  refine ⟨(((e : R') : K) : Ω), coe_mem_map_val_iff.2 (e : R').2, ?_, a, by simp [coe_zpow]⟩
  refine valuation_eq_one_of_mul_eq_one (b := (((e⁻¹ : R'ˣ) : R') : K)) (hR _) (hR _) ?_
  exact congrArg (fun g : R' => ((g : K) : Ω)) e.mul_inv

theorem essFiniteType_localizationAtCenterSubalgebra {B : Subalgebra k Ω} (hB : B.FG) : Algebra.EssFiniteType k (localizationAtCenterSubalgebra w B) := by
  have hBR : B ≤ localizationAtCenterSubalgebra w B := le_localizationAtCenterSubalgebra B
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Algebra B (localizationAtCenterSubalgebra w B) := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  have : IsScalarTower k B (localizationAtCenterSubalgebra w B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid B :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at ha hb ⊢
        rw [ha, hb, one_mul]
      one_mem' := by simp }
  have : IsLocalization M (localizationAtCenterSubalgebra w B) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : B) : Ω) = 1 := y.2
      have h0 : ((y : B) : Ω) ≠ 0 := by intro h; rw [h] at hy; simp at hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : B) : Ω)⁻¹, inv_mem_localizationAtCenterSubalgebra (hBR (y : B).2) hy⟩, ?_⟩
      apply Subtype.ext
      change ((y : B) : Ω) * ((y : B) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_localizationAtCenterSubalgebra.1 z.2
      have h0 : h ≠ 0 := by intro h'; rw [h'] at hh1; simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap B (localizationAtCenterSubalgebra w B) x : localizationAtCenterSubalgebra w B) : Ω) = algebraMap B (localizationAtCenterSubalgebra w B) y :=
        congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  have : Algebra.EssFiniteType B (localizationAtCenterSubalgebra w B) := Algebra.EssFiniteType.of_isLocalization (localizationAtCenterSubalgebra w B) M
  exact Algebra.EssFiniteType.comp k B (localizationAtCenterSubalgebra w B)

end Desingularization.SemistableReduction.Charts.MonomialLocalization
