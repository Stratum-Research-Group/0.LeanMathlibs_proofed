import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.AlgebraicIndependentResidues
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem val_injective : Function.Injective (K.val) := Subtype.val_injective

theorem map_comap_val_of_le {S : Subalgebra k Ω} (h : S ≤ K.toSubalgebra) : (S.comap K.val).map K.val = S := by
  ext f
  simp only [Subalgebra.mem_map, Subalgebra.mem_comap]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hf
    exact ⟨⟨f, h hf⟩, hf, rfl⟩

theorem coe_mem_map_val_iff {S : Subalgebra k K} {f : K} : (f : Ω) ∈ S.map K.val ↔ f ∈ S := by
  simp only [Subalgebra.mem_map]
  constructor
  · rintro ⟨g, hg, hgf⟩
    have hgf' : g = f := Subtype.ext hgf
    rwa [← hgf']
  · intro hf
    exact ⟨f, hf, rfl⟩

theorem map_val_le_toSubalgebra (S : Subalgebra k K) : S.map K.val ≤ K.toSubalgebra := by
  rintro _ ⟨g, -, rfl⟩
  exact g.2

theorem exists_div_iff_mem_centerSubalgebra (S : Subalgebra k K) (f : K) :
    (∃ g ∈ S, ∃ h ∈ S, Desingularization.restrict w K h = 1 ∧ f = g / h) ↔ (f : Ω) ∈ centerSubalgebra w (S.map K.val) := by
  rw [mem_centerSubalgebra]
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
    intro h0
    apply hy
    exact Subtype.ext h0
  · obtain ⟨g, hg, h, hh, h0, rfl⟩ := hS z
    have hh0 : (⟨h, hh⟩ : S) ∈ nonZeroDivisors S :=
      mem_nonZeroDivisors_of_ne_zero fun e => h0 (congrArg Subtype.val e)
    refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh0⟩), ?_⟩
    change g / h * h = g
    rw [div_mul_cancel₀ _ h0]
  · have hxy' : x = y := Subtype.ext hxy
    rw [hxy']

theorem eq_one_of_mul_eq_one {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) (hab : a * b = 1) : w a = 1 := by
  have h : w a * w b = 1 := by rw [← map_mul, hab, map_one]
  refine le_antisymm ha ?_
  calc (1 : ℝ≥0) = w a * w b := h.symm
    _ ≤ w a * 1 := mul_le_mul_of_nonneg_left hb zero_le
    _ = w a := mul_one _

theorem coe_zpow (f : K) (a : ℤ) : ((f ^ a : K) : Ω) = (f : Ω) ^ a := map_zpow₀ K.val f a

theorem prod_comp_finCast {α : Type*} [CommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α) :
    ∏ i : Fin n, f (Fin.cast h.symm i) = ∏ i, f i := by
  subst h
  rfl

theorem sum_comp_finCast {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α) :
    ∑ i : Fin n, f (Fin.cast h.symm i) = ∑ i, f i := by
  subst h
  rfl

theorem prop_comp_finCast {α : Type*} {m n : ℕ} (h : m = n) (P : ∀ n, (Fin n → α) → Prop) (x : Fin m → α)
    (hx : P m x) : P n (fun i => x (Fin.cast h.symm i)) := by
  subst h
  exact hx

theorem isUnitTimesMonomial_of_eq_mul_prod_zpow {R' : Subalgebra k K} {n : ℕ} (x : Fin n → R') {e : Ω}
    (he : e ∈ R'.map K.val) (he1 : w e = 1) (hinv : e⁻¹ ∈ R'.map K.val) (a : Fin n → ℤ) (ψ : K)
    (hψ : (ψ : Ω) = e * ∏ i, ((x i : K) : Ω) ^ a i) : Desingularization.IsUnitTimesMonomial R' x ψ := by
  obtain ⟨e', he', rfl⟩ := Subalgebra.mem_map.1 he
  obtain ⟨e'', he'', hinv'⟩ := Subalgebra.mem_map.1 hinv
  have h0 : (e' : Ω) ≠ 0 := by
    intro h
    simp [h] at he1
  have h1 : (⟨e', he'⟩ : R') * ⟨e'', he''⟩ = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change (e' : Ω) * e'' = 1
    rw [show ((e'' : K) : Ω) = (e' : Ω)⁻¹ from hinv', mul_inv_cancel₀ h0]
  refine ⟨⟨⟨e', he'⟩, ⟨e'', he''⟩, h1, by rw [mul_comm]; exact h1⟩, a, ?_⟩
  apply Subtype.ext
  rw [hψ]
  simp [coe_zpow]

theorem exists_eq_mul_prod_zpow_of_isUnitTimesMonomial {R' : Subalgebra k K} {n : ℕ} {x : Fin n → R'} {ψ : K}
    (hR : ∀ f : R', Desingularization.restrict w K f ≤ 1) (h : Desingularization.IsUnitTimesMonomial R' x ψ) :
    ∃ e ∈ R'.map K.val, w e = 1 ∧ ∃ a : Fin n → ℤ, (ψ : Ω) = e * ∏ i, ((x i : K) : Ω) ^ a i := by
  obtain ⟨e, a, rfl⟩ := h
  refine ⟨(((e : R') : K) : Ω), coe_mem_map_val_iff.2 (e : R').2, ?_, a, by simp [coe_zpow]⟩
  refine eq_one_of_mul_eq_one (b := (((e⁻¹ : R'ˣ) : R') : K)) (hR _) (hR _) ?_
  exact congrArg (fun g : R' => ((g : K) : Ω)) e.mul_inv

theorem essFiniteType_centerSubalgebra_of_fg {B : Subalgebra k Ω} (hB : B.FG) : Algebra.EssFiniteType k (centerSubalgebra w B) := by
  have hBR : B ≤ centerSubalgebra w B := le_centerSubalgebra B
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Algebra B (centerSubalgebra w B) := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  have : IsScalarTower k B (centerSubalgebra w B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid B :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at ha hb ⊢
        rw [ha, hb, one_mul]
      one_mem' := by simp }
  have : IsLocalization M (centerSubalgebra w B) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : B) : Ω) = 1 := y.2
      have h0 : ((y : B) : Ω) ≠ 0 := by
        intro h
        rw [h] at hy
        simp at hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : B) : Ω)⁻¹, inv_mem_centerSubalgebra (hBR (y : B).2) hy⟩, ?_⟩
      apply Subtype.ext
      change ((y : B) : Ω) * ((y : B) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_centerSubalgebra.1 z.2
      have h0 : h ≠ 0 := by
        intro h'
        rw [h'] at hh1
        simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap B (centerSubalgebra w B) x : centerSubalgebra w B) : Ω) = algebraMap B (centerSubalgebra w B) y :=
        congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  have : Algebra.EssFiniteType B (centerSubalgebra w B) := Algebra.EssFiniteType.of_isLocalization (centerSubalgebra w B) M
  exact Algebra.EssFiniteType.comp k B (centerSubalgebra w B)

theorem multiplicativelyIndependentValues_restrict_iff {m : ℕ} (x : Fin m → K) : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x ↔ Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω)) := by
  simp only [Desingularization.MultiplicativelyIndependentValues, Desingularization.restrict, Valuation.comap_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i => ?_, h2⟩
  · exact fun h => h1 i (Subtype.ext h)
  · exact fun h => h1 i (by simp [h])

variable {κ : Subfield Ω} {L : IntermediateField κ Ω}

theorem rationalRank_restrict_eq_of_coe_eq (h : (L : Set Ω) = K) : Desingularization.rationalRank (Desingularization.restrict w L) = Desingularization.rationalRank (Desingularization.restrict w K) := by
  have hm : ∀ f, f ∈ L ↔ f ∈ K := fun f => Set.ext_iff.1 h f
  unfold Desingularization.rationalRank
  congr 1
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => ⟨x i, (hm _).1 (x i).2⟩, (multiplicativelyIndependentValues_restrict_iff _).2 ((multiplicativelyIndependentValues_restrict_iff x).1 hx)⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun i => ⟨x i, (hm _).2 (x i).2⟩, (multiplicativelyIndependentValues_restrict_iff _).2 ((multiplicativelyIndependentValues_restrict_iff x).1 hx)⟩

theorem restrict_algebraMap_eq_one_of_isAffineModel {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) : ∀ c : κ, c ≠ 0 → Desingularization.restrict w L (algebraMap κ L c) = 1 := fun c hc =>
  eq_one_of_mul_eq_one (w := w) (a := (c : Ω)) (b := ((c⁻¹ : κ) : Ω)) (hA.2.1 _ (hA.ground_subset _ c.2)) (hA.2.1 _ (hA.ground_subset _ (c⁻¹).2))
    (by rw [← Subfield.coe_mul, mul_inv_cancel₀ hc]; rfl)

theorem essFiniteType_of_isAffineModel (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (h : (L : Set Ω) = K) {A : Subalgebra k Ω}
    (hA : IsAffineModel κ w K A) : Algebra.EssFiniteType κ L := by
  obtain ⟨S, hS⟩ := toGroundSubalgebra_fg hk hA
  refine IntermediateField.essFiniteType_iff.2 ⟨S, le_antisymm ?_ fun f hf => ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    have hz' : z ∈ toGroundSubalgebra A hA.ground_subset := hS ▸ Algebra.subset_adjoin hz
    rw [h]
    exact hA.le_toSubalgebra hz'
  · obtain ⟨g, hg, d, hd, rfl⟩ := (hA.2.2 f).1 (Set.ext_iff.1 h f |>.1 hf)
    have key : ∀ z ∈ A, z ∈ IntermediateField.adjoin κ (S : Set Ω) := fun z hz =>
      IntermediateField.algebra_adjoin_le_adjoin κ (S : Set Ω) (by rw [hS]; exact hz)
    exact div_mem (key g hg) (key d hd)

theorem isAffineModel_ofGroundSubalgebra (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {A₀ : Subalgebra k Ω} (hA₀ : IsAffineModel κ w K A₀)
    {B : Subalgebra κ Ω} (hB : B.FG) (h1 : ∀ f ∈ B, w f ≤ 1) (hK : ∀ f, f ∈ K ↔ ∃ g ∈ B, ∃ h ∈ B, f = g / h) :
    IsAffineModel κ w K (ofGroundSubalgebra hk B) := by
  obtain ⟨S, rfl⟩ := hB
  exact ⟨⟨fun c hc => (Algebra.adjoin κ (S : Set Ω)).algebraMap_mem ⟨c, hc⟩, hA₀.1.2.1, S, ofGroundSubalgebra_adjoin hk _⟩, h1, hK⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials
