import Foliation.Curves.GlobalStep.DivisorInequalityOnBlowup

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isNormalizedValuationOf_unique' {E : Set K} {ν ν' : AddValuation K (WithTop ℤ)} (h : IsNormalizedValuationOf ν E)
    (h' : IsNormalizedValuationOf ν' E) (x : K) : ν x = ν' x := by
  have memE : ∀ z, z ∈ E ↔ 0 ≤ ν z := fun z => by rw [← h.1]; rfl
  have memE' : ∀ z, z ∈ E ↔ 0 ≤ ν' z := fun z => by rw [← h'.1]; rfl
  have zero : ∀ z : K, z ≠ 0 → ν z = 0 → ν' z = 0 := by
    intro z hz hv
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν' hz
    have h1 := (memE' z).1 ((memE z).2 (by rw [hv]))
    have h2 := (memE' z⁻¹).1 ((memE z⁻¹).2 (by rw [AddValuation.map_inv, hv, neg_zero]))
    rw [hb] at h1; rw [val_inv_eq_neg_intCast ν' hb] at h2
    have : (0:ℤ) ≤ b := by exact_mod_cast h1
    have : (0:ℤ) ≤ -b := by exact_mod_cast h2
    rw [hb]; congr 1; omega
  obtain ⟨π, hπ⟩ := h.2 1
  have hπ0 : π ≠ 0 := by rintro rfl; rw [AddValuation.map_zero] at hπ; exact WithTop.top_ne_coe hπ
  obtain ⟨p, hp⟩ := exists_int_val_eq_of_ne_zero ν' hπ0
  have hp0 : (0:ℤ) ≤ p := by
    have := (memE' π).1 ((memE π).2 (by rw [hπ]; norm_num)); rw [hp] at this; exact_mod_cast this
  have key : ∀ z : K, z ≠ 0 → ∀ a : ℤ, ν z = a → ν' z = ((a * p : ℤ) : WithTop ℤ) := by
    intro z hz a ha
    rcases le_or_gt 0 a with ha0 | ha0
    · set n := a.toNat with hn
      have hna : (n : ℤ) = a := Int.toNat_of_nonneg ha0
      have hw0 : z / π ^ n ≠ 0 := div_ne_zero hz (pow_ne_zero _ hπ0)
      have hπn : ν (π ^ n) = ((n : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_pow, hπ, nsmul_intCast_eq_mul, mul_one]
      have hπn' : ν' (π ^ n) = (((n : ℤ) * p : ℤ) : WithTop ℤ) := by rw [AddValuation.map_pow, hp, nsmul_intCast_eq_mul]
      have hv : ν (z / π ^ n) = 0 := by
        rw [div_eq_mul_inv, AddValuation.map_mul, ha, val_inv_eq_neg_intCast ν hπn, ← WithTop.coe_add, hna]; simp
      have hv' := zero _ hw0 hv
      have : z = (z / π ^ n) * π ^ n := by field_simp
      rw [this, AddValuation.map_mul, hv', hπn', zero_add, hna]
    · set n := (-a).toNat with hn
      have hna : (n : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have hw0 : z * π ^ n ≠ 0 := mul_ne_zero hz (pow_ne_zero _ hπ0)
      have hπn : ν (π ^ n) = ((n : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_pow, hπ, nsmul_intCast_eq_mul, mul_one]
      have hπn' : ν' (π ^ n) = (((n : ℤ) * p : ℤ) : WithTop ℤ) := by rw [AddValuation.map_pow, hp, nsmul_intCast_eq_mul]
      have hv : ν (z * π ^ n) = 0 := by
        rw [AddValuation.map_mul, ha, hπn, ← WithTop.coe_add, hna]; simp
      have hv' := zero _ hw0 hv
      obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν' hz
      rw [AddValuation.map_mul, hb, hπn', ← WithTop.coe_add] at hv'
      have hb' : b + (n : ℤ) * p = 0 := by exact_mod_cast hv'
      rw [hb]; congr 1; rw [hna] at hb'; linarith
  obtain ⟨y, hy⟩ := h'.2 1
  have hy0 : y ≠ 0 := by rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
  obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hy0
  have h1 := key y hy0 b hb
  rw [hy] at h1
  have hbp : b * p = 1 := by exact_mod_cast h1.symm
  have hp1 : p = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hbp with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  by_cases hx : x = 0
  · rw [hx, AddValuation.map_zero, AddValuation.map_zero]
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx
  rw [key x hx a ha, ha, hp1, mul_one]

theorem addValuation_eq_of_spanIn_eq {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K} (hE : ∀ z ∈ E, 0 ≤ ν z)
    {x y : K} (h : spanIn E {x} = spanIn E {y}) : ν x = ν y := by
  have h1 : x ∈ spanIn E {y} := h ▸ Submodule.subset_span rfl
  have h2 : y ∈ spanIn E {x} := h ▸ Submodule.subset_span rfl
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 h2
  rw [Subalgebra.smul_def, smul_eq_mul] at hu hv
  exact le_antisymm (addValuation_le_of_eq_mul (hE _ v.2) hv.symm) (addValuation_le_of_eq_mul (hE _ u.2) hu.symm)

theorem div_mem_of_spanIn_eq {E : Subalgebra k K} {x y : K} (hy : y ≠ 0) (h : spanIn E {x} = spanIn E {y}) :
    x / y ∈ E := by
  have h1 : x ∈ spanIn E {y} := h ▸ Submodule.subset_span rfl
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 h1
  rw [Subalgebra.smul_def, smul_eq_mul] at hu
  rw [← hu, mul_div_cancel_right₀ _ hy]; exact u.2

theorem addValuation_prod_congr (ν : AddValuation K (WithTop ℤ)) (s : Finset ℕ) (f g : ℕ → K)
    (h : ∀ j ∈ s, ν (f j) = ν (g j)) : ν (∏ j ∈ s, f j) = ν (∏ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, AddValuation.map_mul, AddValuation.map_mul,
      h j (Finset.mem_insert_self j s), ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

theorem addValuation_div_congr (ν : AddValuation K (WithTop ℤ)) {a b a' b' : K} (ha : ν a = ν a') (hb : ν b = ν b') :
    ν (a / b) = ν (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_inv,
    AddValuation.map_inv, ha, hb]

theorem isDeltaLocalEquation_mono {D : Derivation k K K} {X W : Model k K} {m : ℕ} {R R' : Subalgebra k K} {G : K}
    (h : IsDeltaLocalEquation D X W m R G) (hRR' : R ≤ R') : IsDeltaLocalEquation D X W m R' G :=
  ⟨h.1, fun E hE hR'E ν hν OX hOX hd => h.2 E hE (hRR'.trans hR'E) ν hν OX hOX hd⟩

theorem isDeltaLocalEquation_unit_mul {D : Derivation k K K} {X W : Model k K} {m : ℕ} {R : Subalgebra k K} {t u : K}
    (h : IsDeltaLocalEquation D X W m R t) (hu0 : u ≠ 0) (hu : u ∈ R) (hu' : u⁻¹ ∈ R) : IsDeltaLocalEquation D X W m R (u * t) := by
  refine ⟨mul_ne_zero hu0 h.1, fun E hE hRE ν hν OX hOX hd => ?_⟩
  have hν0 : ν u = 0 := by
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hu0
    have h1 := (mem_iff_val_nonneg hν u).1 (hRE hu)
    have h2 := (mem_iff_val_nonneg hν _).1 (hRE hu')
    rw [ha] at h1; rw [val_inv_eq_neg_intCast ν ha] at h2
    have : (0 : ℤ) ≤ a := by exact_mod_cast h1
    have : (0 : ℤ) ≤ -a := by exact_mod_cast h2
    rw [ha]; exact_mod_cast (by omega : a = 0)
  rw [AddValuation.map_mul, hν0, zero_add]
  exact h.2 E hE hRE ν hν OX hOX hd

variable [Desingularization.PerfectBaseField k]

theorem centre_mono_of_le {V : Model k K} (hV : IsNormalVariety V) {S1 S2 T1 T2 : Subalgebra k K} (h12 : S1 ≤ S2)
    (hS2 : IsLocalSubalgebra S2) (hT1 : T1 ∈ V) (hT2 : T2 ∈ V) (hd1 : Dominates S1 T1) (hd2 : Dominates S2 T2) : T1 ≤ T2 := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨A, hA, hT1A, hAV⟩ := (ChartProperties.normalVarietyProperties k).pt hV hT1
  have hAT1 : A ≤ T1 := (hb.spec_iff.1 hT1A).2.1
  obtain ⟨T', ⟨hT'A, hdT'⟩, -⟩ := hb.centre hS2 (hAT1.trans (hd1.1.trans h12))
  have hT'eq : T' = T2 := (ChartProperties.normalVarietyProperties k).dom_eq hV (hAV hT'A) hT2 hS2 hdT' hd2
  subst hT'eq
  intro x hx
  obtain ⟨-, hloc1⟩ := hb.spec_iff.1 hT1A
  obtain ⟨a, ha, b, hb', hbU, rfl⟩ := hloc1.2 x hx
  have hAT' : A ≤ T' := (hb.spec_iff.1 hT'A).2.1
  have hbS2 : IsUnitIn S2 b := ⟨h12 (hd1.1 hbU.1), hbU.2.1, h12 (hd1.1 hbU.2.2)⟩
  have hbT' : IsUnitIn T' b := by
    by_contra hnu
    have hbn : b ∈ nonUnits T' := ⟨hAT' hb', hnu⟩
    exact (hdT'.2 hbn).2 hbS2
  exact T'.mul_mem (hAT' ha) hbT'.2.2 |> fun h => by rw [div_eq_mul_inv]; exact h

end
end Foliation.Curves.GlobalStep
