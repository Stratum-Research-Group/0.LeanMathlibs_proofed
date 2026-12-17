import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ChartGroup
open scoped BigOperators

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap

section
variable {R : Type u} [CommRing R]

lemma sum_shift_index (c d m : ℕ) (F : ℕ → ℕ → R) (hF : ∀ e f, (e < c ∨ f < d) → F e f = 0) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (c + d + m), F x.1 x.2 =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, F (x.1 + c) (x.2 + d) := by
  let g : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun x => (x.1 + c, x.2 + d), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)⟩
  have : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, F (x.1 + c) (x.2 + d) =
      ∑ y ∈ (Finset.HasAntidiagonal.antidiagonal m).map g, F y.1 y.2 := by
    rw [Finset.sum_map]; rfl
  rw [this]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    show x.1 + c + (x.2 + d) = c + d + m
    omega
  · intro y hy hny
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    refine hF _ _ ?_
    by_contra hc
    push Not at hc
    apply hny
    rw [Finset.mem_map]
    refine ⟨(y.1 - c, y.2 - d), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · show (y.1 - c + c, y.2 - d + d) = y
      exact Prod.ext (by show y.1 - c + c = y.1; omega) (by show y.2 - d + d = y.2; omega)

variable (ψ : R →+* PowerSeries R)

def IteratedProperty (y : R) : Prop := ∀ l m, PowerSeries.coeff l (ψ (PowerSeries.coeff m (ψ y))) =
  ((l + m).choose l : R) * PowerSeries.coeff (l + m) (ψ y)

variable {ψ}

lemma iterate_mul {y z : R} (hy : IteratedProperty ψ y) (hz : IteratedProperty ψ z) : IteratedProperty ψ (y * z) := by
  unfold IteratedProperty at hy hz
  intro l m
  rw [map_mul, PowerSeries.coeff_mul, map_sum, map_sum]
  simp_rw [map_mul, PowerSeries.coeff_mul]
  simp_rw [hy, hz]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  have hv : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (l + m),
      ((l + m).choose l : R) * (PowerSeries.coeff x.1 (ψ y) * PowerSeries.coeff x.2 (ψ z)) =
      ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal l,
        ((x.1.choose cd.1 : R) * PowerSeries.coeff x.1 (ψ y)) *
          ((x.2.choose cd.2 : R) * PowerSeries.coeff x.2 (ψ z)) := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun cd _ => ?_
    push_cast; ring
  rw [Finset.sum_congr rfl hv]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cd hcd => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hcd
  rw [← hcd, sum_shift_index cd.1 cd.2 m (fun e f => ((e.choose cd.1 : R) * PowerSeries.coeff e (ψ y)) *
      ((f.choose cd.2 : R) * PowerSeries.coeff f (ψ z)))]
  · refine Finset.sum_congr rfl fun ab _ => ?_
    rw [add_comm ab.1 cd.1, add_comm ab.2 cd.2]
  · intro e f h
    rcases h with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [Nat.choose_eq_zero_of_lt h]; simp

lemma iterate_add {y z : R} (hy : IteratedProperty ψ y) (hz : IteratedProperty ψ z) : IteratedProperty ψ (y + z) := by
  intro l m
  simp only [map_add, hy l m, hz l m, mul_add]

lemma iterate_neg {y : R} (hy : IteratedProperty ψ y) : IteratedProperty ψ (-y) := by
  intro l m
  simp only [map_neg, hy l m, mul_neg]

lemma iterate_zero : IteratedProperty ψ 0 := by intro l m; simp

lemma iterate_one : IteratedProperty ψ 1 := by
  intro l m
  rw [map_one, PowerSeries.coeff_one, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true, map_one, PowerSeries.coeff_one, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
  · rw [if_neg hm.ne', if_neg (by omega), map_zero, mul_zero, map_zero]

lemma iterate_C {a : R} (ha : ψ a = PowerSeries.C a) : IteratedProperty ψ a := by
  intro l m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ha, PowerSeries.coeff_C, if_pos rfl, ha, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
  · rw [ha, PowerSeries.coeff_C, if_neg hm.ne', map_zero, map_zero, PowerSeries.coeff_C,
      if_neg (by omega), mul_zero]

def iteratedSubring (ψ : R →+* PowerSeries R) : Subring R where
  carrier := {y | IteratedProperty ψ y}
  mul_mem' := iterate_mul
  one_mem' := iterate_one
  add_mem' := iterate_add
  zero_mem' := iterate_zero
  neg_mem' := iterate_neg

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isClosed_setOf_eqOn (KK : Subfield P) (hK : IsClosed (KK : Set P)) {ι : Type*}
    (f g : ι → KK → P) (hf : ∀ i a b, ‖f i a - f i b‖ ≤ ‖(a : P) - b‖)
    (hg : ∀ i a b, ‖g i a - g i b‖ ≤ ‖(a : P) - b‖) :
    IsClosed {y : P | ∃ h : y ∈ KK, ∀ i, f i ⟨y, h⟩ = g i ⟨y, h⟩} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have hyK : y ∈ KK := by
    have : y ∈ closure (KK : Set P) := closure_mono (by intro z hz; exact hz.1) hy
    rwa [hK.closure_eq] at this
  refine ⟨hyK, fun i => ?_⟩
  have key : ∀ ε : ℝ, 0 < ε → ‖f i ⟨y, hyK⟩ - g i ⟨y, hyK⟩‖ < ε := by
    intro ε hε
    obtain ⟨b, ⟨hbK, hb⟩, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
    rw [dist_eq_norm] at hd
    have e : f i ⟨y, hyK⟩ - g i ⟨y, hyK⟩ =
        (f i ⟨y, hyK⟩ - f i ⟨b, hbK⟩) + (g i ⟨b, hbK⟩ - g i ⟨y, hyK⟩) := by rw [hb i]; ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (hf i _ _) hd
    · refine lt_of_le_of_lt (hg i _ _) ?_
      rw [norm_sub_rev]; exact hd
  by_contra hne
  have hpos : 0 < ‖f i ⟨y, hyK⟩ - g i ⟨y, hyK⟩‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  exact lt_irrefl _ (key _ hpos)

lemma isClosed_setOf_mapsTo (KK : Subfield P) (hK : IsClosed (KK : Set P)) {ι : Type*} (C : Set P)
    (hC : IsClosed C) (f : ι → KK → P) (hf : ∀ i a b, ‖f i a - f i b‖ ≤ ‖(a : P) - b‖) :
    IsClosed {y : P | ∃ h : y ∈ KK, ∀ i, f i ⟨y, h⟩ ∈ C} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have hyK : y ∈ KK := by
    have : y ∈ closure (KK : Set P) := closure_mono (by intro z hz; exact hz.1) hy
    rwa [hK.closure_eq] at this
  refine ⟨hyK, fun i => ?_⟩
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b, ⟨hbK, hb⟩, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
  refine ⟨_, hb i, ?_⟩
  rw [dist_eq_norm] at hd ⊢
  exact lt_of_le_of_lt (hf i _ _) hd

end

section
variable {R : Type u} [CommRing R] {α β : Type} [Finite α]

lemma projection_subst_inl (g : α → β) (hg : Function.Injective g) (f : MvPowerSeries α R) :
    projection (MvPowerSeries.subst (fun m => (MvPowerSeries.X (Sum.inl (g m)) : MvPowerSeries (β ⊕ Fin 1) R)) f) =
      PowerSeries.C (MvPowerSeries.constantCoeff f) := by
  classical
  have hs : MvPowerSeries.HasSubst
      (fun m => (MvPowerSeries.X (Sum.inl (g m)) : MvPowerSeries (β ⊕ Fin 1) R)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _
  ext k
  rw [coeff_projection, MvPowerSeries.coeff_subst hs, PowerSeries.coeff_C]
  have hmon : ∀ d : α →₀ ℕ, (d.prod fun s e => (MvPowerSeries.X (Sum.inl (g s)) :
      MvPowerSeries (β ⊕ Fin 1) R) ^ e) =
      MvPowerSeries.monomial (Finsupp.mapDomain (Sum.inl ∘ g) d) 1 := by
    intro d
    rw [MvPowerSeries.monomial_one_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]
    rfl
  simp_rw [hmon, MvPowerSeries.coeff_monomial]
  rw [finsum_eq_single _ 0]
  · simp only [Finsupp.mapDomain_zero, Finsupp.single_eq_zero, smul_eq_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    split_ifs <;> simp
  · intro d hd
    rw [if_neg, smul_zero]
    intro he
    apply hd
    ext s
    have := congrArg (fun F : β ⊕ Fin 1 →₀ ℕ => F (Sum.inl (g s))) he
    rw [show (Sum.inl (g s) : β ⊕ Fin 1) = (Sum.inl ∘ g) s from rfl,
      Finsupp.mapDomain_apply_of_injective (Sum.inl_injective.comp hg), Finsupp.single_apply] at this
    simpa using this.symm

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IteratedComparisonMap
