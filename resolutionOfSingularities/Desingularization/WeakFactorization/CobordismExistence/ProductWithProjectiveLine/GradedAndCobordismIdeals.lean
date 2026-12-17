import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.ProductIsVariety
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_gradedIdeal_iff {i : K →ₐ[k] L} {z : L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k L} {f : L} :
    f ∈ gradedIdeal i z Y J0 Jinf R' ↔ (z ∈ R' ∧ f ∈ _root_.Desingularization.LogRegularModels.spanIn R' (homogeneousGenerators i z Y J0 Set.univ 1 R')) ∨
      (z ∉ R' ∧ f ∈ _root_.Desingularization.LogRegularModels.spanIn R' (homogeneousGenerators i z Y Jinf Set.univ (-1) R')) := by
  exact Iff.rfl

theorem pullbackIdeal_eq (i : K →ₐ[k] L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R' : Subalgebra k L) :
    pullbackIdeal i Y I R' = _root_.Desingularization.LogRegularModels.spanIn R' {f | ∃ R ∈ Y, LiesOver i R' R ∧ ∃ g ∈ I R, f = i g} := rfl

theorem map_mem_adjoinElement {i : K →ₐ[k] L} {A : Subalgebra k K} {v : L} {a : K} (ha : a ∈ A) : i a ∈ adjoinElement i A v := by
  exact map_le_adjoinElement i A v (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)

private theorem le_of_mem_spec' {B R : Subalgebra k L} (h : R ∈ _root_.Desingularization.LogRegularModels.spec B) : B ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt B p

private theorem isValuation_comap_of_isValuation (φ : K →ₐ[k] L) {O' : Subalgebra k L}
    (hO' : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O') : ∀ x : K, x ∈ Subalgebra.comap φ O' ∨ x⁻¹ ∈ Subalgebra.comap φ O' := by
  intro x
  rcases hO' (φ x) with h | h
  · exact Or.inl h
  · right
    show φ x⁻¹ ∈ O'
    rw [map_inv₀]
    exact h

private theorem dominates_comap_of_liesOver (φ : K →ₐ[k] L) {O' T : Subalgebra k L} {R : Subalgebra k K}
    (hO' : _root_.Desingularization.LogRegularModels.Dominates O' T) (h : Desingularization.WeakFactorization.BirationalCobordism.LiesOver φ T R) :
    _root_.Desingularization.LogRegularModels.Dominates (Subalgebra.comap φ O') R := by
  have hinj : Function.Injective φ := φ.toRingHom.injective
  refine ⟨fun x hx => hO'.1 (h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)), ?_⟩
  rintro x ⟨hxR, hnu⟩
  have hmap : φ x ∈ _root_.Desingularization.LogRegularModels.nonUnits (Subalgebra.map φ R) := by
    refine ⟨Subalgebra.mem_map.2 ⟨x, hxR, rfl⟩, ?_⟩
    rintro ⟨-, hne, hinv⟩
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hinv
    rw [← map_inv₀] at hyx
    have hyx' : y = x⁻¹ := hinj hyx
    refine hnu ⟨hxR, fun hx0 => hne (by rw [hx0, map_zero]), hyx' ▸ hy⟩
  obtain ⟨hO'x, hnu'⟩ := hO'.2 (h.2 hmap)
  refine ⟨hO'x, ?_⟩
  rintro ⟨-, hne, hinv⟩
  refine hnu' ⟨hO'x, (map_ne_zero φ).2 hne, ?_⟩
  rw [← map_inv₀]
  exact hinv

theorem exists_unique_base_of_mem_spec (i : K →ₐ[k] L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {A : Subalgebra k K} (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y)
    {v : L} {R' : Subalgebra k L} (h : R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i A v)) :
    ∃ R ∈ _root_.Desingularization.LogRegularModels.spec A, LiesOver i R' R ∧ ∀ R₁ ∈ Y, LiesOver i R' R₁ → R₁ = R := by
  obtain ⟨R, hR, hlies, -⟩ := exists_base_of_mem_spec_adjoinElement i h
  refine ⟨R, hR, hlies, fun R₁ hR₁ hlies₁ => ?_⟩
  obtain ⟨p, hp, hR'p⟩ := h
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
    rw [hR'p]; exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp
  obtain ⟨O', hO'val, hO'dom⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hloc
  exact hY.2 R₁ hR₁ R (hAY hR) (Subalgebra.comap i O') (isValuation_comap_of_isValuation i hO'val)
    (dominates_comap_of_liesOver i hO'dom hlies₁) (dominates_comap_of_liesOver i hO'dom hlies)

variable {i : K →ₐ[k] L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {S : Set K}

private theorem image_mem_spanIn_of_mem_spanIn (φ : K →ₐ[k] L) {R : Subalgebra k K} {T : Subalgebra k L}
    (hle : Subalgebra.map φ R ≤ T) {S' : Set K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S') :
    φ x ∈ _root_.Desingularization.LogRegularModels.spanIn T (φ '' S') := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have hr : φ r ∈ T := hle (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
    have e : φ (r • a) = (⟨φ r, hr⟩ : T) • φ a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ ha

private theorem spanIn_subset {R : Subalgebra k K} {S' : Set K} (h : S' ⊆ R) :
    _root_.Desingularization.LogRegularModels.spanIn R S' ⊆ R := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 ha

private theorem spanIn_eq_spanIn_one_of_unit {T : Subalgebra k L} {U : Set L} (hU : U ⊆ T) {u : L}
    (hu : u ∈ U) (hu0 : u ≠ 0) (hui : u⁻¹ ∈ T) :
    _root_.Desingularization.LogRegularModels.spanIn T U = _root_.Desingularization.LogRegularModels.spanIn T {1} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, hU hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have e : (1 : L) = (⟨u⁻¹, hui⟩ : T) • u := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact (inv_mul_cancel₀ hu0).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hu)

theorem generatedOn_pullbackIdeal (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y) (hS : S ⊆ A)
    (hIS : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, I R = _root_.Desingularization.LogRegularModels.spanIn R S) (v : L) : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (adjoinElement i A v) (pullbackIdeal i Y I) (i '' S) := by
  refine ⟨?_, fun R' hR' => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact map_le_adjoinElement i A v (Subalgebra.mem_map.2 ⟨s, hS hs, rfl⟩)
  obtain ⟨R₀, hR₀, hlies, huniq⟩ := exists_unique_base_of_mem_spec i hY hAY hR'
  have hle : Subalgebra.map i R₀ ≤ R' := hlies.1
  have key : Submodule.span R' {f | ∃ R ∈ Y, Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R' R ∧ ∃ g ∈ I R, f = i g} =
      Submodule.span R' (i '' S) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨R, hR, hl, g, hg, rfl⟩
      rw [huniq R hR hl, hIS R₀ hR₀] at hg
      exact image_mem_spanIn_of_mem_spanIn i hle hg
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      apply Submodule.subset_span
      refine ⟨R₀, hAY hR₀, hlies, s, ?_, rfl⟩
      rw [hIS R₀ hR₀]
      exact Submodule.subset_span hs
  rw [pullbackIdeal_eq]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [key]

theorem cobordismIdeals_zero : cobordismIdeals I 0 = I := by
  simp [Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals]
theorem cobordismIdeals_succ (n : ℕ) : cobordismIdeals I (n + 1) = oneIdeal := by
  simp [Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals]

theorem generatedOn_gradedIdeal (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y) (hS : S ⊆ A)
    (hIS : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, I R = _root_.Desingularization.LogRegularModels.spanIn R S) (z : L) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (adjoinElement i A z) (gradedIdeal i z Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)) (i '' S ∪ {z}) := by
  refine ⟨?_, fun R' hR' => ?_⟩
  · rintro _ (⟨s, hs, rfl⟩ | hx)
    · exact map_le_adjoinElement i A z (Subalgebra.mem_map.2 ⟨s, hS hs, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact mem_adjoinElement_self i A z
  obtain ⟨R₀, hR₀, hlies, huniq⟩ := exists_unique_base_of_mem_spec i hY hAY hR'
  have hle : Subalgebra.map i R₀ ≤ R' := hlies.1
  have hzR' : z ∈ R' := le_of_mem_spec' hR' (mem_adjoinElement_self i A z)
  have h1 : (1 : K) ∈ Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals I 1 R₀ := by
    simp [Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals, Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal]
  have key : Submodule.span R' (Desingularization.WeakFactorization.BirationalCobordism.homogeneousGenerators i z Y (Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals I) Set.univ 1 R') =
      Submodule.span R' (i '' S ∪ {z}) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, -, R, hR, hl, g, hg, rfl⟩
      have hRR : R = R₀ := huniq R hR hl
      subst hRR
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        rw [cobordismIdeals_zero, hIS R hR₀] at hg
        have hmem := image_mem_spanIn_of_mem_spanIn i hle hg
        simp only [Nat.cast_zero, mul_zero, zpow_zero, mul_one]
        exact Submodule.span_mono Set.subset_union_left hmem
      · obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
        rw [cobordismIdeals_succ] at hg
        have hg' : g ∈ R := hg
        have hig : i g ∈ R' := hle (Subalgebra.mem_map.2 ⟨g, hg', rfl⟩)
        have hc : i g * z ^ n ∈ R' := R'.mul_mem hig (R'.pow_mem hzR' n)
        have e : i g * z ^ ((1 : ℤ) * ((n + 1 : ℕ) : ℤ)) = (⟨i g * z ^ n, hc⟩ : R') • z := by
          rw [Subalgebra.smul_def, smul_eq_mul, one_mul, zpow_natCast, pow_succ, mul_assoc]
        rw [e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_right _ rfl))
    · rw [Submodule.span_le]
      rintro x (⟨s, hs, rfl⟩ | hx)
      · apply Submodule.subset_span
        refine ⟨0, Set.mem_univ _, R₀, hAY hR₀, hlies, s, ?_, ?_⟩
        · rw [cobordismIdeals_zero, hIS R₀ hR₀]
          exact Submodule.subset_span hs
        · simp
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        apply Submodule.subset_span
        exact ⟨1, Set.mem_univ _, R₀, hAY hR₀, hlies, 1, h1, by simp⟩
  ext f
  rw [mem_gradedIdeal_iff]
  have e : _root_.Desingularization.LogRegularModels.spanIn R' (Desingularization.WeakFactorization.BirationalCobordism.homogeneousGenerators i z Y (Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals I) Set.univ 1 R') =
      _root_.Desingularization.LogRegularModels.spanIn R' (i '' S ∪ {z}) := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [key]
  rw [← e]
  constructor
  · rintro (⟨-, hf⟩ | ⟨hz, -⟩)
    · exact hf
    · exact absurd hzR' hz
  · intro hf
    exact Or.inl ⟨hzR', hf⟩

theorem generatedOn_gradedIdeal_inv (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y) (hS : S ⊆ A)
    (hIS : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, I R = _root_.Desingularization.LogRegularModels.spanIn R S) {z : L} (hz0 : z ≠ 0) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (adjoinElement i A z⁻¹) (gradedIdeal i z Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)) {1} := by
  refine ⟨?_, fun R' hR' => ?_⟩
  · rintro _ hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact (adjoinElement i A z⁻¹).one_mem
  obtain ⟨R₀, hR₀, hlies, huniq⟩ := exists_unique_base_of_mem_spec i hY hAY hR'
  have hzinv : z⁻¹ ∈ R' := le_of_mem_spec' hR' (mem_adjoinElement_self i A z⁻¹)
  have hAR₀ : A ≤ R₀ := le_of_mem_spec' hR₀
  by_cases hz : z ∈ R'
  · have e : Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal i z Y (Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R' =
        _root_.Desingularization.LogRegularModels.spanIn R' (Desingularization.WeakFactorization.BirationalCobordism.homogeneousGenerators i z Y (Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals I) Set.univ 1 R') := by
      ext f
      rw [mem_gradedIdeal_iff]
      constructor
      · rintro (⟨-, hf⟩ | ⟨hz', -⟩)
        · exact hf
        · exact absurd hz hz'
      · intro hf
        exact Or.inl ⟨hz, hf⟩
    rw [e]
    refine spanIn_eq_spanIn_one_of_unit ?_ (u := z) ?_ hz0 hzinv
    · rintro _ ⟨a, -, R, hR, hl, g, hg, rfl⟩
      have hRR : R = R₀ := huniq R hR hl
      subst hRR
      have hgR : g ∈ R := by
        rcases Nat.eq_zero_or_pos a with ha | ha
        · subst ha
          rw [cobordismIdeals_zero, hIS R hR₀] at hg
          exact spanIn_subset (fun s hs => hAR₀ (hS hs)) hg
        · obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
          rw [cobordismIdeals_succ] at hg
          exact hg
      have hig : i g ∈ R' := hl.1 (Subalgebra.mem_map.2 ⟨g, hgR, rfl⟩)
      show i g * z ^ ((1 : ℤ) * (a : ℤ)) ∈ R'
      rw [one_mul, zpow_natCast]
      exact R'.mul_mem hig (R'.pow_mem hz a)
    · have h1 : (1 : K) ∈ Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals I 1 R₀ := by
        simp [Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals, Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal]
      exact ⟨1, Set.mem_univ _, R₀, hAY hR₀, hlies, 1, h1, by simp⟩
  · have e : Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal i z Y (Desingularization.WeakFactorization.BirationalCobordism.cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R' =
        _root_.Desingularization.LogRegularModels.spanIn R' (Desingularization.WeakFactorization.BirationalCobordism.homogeneousGenerators i z Y (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) Set.univ (-1) R') := by
      ext f
      rw [mem_gradedIdeal_iff]
      constructor
      · rintro (⟨hz', -⟩ | ⟨-, hf⟩)
        · exact absurd hz' hz
        · exact hf
      · intro hf
        exact Or.inr ⟨hz, hf⟩
    rw [e]
    refine spanIn_eq_spanIn_one_of_unit ?_ (u := 1) ?_ one_ne_zero (by rw [inv_one]; exact R'.one_mem)
    · rintro _ ⟨a, -, R, hR, hl, g, hg, rfl⟩
      have hgR : g ∈ R := hg
      have hig : i g ∈ R' := hl.1 (Subalgebra.mem_map.2 ⟨g, hgR, rfl⟩)
      show i g * z ^ ((-1 : ℤ) * (a : ℤ)) ∈ R'
      rw [neg_one_mul, zpow_neg, zpow_natCast, ← inv_pow]
      exact R'.mul_mem hig (R'.pow_mem hzinv a)
    · exact ⟨0, Set.mem_univ _, R₀, hAY hR₀, hlies, 1, R₀.one_mem, by simp⟩

end
end Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
