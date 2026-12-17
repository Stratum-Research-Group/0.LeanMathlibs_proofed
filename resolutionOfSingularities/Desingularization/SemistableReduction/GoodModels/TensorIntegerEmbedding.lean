import Desingularization.SemistableReduction.GoodModels.LevelFormInclusion
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FieldFormSpan

open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding

section
variable {R F : Type u} [CommRing R] [Field F] (Θ : R →+* F)

def IsFractionOfImage (w : F) : Prop := ∃ a b, Θ b ≠ 0 ∧ w = Θ a / Θ b

theorem isFromBase_apply (a : R) : IsFractionOfImage Θ (Θ a) := ⟨a, 1, by simp, by simp⟩

theorem isFromBase_add {w w' : F} (hw : IsFractionOfImage Θ w) (hw' : IsFractionOfImage Θ w') : IsFractionOfImage Θ (w + w') := by
  obtain ⟨a, b, hb, rfl⟩ := hw
  obtain ⟨c, d, hd, rfl⟩ := hw'
  refine ⟨a * d + c * b, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp

theorem isFromBase_mul {w w' : F} (hw : IsFractionOfImage Θ w) (hw' : IsFractionOfImage Θ w') : IsFractionOfImage Θ (w * w') := by
  obtain ⟨a, b, hb, rfl⟩ := hw
  obtain ⟨c, d, hd, rfl⟩ := hw'
  refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
  rw [map_mul, map_mul]
  field_simp

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

noncomputable def emb (L : DiscreteSubfieldOver g B) {O : Type u} [CommRing O] (κ : O ≃+* L.valuation.integer) : O →+* g.Eb :=
  L.E.subtype.comp (L.valuation.integer.subtype.comp κ.toRingHom)

theorem integerEmbedding_injective (L : DiscreteSubfieldOver g B) {O : Type u} [CommRing O] (κ : O ≃+* L.valuation.integer) :
    Function.Injective (emb L κ) :=
  Subtype.val_injective.comp (Subtype.val_injective.comp κ.injective)

theorem integerEmbedding_apply (L : DiscreteSubfieldOver g B) {O : Type u} [CommRing O] (κ : O ≃+* L.valuation.integer) (a : O) :
    emb L κ a = ((κ a : L.E) : g.Eb) := rfl

theorem exists_integerEmbedding_eq (L : DiscreteSubfieldOver g B) {O : Type u} [CommRing O] (κ : O ≃+* L.valuation.integer) (c : g.Eb) (hc : c ∈ L.E)
    (h1 : g.vE c ≤ 1) : ∃ a : O, emb L κ a = c :=
  ⟨κ.symm ⟨⟨c, hc⟩, h1⟩, by rw [integerEmbedding_apply, RingEquiv.apply_symm_apply]⟩

theorem linearIndepOverLevelFieldOverSubfield_basis (L : DiscreteSubfieldOver g B) (L' : DiscreteSubfieldOver g B) {O : Type u} [CommRing O] (κ : O ≃+* L.valuation.integer)
    {O' : Type u} [CommRing O'] [Algebra O O'] (κ' : O' ≃+* L'.valuation.integer)
    (hκ : ∀ a : O, emb L' κ' (algebraMap O O' a) = emb L κ a) {m : ℕ} (b : Module.Basis (Fin m) O O') :
    LinearIndepOverLevelFieldOverSubfield L (fun j => emb L' κ' (b j)) := by
  intro c hc hsum
  by_contra hne
  push Not at hne
  obtain ⟨j1, hj1⟩ := hne
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => g.vE (c j)) ⟨j1, Finset.mem_univ _⟩
  have hv1 : g.vE (c j1) ≠ 0 := (Valuation.ne_zero_iff _).2 hj1
  have hc0 : c j0 ≠ 0 := by
    intro h0
    have := hj0 j1 (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hv1 (le_antisymm this zero_le)
  have hv0 : 0 < g.vE (c j0) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have hd : ∀ j, ∃ a : O, emb L κ a = c j / c j0 := fun j =>
    exists_integerEmbedding_eq L κ _ (L.E.div_mem (hc j) (hc j0)) (by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hj0 j (Finset.mem_univ _)) (le_of_lt hv0))
  choose a ha using hd
  have hs : ∑ j, a j • b j = 0 := by
    apply integerEmbedding_injective L' κ'
    rw [map_zero, map_sum]
    have : ∑ j, emb L' κ' (a j • b j) = (∑ j, c j * emb L' κ' (b j)) / c j0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, hκ, ha]
      ring
    rw [this, hsum, zero_div]
  have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hs j0
  have := ha j0
  rw [h0, map_zero, div_self hc0] at this
  exact zero_ne_one this

theorem exists_eq_integerEmbedding_div (L : DiscreteSubfieldOver g B) {O : Type u} [CommRing O] (κ : O ≃+* L.valuation.integer) (c : g.Eb) (hc : c ∈ L.E) :
    ∃ p q : O, emb L κ q ≠ 0 ∧ c = emb L κ p / emb L κ q := by
  by_cases h1 : g.vE c ≤ 1
  · obtain ⟨p, hp⟩ := exists_integerEmbedding_eq L κ c hc h1
    exact ⟨p, 1, by simp, by simp [hp]⟩
  · have hc0 : c ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨q, hq⟩ := exists_integerEmbedding_eq L κ c⁻¹ (L.E.inv_mem hc) (by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h1)))
    exact ⟨1, q, by rw [hq]; exact inv_ne_zero hc0, by rw [hq, map_one, one_div, inv_inv]⟩

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

open Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding in

theorem tensorProduct_injective_and_isFractionField_of_le : TensorExtensionEmbedding.{u} := by
  intro kk _ g K _ _ L L' h O _ _ _ κ O' _ _ _ _ κ' hκ hfin A _ _ θ hθ hθO Θ hΘ1 hΘ2
  have hκ' : ∀ a : O, Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.emb L'.toDiscreteSubfieldOver κ' (algebraMap O O' a) = Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.emb L.toDiscreteSubfieldOver κ a := hκ
  have hinc1 : ∀ a : A, L'.incl (Θ (a ⊗ₜ 1)) = L.incl (θ a) := fun a => by rw [hΘ1, incl_inclusionOfLE]
  have hinc2 : ∀ y : O', L'.incl (Θ (1 ⊗ₜ y)) = algebraMap g.Eb K (Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.emb L'.toDiscreteSubfieldOver κ' y) := fun y => by
    rw [hΘ2, L'.compat]; rfl
  refine ⟨?_, ?_⟩
  · have := hfin
    have : Module.IsTorsionFree O O' := Module.isTorsionFree_iff_algebraMap_injective.2 fun a a' haa =>
      Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.integerEmbedding_injective L.toDiscreteSubfieldOver κ (by rw [← hκ', ← hκ', haa])
    have : Module.Free O O' := Module.free_of_finite_type_torsion_free'
    let b := (Module.Free.chooseBasis O O').reindex (Fintype.equivFin _)
    let BA := Algebra.TensorProduct.basis A b
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsx := BA.sum_repr x
    have hterm : ∀ j, Θ (BA.repr x j • BA j) = Θ (BA.repr x j ⊗ₜ 1) * Θ (1 ⊗ₜ b j) := fun j => by
      rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hsum : ∑ j, algebraMap g.Eb K (Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.emb L'.toDiscreteSubfieldOver κ' (b j)) * L.incl (θ (BA.repr x j)) = 0 := by
      have := congrArg (fun w => L'.incl (Θ w)) hsx
      simp only [map_sum, hterm, map_mul, hinc1, hinc2, hx, map_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hy := Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield.linearIndepOverFieldFormOverSubfield kk g g.E₀ K L _ _ (fun j => θ (BA.repr x j))
      (Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.linearIndepOverLevelFieldOverSubfield_basis L.toDiscreteSubfieldOver L'.toDiscreteSubfieldOver κ κ' hκ' b) hsum
    have hr : ∀ j, BA.repr x j = 0 := fun j => hθ ((hy j).trans (map_zero θ).symm)
    rw [← hsx]
    simp [hr]
  · intro hfr z
    obtain ⟨n, c, f, hc, hz⟩ := Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield.fieldFormSpannedByLevelFieldOverSubfield kk g g.E₀ K L L' h z
    have hterm : ∀ i, Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.IsFractionOfImage Θ (algebraMap L'.E L'.FormField ⟨c i, hc i⟩ * inclusionOfLE h (f i)) := by
      intro i
      refine Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.isFromBase_mul Θ ?_ ?_
      · obtain ⟨p, q, hq, hpq⟩ := Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.exists_eq_integerEmbedding_div L'.toDiscreteSubfieldOver κ' (c i) (hc i)
        refine ⟨1 ⊗ₜ p, 1 ⊗ₜ q, ?_, ?_⟩
        · intro h0
          apply hq
          have := congrArg L'.incl h0
          rw [hinc2, map_zero] at this
          exact (map_eq_zero_iff _ (algebraMap g.Eb K).injective).1 this
        · apply L'.incl.injective
          rw [map_div₀, hinc2, hinc2, L'.compat, ← map_div₀, ← hpq]
      · obtain ⟨a, b, hb, hab⟩ := hfr (f i)
        refine ⟨a ⊗ₜ 1, b ⊗ₜ 1, ?_, ?_⟩
        · rw [hΘ1]; exact (map_ne_zero _).2 hb
        · rw [hΘ1, hΘ1, hab, map_div₀]
    have hzs : z = ∑ i, algebraMap L'.E L'.FormField ⟨c i, hc i⟩ * inclusionOfLE h (f i) := by
      apply L'.incl.injective
      rw [hz, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, L'.compat, incl_inclusionOfLE]
    rw [hzs]
    exact Finset.sum_induction _ (Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.IsFractionOfImage Θ) (fun _ _ => Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.isFromBase_add Θ) (by simpa using Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.IntegerEmbedding.isFromBase_apply Θ 0) fun i _ => hterm i

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
