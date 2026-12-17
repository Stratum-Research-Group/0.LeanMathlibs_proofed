import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegrallyClosedAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field L] [Algebra k L]

def laurentRingAway (i : K →ₐ[k] L) (W : Subalgebra vk.integer K) {ι : Type} [Fintype ι] (v : ι → L) : Subalgebra vk.integer L :=
  away (W.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a)

section
variable (i : K →ₐ[k] L) (W : Subalgebra vk.integer K) {ι : Type} [Fintype ι] (v : ι → L)

theorem sup_adjoin_le_laurentRingAway : W.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) ≤ laurentRingAway i W v :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem prod_inv_mem_laurentRingAway : (∏ a, v a)⁻¹ ∈ laurentRingAway i W v := Algebra.subset_adjoin (Or.inr rfl)

theorem mem_laurentRingAway (a : ι) : v a ∈ laurentRingAway i W v := sup_adjoin_le_laurentRingAway i W v (mem_sup_adjoin_range _ v a)

theorem map_mem_laurentRingAway {f : K} (hf : f ∈ W) : i f ∈ laurentRingAway i W v :=
  sup_adjoin_le_laurentRingAway i W v ((le_sup_left : W.map (i.restrictScalars vk.integer) ≤ _) ((map_mem_map_iff i W f).2 hf))

theorem inv_mem_laurentRingAway (hv0 : ∀ a, v a ≠ 0) (a : ι) : (v a)⁻¹ ∈ laurentRingAway i W v := by
  classical
  have hP0 : (∏ b ∈ Finset.univ.erase a, v b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => hv0 b
  have e : (v a)⁻¹ = (∏ a, v a)⁻¹ * ∏ b ∈ Finset.univ.erase a, v b := by
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a), mul_inv, mul_assoc, inv_mul_cancel₀ hP0,
      mul_one]
  rw [e]
  exact mul_mem (prod_inv_mem_laurentRingAway i W v) (prod_mem fun b _ => mem_laurentRingAway i W v b)

theorem mem_laurentRingAway_of_isIntegral (hB : SpecLocalizationProperties vk) {W : Subalgebra vk.integer K} (hW : IsPoint W) (hv : AlgebraicIndependent i.fieldRange v)
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    ∀ x : L, IsIntegral (laurentRingAway i W v) x → x ∈ laurentRingAway i W v := by
  have hpt := hB.pt hW
  haveI : IsIntegrallyClosed W := hpt.2.2.2.2.2.1
  haveI : IsIntegrallyClosed (W.map (i.restrictScalars vk.integer)) :=
    IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective W (i.restrictScalars vk.integer) i.toRingHom.injective).toRingEquiv
  haveI := isIntegrallyClosed_sup_adjoin (W.map (i.restrictScalars vk.integer)) v (algebraicIndependent_of_le_fieldRange i _ (mem_fieldRange_of_mem_map i W) v hv)
  have hm : (∏ a, v a) ∈ W.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) :=
    prod_mem fun a _ => mem_sup_adjoin_range _ v a
  have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv.ne_zero a
  haveI : IsIntegrallyClosed (laurentRingAway i W v) :=
    isIntegrallyClosed_away hB (W.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) hm hm0
  apply mem_of_isIntegral_of_isIntegrallyClosed (laurentRingAway i W v)
  intro z
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_of_adjoin_eq_top i W hpt.2.2.1 v htop z
  exact ⟨a, sup_adjoin_le_laurentRingAway i W v ha, b, sup_adjoin_le_laurentRingAway i W v hb, hb0, rfl⟩
end

theorem idealPow_subset {π : IdealSheaf vk K} {W : Subalgebra vk.integer K} (h : π W ⊆ W) (n : ℕ) : idealPow π n W ⊆ W := by
  have h1 : Submodule.span W (π W) ≤ 1 :=
    Submodule.span_le.2 fun f hf => Submodule.mem_one.2 ⟨⟨f, h hf⟩, rfl⟩
  have h2 : ∀ n : ℕ, Submodule.span W (π W) ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (ih ha)
      obtain ⟨z, rfl⟩ := Submodule.mem_one.1 (h1 hb)
      exact Submodule.mem_one.2 ⟨y * z, by rw [map_mul]⟩
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (h2 n hx)
  exact y.2

theorem one_mem_idealPow {π : IdealSheaf vk K} {W : Subalgebra vk.integer K} (h : (1 : K) ∈ π W) (n : ℕ) : (1 : K) ∈ idealPow π n W := by
  have := Submodule.pow_mem_pow (Submodule.span W (π W)) (Submodule.subset_span h) n
  rw [one_pow] at this
  exact this

theorem cubeChart_eq_laurentRingAway (i : K →ₐ[k] L) {π : IdealSheaf vk K} {W : Subalgebra vk.integer K} {ι : Type} [Fintype ι] (v : ι → L) (N : ι → ℕ)
    (hsub : π W ⊆ W) (h1 : (1 : K) ∈ π W) (hv0 : ∀ a, v a ≠ 0)
    (hnorm : ∀ x : L, IsIntegral (laurentRingAway i W v) x → x ∈ laurentRingAway i W v) : cubeChart i W π v N = laurentRingAway i W v := by
  unfold cubeChart
  have hin : Algebra.adjoin vk.integer ((W.map (i.restrictScalars vk.integer) : Set L) ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' idealPow π (N a) W) =
      laurentRingAway i W v := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x ((hx | ⟨a, rfl⟩) | hx)
      · exact sup_adjoin_le_laurentRingAway i W v ((le_sup_left : W.map (i.restrictScalars vk.integer) ≤ _) hx)
      · exact mem_laurentRingAway i W v a
      · obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
        obtain ⟨f, hf, rfl⟩ := hx
        show i f / v a ∈ _
        rw [div_eq_mul_inv]
        exact mul_mem (map_mem_laurentRingAway i W v (idealPow_subset hsub _ hf)) (inv_mem_laurentRingAway i W v hv0 a)
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · refine (sup_le (fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl hy))) (Algebra.adjoin_le ?_) :
          W.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) ≤ _) hx
        rintro _ ⟨a, rfl⟩
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, ← Finset.prod_inv_distrib]
        refine prod_mem fun a _ => Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, 1, one_mem_idealPow h1 _, ?_⟩))
        simp
  rw [hin]
  exact normalization_eq_self _ hnorm

theorem laurentRingAway_le_laurentSubalgebra (i : K →ₐ[k] L) (w : SeminormPoint vk K) {ι : Type} [Fintype ι] (v : ι → L) (hv0 : ∀ a, v a ≠ 0) :
    laurentRingAway i w.R v ≤ laurentSubalgebra (i := i) (w := w) (v := v) := by
  apply Algebra.adjoin_le
  rintro x (hx | hx)
  · refine (sup_le (fun y hy => ?_) (Algebra.adjoin_le ?_) :
      w.R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) ≤ laurentSubalgebra (i := i) (w := w) (v := v)) hx
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy
      exact isInLaurentRing_map_of_mem hf
    · rintro _ ⟨a, rfl⟩
      exact isInLaurentRing_generator a
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
    exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ hm0, map_one]⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
