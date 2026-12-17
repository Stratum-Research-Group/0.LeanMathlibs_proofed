import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.CommonDenominators
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.IntegerMaximalIdeal
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem isIntegral_of_isIntegralElem_of_map_mem {K : Type*} [CommRing K] {O : Type*} [CommRing O] [Algebra O K]
    {R : Type*} [CommRing R] (h : R →+* K) (S : Subalgebra O K) (hS : ∀ r, h r ∈ S) {x : K}
    (hx : h.IsIntegralElem x) : IsIntegral S x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (h.codRestrict S hS), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem mem_adjoin_field_of_mem_adjoin_integer {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (s : Set K) {x : K} (hx : x ∈ Algebra.adjoin vC.integer s) : x ∈ Algebra.adjoin C s := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact (Algebra.adjoin C s).algebraMap_mem (r : C)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem adjoin_field_fg_of_fg {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) (hA : A.FG) : (Algebra.adjoin C (A : Set K)).FG := by
  obtain ⟨s, rfl⟩ := hA
  refine ⟨s, le_antisymm (Algebra.adjoin_mono Algebra.subset_adjoin) (Algebra.adjoin_le ?_)⟩
  intro x hx
  exact mem_adjoin_field_of_mem_adjoin_integer _ hx

theorem essFiniteType_of_fg_of_generatesFractionField {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) (hA : A.FG) (hf : GeneratesFractionField A) : Algebra.EssFiniteType C K := by
  obtain ⟨s, rfl⟩ := hA
  rw [Algebra.essFiniteType_iff]
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hf x
  exact ⟨b, mem_adjoin_field_of_mem_adjoin_integer _ hb, isUnit_iff_ne_zero.mpr hb0, by
    rw [div_mul_cancel₀ _ hb0]; exact mem_adjoin_field_of_mem_adjoin_integer _ ha⟩

theorem exists_mul_isIntegral_of_isIntegral_adjoin_field {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) {x : K} (hx : IsIntegral (Algebra.adjoin C (A : Set K)) x) :
    ∃ c : vC.integer, c ≠ 0 ∧ IsIntegral A (algebraMap vC.integer K c * x) := by
  let f : A →+* Algebra.adjoin C (A : Set K) :=
    (algebraMap A K).codRestrict (Algebra.adjoin C (A : Set K)) (fun a => Algebra.subset_adjoin a.2)
  let M : Submonoid A :=
    { carrier := {a | ∃ c : vC.integer, c ≠ 0 ∧ algebraMap vC.integer A c = a}
      one_mem' := ⟨1, one_ne_zero, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
        exact ⟨c * d, mul_ne_zero hc hd, map_mul _ _ _⟩ }
  obtain ⟨m, ⟨c, hc, rfl⟩, hm⟩ := exists_mul_isIntegralElem_comp_of_denominators f (algebraMap (Algebra.adjoin C (A : Set K)) K) M (by
    intro y
    obtain ⟨c, hc, hcy⟩ := exists_mul_mem_of_mem_adjoin_field A y y.2
    exact ⟨algebraMap vC.integer A c, ⟨c, hc, rfl⟩, ⟨⟨_, hcy⟩, Subtype.ext rfl⟩⟩) x hx
  exact ⟨c, hc, isIntegral_integer_subalgebra_of_isIntegralElem _ A (fun r => r.2) hm⟩

theorem exists_finset_nonzero_denominator_of_isIntegral {C : Type u} [Field C] {vC : Valuation C ℝ≥0} (hF : IntegralClosureFiniteOverField C) {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) (hA : A.FG) (hf : GeneratesFractionField A) :
    ∃ b' : Finset K, (∀ β ∈ b', IsIntegral A β) ∧ ∀ T : Subalgebra vC.integer K, A ≤ T → (b' : Set K) ⊆ T →
      ∀ x, IsIntegral A x → ∃ c : vC.integer, c ≠ 0 ∧ algebraMap vC.integer K c * x ∈ T := by
  classical
  obtain ⟨bC, hbC⟩ := hF K (Algebra.adjoin C (A : Set K)) (essFiniteType_of_fg_of_generatesFractionField A hA hf) (adjoin_field_fg_of_fg A hA)
  have h1 : ∀ β ∈ bC, ∃ c : vC.integer, c ≠ 0 ∧ IsIntegral A (algebraMap vC.integer K c * β) :=
    fun β hβ => exists_mul_isIntegral_of_isIntegral_adjoin_field A ((hbC β).mpr (Submodule.subset_span hβ))
  choose! cf hcf0 hcfi using h1
  refine ⟨bC.image (fun β => algebraMap vC.integer K (cf β) * β), ?_, ?_⟩
  · intro β hβ
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp hβ
    exact hcfi β' hβ'
  · intro T hAT hbT x hx
    have hx' : IsIntegral (Algebra.adjoin C (A : Set K)) x :=
      isIntegral_of_isIntegralElem_of_map_mem (algebraMap A K) _ (fun r => Algebra.subset_adjoin r.2) hx
    have key : ∀ z ∈ Submodule.span (Algebra.adjoin C (A : Set K)) (bC : Set K),
        ∃ c : vC.integer, c ≠ 0 ∧ algebraMap vC.integer K c * z ∈ T := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem β hβ =>
        exact ⟨cf β, hcf0 β hβ, hbT (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hβ)))⟩
      | zero => exact ⟨1, one_ne_zero, by rw [mul_zero]; exact zero_mem _⟩
      | add x y _ _ hx hy =>
        obtain ⟨c, hc, hcx⟩ := hx
        obtain ⟨d, hd, hdy⟩ := hy
        refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
        have : algebraMap vC.integer K (c * d) * (x + y)
            = algebraMap vC.integer K d * (algebraMap vC.integer K c * x)
              + algebraMap vC.integer K c * (algebraMap vC.integer K d * y) := by
          rw [map_mul]; ring
        rw [this]
        exact add_mem (mul_mem (T.algebraMap_mem d) hcx) (mul_mem (T.algebraMap_mem c) hdy)
      | smul a x _ hx =>
        obtain ⟨c, hc, hcx⟩ := hx
        obtain ⟨d, hd, hda⟩ := exists_mul_mem_of_mem_adjoin_field A a a.2
        refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
        have : algebraMap vC.integer K (c * d) * (a • x)
            = (algebraMap vC.integer K d * (a : K)) * (algebraMap vC.integer K c * x) := by
          rw [map_mul, Algebra.smul_def]
          change _ * ((a : K) * x) = _
          ring
        rw [this]
        exact mul_mem (hAT hda) hcx
    exact key x ((hbC x).mp hx')

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
