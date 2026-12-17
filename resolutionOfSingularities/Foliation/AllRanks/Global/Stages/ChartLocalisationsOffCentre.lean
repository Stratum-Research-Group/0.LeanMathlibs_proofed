import Foliation.AllRanks.Global.Stages.ChainAgreesOffCentre

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem locE_awayE_eq_locE_comap [Desingularization.PerfectBaseField k] (ch : Subalgebra k E) {g : E} (hg : g ∈ ch) (hg0 : g ≠ 0)
    (Q' : Ideal (awayE ch g)) (hQ' : Q'.IsPrime) :
    locE (awayE ch g) Q' = locE ch (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE ch g))) := by
  have hb : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hle := subalgebra_le_awayE ch g
  have hgQ : (⟨g, hle hg⟩ : awayE ch g) ∉ Q' := by
    intro h
    have h1 : (⟨g⁻¹, inv_mem_awayE_self ch g⟩ : awayE ch g) * ⟨g, hle hg⟩ = 1 :=
      Subtype.ext (inv_mul_cancel₀ hg0)
    exact hQ'.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ Q'.mul_mem_left _ h))
  apply le_antisymm
  · apply InitialCharts.localizationAt_le_of_inv_mem
    · apply InitialCharts.awayE_le_of_le_inv_mem (InitialCharts.le_localizationAt ch _)
      exact InitialCharts.inv_mem_localizationAt (b := ⟨g, hg⟩) hgQ
    · intro b hb'
      obtain ⟨m, hm⟩ := (hb.mem_away hg hg0).1 b.2
      have hb'q : (⟨g ^ m * b, hm⟩ : ch) ∉ Q'.comap (Subalgebra.inclusion hle) := by
        intro h
        have h2 : (⟨g, hle hg⟩ : awayE ch g) ^ m * b ∈ Q' := by
          have : Subalgebra.inclusion hle ⟨g ^ m * b, hm⟩ = (⟨g, hle hg⟩ : awayE ch g) ^ m * b :=
            Subtype.ext (by simp)
          rw [← this]; exact h
        rcases hQ'.mem_or_mem h2 with h3 | h3
        · exact hgQ (hQ'.mem_of_pow_mem _ h3)
        · exact hb' h3
      have hinv := InitialCharts.inv_mem_localizationAt hb'q
      have hb0 : (b : E) ≠ 0 := fun h0 => hb' (by rw [show b = 0 from Subtype.ext h0]; exact Q'.zero_mem)
      have e : (b : E)⁻¹ = g ^ m * (g ^ m * (b : E))⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg0), one_mul]
      rw [e]
      exact (locE ch _).mul_mem ((locE ch _).pow_mem (InitialCharts.le_localizationAt ch _ hg) _) hinv
  · exact (dominates_locE_comap hle Q' hQ').1

theorem liesOver_of_liesOver_of_dominates (K : IntermediateField k E) {B : Subalgebra k E} {Q : Ideal B} {R R₁ : Subalgebra k K}
    (hl : LiesOverPoint K B Q R) (h : Dominates R R₁) : LiesOverPoint K B Q R₁ := by
  refine ⟨(Subalgebra.map_mono h.1).trans hl.1, ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hnu⟩
  have hyN : y ∈ nonUnits R₁ := ⟨hy, fun hU => hnu (isUnitIn_toE_coe_of_isUnitIn K hU)⟩
  exact hl.2 (coe_mem_nonUnits_toE K (h.2 hyN))

theorem toE_away_eq_awayE_toE (K : IntermediateField k E) (A : Subalgebra k K) (h : K) :
    Statement.mapToExtension K (away A h) = awayE (Statement.mapToExtension K A) ((h : K) : E) := by
  unfold away awayE Statement.mapToExtension
  rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton, ← Subalgebra.coe_map, map_inv₀]
  rfl

theorem exists_common_basicOpen_of_mem_spec [Desingularization.PerfectBaseField k] {K : IntermediateField k E} {A₀ A₀' R : Subalgebra k K} (hA₀ : IsAffineChart A₀)
    (hA₀' : IsAffineChart A₀') (hRA : R ∈ spec A₀) (hRA' : R ∈ spec A₀') :
    ∃ f ∈ A₀, ∃ g' ∈ A₀', IsUnitIn R f ∧ IsUnitIn R g' ∧ away A₀ f = away A₀' g' := by
  have hb : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hA₀R : A₀ ≤ R := (hb.spec_iff.1 hRA).2.1
  have hA₀'R : A₀' ≤ R := (hb.spec_iff.1 hRA').2.1
  obtain ⟨t', ht'⟩ := hA₀'.1
  obtain ⟨f, hfA, hfU, ht'f⟩ := hb.spread hRA (t'.finite_toSet)
    (fun y hy => hA₀'R (ht' ▸ Algebra.subset_adjoin hy))
  have hA₀'f : A₀' ≤ away A₀ f := by rw [← ht']; exact Algebra.adjoin_le ht'f
  obtain ⟨t, ht⟩ := hA₀.1
  obtain ⟨g', hg'A, hg'U, htg'⟩ := hb.spread hRA' ((t.finite_toSet).union (Set.finite_singleton f⁻¹))
    (by
      rintro y (hy | hy)
      · exact hA₀R (ht ▸ Algebra.subset_adjoin hy)
      · rw [Set.mem_singleton_iff.1 hy]; exact hfU.2.2)
  have hA₀g' : A₀ ≤ away A₀' g' := by rw [← ht]; exact Algebra.adjoin_le (fun y hy => htg' (Or.inl hy))
  have hfi : f⁻¹ ∈ away A₀' g' := htg' (Or.inr rfl)
  have hf0 : f ≠ 0 := hfU.2.1
  have hg'0 : g' ≠ 0 := hg'U.2.1
  obtain ⟨m, hm⟩ := (hb.mem_away hfA hf0).1 (hA₀'f hg'A)
  have hfmg0 : f ^ m * g' ≠ 0 := mul_ne_zero (pow_ne_zero _ hf0) hg'0
  have hfU' : IsUnitIn R (f * (f ^ m * g')) := by
    refine ⟨R.mul_mem hfU.1 (R.mul_mem (R.pow_mem hfU.1 _) hg'U.1), mul_ne_zero hf0 hfmg0, ?_⟩
    rw [mul_inv, mul_inv, ← inv_pow]
    exact R.mul_mem hfU.2.2 (R.mul_mem (R.pow_mem hfU.2.2 _) hg'U.2.2)
  refine ⟨f * (f ^ m * g'), A₀.mul_mem hfA hm, g', hg'A, hfU', hg'U, le_antisymm ?_ ?_⟩
  ·
    show Algebra.adjoin k _ ≤ _
    apply Algebra.adjoin_le
    rintro y (hy | hy)
    · exact hA₀g' hy
    · rw [Set.mem_singleton_iff.1 hy, mul_inv, mul_inv, ← inv_pow]
      have hg'i : g'⁻¹ ∈ away A₀' g' := Algebra.subset_adjoin (Or.inr rfl)
      exact Subalgebra.mul_mem _ hfi (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hfi _) hg'i)
  ·
    have hA₀le : A₀ ≤ away A₀ (f * (f ^ m * g')) := fun y hy => Algebra.subset_adjoin (Or.inl hy)
    have hinv : (f * (f ^ m * g'))⁻¹ ∈ away A₀ (f * (f ^ m * g')) := Algebra.subset_adjoin (Or.inr rfl)
    have hfi' : f⁻¹ ∈ away A₀ (f * (f ^ m * g')) := by
      have e : f⁻¹ = (f ^ m * g') * (f * (f ^ m * g'))⁻¹ := by
        field_simp
      rw [e]; exact Subalgebra.mul_mem _ (hA₀le hm) hinv
    have hfle : away A₀ f ≤ away A₀ (f * (f ^ m * g')) := by
      apply Algebra.adjoin_le
      rintro y (hy | hy)
      · exact hA₀le hy
      · rw [Set.mem_singleton_iff.1 hy]; exact hfi'
    show Algebra.adjoin k _ ≤ _
    apply Algebra.adjoin_le
    rintro y (hy | hy)
    · exact hfle (hA₀'f hy)
    · rw [Set.mem_singleton_iff.1 hy]
      have e : g'⁻¹ = f ^ (m + 1) * (f * (f ^ m * g'))⁻¹ := by
        field_simp
        ring
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hA₀le hfA) _) hinv

end Foliation.AllRanks.Global.Stages
