import Foliation.Curves.GlobalStep.FramesInvariantIdealsPresentations
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def imageInExtension (O : Subalgebra k K) : Subalgebra k L := O.map (IsScalarTower.toAlgHom k K L)

theorem mem_imageInExtension {O : Subalgebra k K} {y : L} : y ∈ imageInExtension (L := L) O ↔ ∃ a ∈ O, algebraMap K L a = y := by
  simp [imageInExtension, Subalgebra.mem_map]

theorem isValuationSubalgebra_top : IsValuationSubalgebra (⊤ : Subalgebra k L) := fun _ => Or.inl trivial

theorem exists_isValuationSubalgebra_extension_not_mem {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {x : K} (hx : x ∉ O) :
    ∃ O3 : Subalgebra k L, IsValuationSubalgebra O3 ∧ imageInExtension O ≤ O3 ∧ algebraMap K L x ∉ O3 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  have hxi : x⁻¹ ∈ O := (hO x).resolve_left hx
  let A : Subring L := (imageInExtension (L := L) O).toSubring
  have hxiA : algebraMap K L x⁻¹ ∈ A := mem_imageInExtension.2 ⟨_, hxi, rfl⟩
  let I : Ideal A := Ideal.span {⟨_, hxiA⟩}
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨c0, hc0, hc0e⟩ := mem_imageInExtension.1 c.2
    have : algebraMap K L (c0 * x⁻¹) = 1 := by
      rw [map_mul, hc0e]; exact congrArg Subtype.val hc
    rw [← map_one (algebraMap K L)] at this
    have h2 := (algebraMap K L).injective this
    apply hx
    have : x = c0 := by field_simp at h2; exact h2.symm
    exact this ▸ hc0
  obtain ⟨B, hAB, hBn⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmem : algebraMap K L x⁻¹ ∈ B.nonunits :=
    hBn ⟨⟨_, hxiA⟩, Ideal.subset_span rfl, rfl⟩
  have hk : IsValuationRingOver k B := by
    intro c
    apply hAB
    show algebraMap k L c ∈ imageInExtension (L := L) O
    exact mem_imageInExtension.2 ⟨algebraMap k K c, O.algebraMap_mem c, (IsScalarTower.algebraMap_apply k K L c).symm⟩
  refine ⟨subalgebraOfValuationSubring B hk, mem_or_inv_mem_subalgebraOfValuationSubring B hk, fun y hy => hAB hy, fun hxB => ?_⟩
  have hxB' : algebraMap K L x ∈ B := hxB
  rw [map_inv₀, ValuationSubring.inv_mem_nonunits_iff] at hmem
  rcases hmem with h0 | h0
  · exact hx0 ((map_eq_zero_iff _ (algebraMap K L).injective).1 h0)
  · exact h0 hxB'

theorem isValuationSubalgebra_mem_span_eq_zero_or_multiple {O3 B : Subalgebra k L} (hO : IsValuationSubalgebra O3) (hB : B ≤ O3) {S : Set L} {y : L}
    (hy : y ∈ Submodule.span B S) : y = 0 ∨ ∃ s ∈ S, ∃ c ∈ O3, y = c * s := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Or.inr ⟨x, hx, 1, O3.one_mem, (one_mul x).symm⟩
  | zero => exact Or.inl rfl
  | add x z _ _ hx hz =>
    rcases hx with rfl | ⟨s, hs, c, hc, rfl⟩
    · rw [zero_add]; exact hz
    rcases hz with rfl | ⟨s', hs', c', hc', rfl⟩
    · rw [add_zero]; exact Or.inr ⟨s, hs, c, hc, rfl⟩
    by_cases h0 : s = 0
    · subst h0; rw [mul_zero, zero_add]; exact Or.inr ⟨s', hs', c', hc', rfl⟩
    by_cases h0' : s' = 0
    · subst h0'; rw [mul_zero, add_zero]; exact Or.inr ⟨s, hs, c, hc, rfl⟩
    rcases hO (s' / s) with h | h
    · refine Or.inr ⟨s, hs, c + c' * (s' / s), O3.add_mem hc (O3.mul_mem hc' h), ?_⟩
      field_simp
    · rw [inv_div] at h
      refine Or.inr ⟨s', hs', c * (s / s') + c', O3.add_mem (O3.mul_mem hc h) hc', ?_⟩
      field_simp
  | smul b x _ hx =>
    rcases hx with rfl | ⟨s, hs, c, hc, rfl⟩
    · rw [smul_zero]; exact Or.inl rfl
    refine Or.inr ⟨s, hs, (b : L) * c, O3.mul_mem (hB b.2) hc, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]

variable [Desingularization.PerfectBaseField k]

theorem mem_icl_of_forall_isValuationSubalgebra_extension {R : Subalgebra k K} {S : Set K} (hS : S.Finite) {x : K}
    (h : ∀ O3 : Subalgebra k L, IsValuationSubalgebra O3 → imageInExtension R ≤ O3 →
      ∃ s ∈ S, ∃ c ∈ O3, algebraMap K L x = c * algebraMap K L s) : x ∈ Desingularization.LogRegularModels.integralClosureIdeal R S := by
  rw [(ChartProperties.integralClosureAxioms k).val]
  intro O hO hRO
  by_contra hxO
  obtain ⟨s1, hs1, -, -, -⟩ := h ⊤ isValuationSubalgebra_top le_top
  obtain ⟨g, hgS, hgspan⟩ := ((ChartProperties.subalgebraSpectrumProperties k).val hO).2.2 S hS ⟨s1, hs1⟩
  have hsub : ∀ s ∈ S, ∃ d ∈ O, s = d * g := by
    intro s hs
    have : s ∈ spanIn O {g} := hgspan ▸ Submodule.subset_span hs
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨d, d.2, by rw [← hd, Subalgebra.smul_def, smul_eq_mul]⟩
  have hxg : x ∉ spanIn O {g} := hgspan ▸ hxO
  by_cases hg0 : g = 0
  · subst hg0
    obtain ⟨s, hs, c, -, hc⟩ := h ⊤ isValuationSubalgebra_top le_top
    obtain ⟨d, -, rfl⟩ := hsub s hs
    rw [mul_zero, map_zero, mul_zero, map_eq_zero_iff _ (algebraMap K L).injective] at hc
    rw [hc] at hxg; exact hxg (Submodule.zero_mem _)
  have hxgO : x / g ∉ O := by
    intro hm; apply hxg
    refine Submodule.mem_span_singleton.2 ⟨⟨x / g, hm⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]; field_simp
  obtain ⟨O3, hO3, hle, hno⟩ := exists_isValuationSubalgebra_extension_not_mem (L := L) hO hxgO
  obtain ⟨s, hs, c, hc, hce⟩ := h O3 hO3 (le_trans (fun y hy => by
    obtain ⟨a, ha, rfl⟩ := mem_imageInExtension.1 hy; exact mem_imageInExtension.2 ⟨a, hRO ha, rfl⟩) hle)
  obtain ⟨d, hd, rfl⟩ := hsub s hs
  apply hno
  have hdm : algebraMap K L d ∈ O3 := hle (mem_imageInExtension.2 ⟨d, hd, rfl⟩)
  have : algebraMap K L (x / g) = c * algebraMap K L d := by
    rw [map_div₀, hce, map_mul]
    have : algebraMap K L g ≠ 0 := (map_ne_zero _).2 hg0
    field_simp
  rw [this]; exact O3.mul_mem hc hdm

end
end Foliation.Curves.GlobalStep
