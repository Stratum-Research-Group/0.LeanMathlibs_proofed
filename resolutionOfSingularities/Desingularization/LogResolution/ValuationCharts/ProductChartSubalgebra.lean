import Desingularization.LogResolution.ValuationCharts.GaussTuples
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization.AdjoinFractions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

abbrev adjoinRange (K : IntermediateField k Ω) (a : Fin N → Ω) : IntermediateField k Ω := K ⊔ adjoin k (Set.range a)

def productChartSubalgebra (C : ValuationChart w K) (a : Fin N → Ω) : Subalgebra k Ω := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a))

noncomputable def evalAt (K : IntermediateField k Ω) (a : Fin N → Ω) (p : MvPolynomial (Fin N) K) : Ω :=
  MvPolynomial.eval₂ (K.val : K →+* Ω) a p

theorem apply_mem_adjoinRange (i : Fin N) : a i ∈ adjoinRange K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinRange K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem mem_adjoinRange_of_mem_productChartSubalgebra (C : ValuationChart w K) : ∀ f ∈ productChartSubalgebra C a, f ∈ adjoinRange K a := by
  intro f hf
  refine centerSubalgebra_le_toSubalgebra (K := adjoinRange K a) (sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)) hf
  · exact (le_sup_left : K ≤ adjoinRange K a) (C.mem_of_mem_centerRing hg)
  · rintro _ ⟨i, rfl⟩; exact apply_mem_adjoinRange i

theorem valuation_le_one_of_mem_productChartSubalgebra (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (ha : ∀ i, w (a i) = 1) (C : ValuationChart w K) :
    ∀ f ∈ productChartSubalgebra C a, w f ≤ 1 :=
  centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) (by rintro _ ⟨i, rfl⟩; exact (ha i).le))

theorem sup_adjoin_le_productChartSubalgebra (C : ValuationChart w K) : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ productChartSubalgebra C a := le_centerSubalgebra _

theorem centerRing_le_productChartSubalgebra (C : ValuationChart w K) : C.R ≤ productChartSubalgebra C a := le_sup_left.trans (sup_adjoin_le_productChartSubalgebra C)

theorem productChartSubalgebra_mono {C C' : ValuationChart w K} (h : C.R ≤ C'.R) : productChartSubalgebra C a ≤ productChartSubalgebra C' a := centerSubalgebra_mono (sup_le_sup_right h _)

theorem exists_finset_generators_productChartSubalgebra {κg : Subfield Ω} (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κg) : (∀ c ∈ κg, c ∈ C.R) ∧ ∃ S : Finset Ω, (↑S ⊆ (productChartSubalgebra C a : Set Ω)) ∧
    ∀ f ∈ productChartSubalgebra C a, ∃ g ∈ Algebra.adjoin k ((κg : Set Ω) ∪ S), ∃ h ∈ Algebra.adjoin k ((κg : Set Ω) ∪ S), w h = 1 ∧ f = g / h := by
  classical
  obtain ⟨B, hB, hR'⟩ := hC
  have hR : C.R = centerSubalgebra w B := SetLike.coe_injective (hR'.trans (coe_centerSubalgebra (w := w) B).symm)
  obtain ⟨s0, hs0⟩ := hB.exists_finset_eq_adjoin_union
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  refine ⟨fun c hc => hBR (hB.ground_subset c hc), s0 ∪ Finset.univ.image a, fun x hx => ?_, fun f hf => ?_⟩
  · rw [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact centerRing_le_productChartSubalgebra C (hBR (hs0 ▸ Algebra.subset_adjoin (Or.inr hx)))
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      exact sup_adjoin_le_productChartSubalgebra C ((le_sup_right : _ ≤ C.R ⊔ _) (Algebra.subset_adjoin hx))
  · have hle : productChartSubalgebra C a ≤ centerSubalgebra w (Algebra.adjoin k ((κg : Set Ω) ∪ ((s0 ∪ Finset.univ.image a : Finset Ω) : Set Ω))) := by
      refine centerSubalgebra_le_of_le_centerSubalgebra (sup_le ?_ ?_)
      · rw [hR, hs0]
        exact centerSubalgebra_mono (Algebra.adjoin_mono (Set.union_subset_union_right _ (by simp)))
      · exact (Algebra.adjoin_mono (fun x hx => Or.inr (by simpa using Or.inr hx))).trans (le_centerSubalgebra _)
    exact mem_centerSubalgebra.1 (hle hf)

theorem exists_monomial_denominator_of_isDominatedBy {C C' : ValuationChart w K} (hle : C.IsDominatedBy C') : ∀ f ∈ productChartSubalgebra C' a, ∃ b ∈ productChartSubalgebra C a, f * b ∈ productChartSubalgebra C a ∧
    ∃ u ∈ productChartSubalgebra C' a, w u = 1 ∧ ∃ m : Fin C'.r → ℤ, b = u * laurentMonomial C'.x m := by
  let A := C.R ⊔ Algebra.adjoin k (Set.range a)
  let T : Subalgebra k Ω :=
    { carrier := {g | C'.HasMonomialDenIn A g}
      mul_mem' := fun hf hg => ValuationChart.HasMonomialDenIn.mul hf hg
      add_mem' := fun hf hg => ValuationChart.HasMonomialDenIn.add hf hg
      algebraMap_mem' := fun c => ValuationChart.HasMonomialDenIn.of_mem (A.algebraMap_mem c) }
  have hT : C'.R ⊔ Algebra.adjoin k (Set.range a) ≤ T := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨b, hb, hm, hfb⟩ := hle.1.2 f hf
      exact ⟨b, (le_sup_left : C.R ≤ A) hb, hm, (le_sup_left : C.R ≤ A) hfb⟩
    · rintro _ ⟨i, rfl⟩
      exact ValuationChart.HasMonomialDenIn.of_mem ((le_sup_right : _ ≤ A) (Algebra.subset_adjoin ⟨i, rfl⟩))
  intro f hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := mem_centerSubalgebra.1 hf
  have h0 : h ≠ 0 := by intro h'; rw [h', map_zero] at h1; exact zero_ne_one h1
  obtain ⟨bg, hbg, mg, hg'⟩ := hT hg
  obtain ⟨bh, hbh, mh, hh'⟩ := hT hh
  obtain ⟨e, he, he1, m, hm⟩ := (C'.isMonomial_iff).1 (mh.mul mg)
  refine ⟨h * bh * bg, sup_adjoin_le_productChartSubalgebra C (mul_mem hh' hbg), ?_, h * e, mul_mem (sup_adjoin_le_productChartSubalgebra C' hh) (centerRing_le_productChartSubalgebra C' he),
    by rw [map_mul, h1, he1, one_mul], m, ?_⟩
  · have : g / h * (h * bh * bg) = g * bg * bh := by field_simp
    rw [this]; exact sup_adjoin_le_productChartSubalgebra C (mul_mem hg' hbh)
  · rw [mul_assoc, hm, mul_assoc]

end Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
