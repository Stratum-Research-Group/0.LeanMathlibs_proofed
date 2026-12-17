import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BlowupChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem dominates_refl (A : Subalgebra k K) : Dominates A A := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {O R S : Subalgebra k K} (h1 : Dominates O R) (h2 : Dominates R S) : Dominates O S :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨P, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec_of_dominates {C R₀ R' S : Subalgebra k K} (h0 : R₀ ∈ spec C) (hC : C ≤ R') (hd : Dominates S R')
    (h0S : R₀ ≤ S) : R₀ ≤ R' := by
  obtain ⟨P, -, rfl⟩ := h0
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hC hx
  · have hb0 : (b : K) ≠ 0 := by
      intro h
      apply hb
      have : b = 0 := Subtype.ext h
      rw [this]
      exact Submodule.zero_mem _
    have hbR' : (b : K) ∈ R' := hC b.2
    by_contra hn
    have hnon : (b : K) ∈ nonUnitsIn R' := ⟨hbR', fun hu => hn hu.2.2⟩
    apply (hd.2 hnon).2
    exact ⟨h0S (Algebra.subset_adjoin (Or.inl b.2)), hb0,
      h0S (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))⟩

theorem isChartPoint_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsChartPoint R := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem isFractionField_of_mem_spec (hB : ChartAxioms k) {C R₀ : Subalgebra k K} (h0 : R₀ ∈ spec C) (hf : IsFractionField R₀) :
    IsFractionField C := by
  have hl := (hB.spec_iff.1 h0).2
  intro x
  obtain ⟨u, hu, w, hw, hw0, rfl⟩ := hf x
  obtain ⟨a1, ha1, b1, hb1, hu1, rfl⟩ := hl.2 u hu
  obtain ⟨a2, ha2, b2, hb2, hu2, rfl⟩ := hl.2 w hw
  have hb10 : b1 ≠ 0 := hu1.2.1
  have hb20 : b2 ≠ 0 := hu2.2.1
  have ha20 : a2 ≠ 0 := by
    rintro rfl
    simp at hw0
  refine ⟨a1 * b2, C.mul_mem ha1 hb2, b1 * a2, C.mul_mem hb1 ha2, mul_ne_zero hb10 ha20, ?_⟩
  field_simp

theorem le_normalization (hB : ChartAxioms k) (B : Subalgebra k K) : B ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B := fun _ hx =>
  Algebra.subset_adjoin (hB.normal_val.mpr fun _ _ hB' => hB' hx)

theorem normalization_le (hB : ChartAxioms k) {B R : Subalgebra k K} (hR : ∀ x : K, IsIntegral R x → x ∈ R)
    (h : B ≤ R) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B ≤ R := by
  apply Algebra.adjoin_le
  intro x hx
  exact hR x (hB.normal_val.mpr fun O hO hRO => hB.normal_val.mp hx O hO (h.trans hRO))

theorem spanIn_subset_spanIn_of_le {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (X : Set K) : spanIn R₀ X ⊆ spanIn R X := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span R X).zero_mem
  | add y z _ _ hy hz => exact (Submodule.span R X).add_mem hy hz
  | smul r y _ hy =>
    have : r • y = (⟨(r : K), h r.2⟩ : R) • y := rfl
    rw [this]
    exact (Submodule.span R X).smul_mem _ hy

theorem spanIn_spanIn_of_le {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (X : Set K) :
    spanIn R (spanIn R₀ X) = spanIn R X := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [spanIn, SetLike.mem_coe] at hx ⊢
    exact (Submodule.span_le.2 (spanIn_subset_spanIn_of_le h X)) hx
  · intro x hx
    simp only [spanIn, SetLike.mem_coe] at hx ⊢
    exact Submodule.span_mono Submodule.subset_span hx

theorem mem_span_singleton_of_eq_mul {R : Subalgebra k K} {x y c : K} (hc : c ∈ R) (e : x = c * y) :
    x ∈ Submodule.span R ({y} : Set K) :=
  Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, e.symm⟩

theorem mem_spec_of_mem_spec_normalizedBlowupChart (hB : ChartAxioms k) {C B R₀ R : Subalgebra k K} {S : Set K} {g : K}
    (hBc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B) (h0 : R₀ ∈ spec C) (hCB : C ≤ B) (hBR : B ≤ R) (hR0R : R₀ ≤ R)
    (hSB : ∀ f ∈ S, f / g ∈ B) (hR : R ∈ spec (normalizedBlowupChart R₀ S g)) : R ∈ spec B := by
  have hRl : IsLocalSubalgebra R := (hB.spec_iff.1 hR).1
  obtain ⟨R', ⟨hR'B, hdom⟩, -⟩ := hB.centre hRl hBR
  have hBR' : B ≤ R' := le_of_mem_spec hR'B
  have hpt : IsChartPoint R' := ⟨B, hBc, hR'B⟩
  obtain ⟨hR'l, hR'n, -⟩ := hB.pt hpt
  have h0R' : R₀ ≤ R' := le_of_mem_spec_of_dominates h0 (hCB.trans hBR') hdom hR0R
  have hbl : normalizedBlowupChart R₀ S g ≤ R' := by
    unfold normalizedBlowupChart
    refine normalization_le hB hR'n (Algebra.adjoin_le ?_)
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact h0R' hx
    · exact hBR' (hSB f hf)
  have hRR' : R ∈ spec R' := hB.mid hR hbl hdom.1
  have e := (hB.centre hRl hdom.1).unique ⟨hRR', dominates_refl R⟩ ⟨hB.self hR'l, hdom⟩
  rw [e]
  exact hR'B
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.BlowupChartPoints
