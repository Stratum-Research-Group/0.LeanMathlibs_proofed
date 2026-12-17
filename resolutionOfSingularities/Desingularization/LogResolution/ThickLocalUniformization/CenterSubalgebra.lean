import Desingularization.LogResolution.ThickLocalUniformization.EtaleChartDefs
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ValuationCenters

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κg : Subfield Ω}

theorem mem_centerSubalgebra {B : Subalgebra k Ω} {f : Ω} :
    f ∈ centerSubalgebra w B ↔ ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := Iff.rfl

theorem coe_centerSubalgebra (B : Subalgebra k Ω) : (centerSubalgebra w B : Set Ω) = centerSet w B := rfl

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ centerSubalgebra w B :=
  fun f hf => ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem inv_mem_centerSubalgebra {B : Subalgebra k Ω} {e : Ω} (he : e ∈ centerSubalgebra w B) (h1 : w e = 1) :
    e⁻¹ ∈ centerSubalgebra w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := he
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem valuation_le_one_of_mem_centerSubalgebra {B : Subalgebra k Ω} (hB : ∀ f ∈ B, w f ≤ 1) : ∀ f ∈ centerSubalgebra w B, w f ≤ 1 := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  rw [map_div₀, h1, div_one]
  exact hB g hg

theorem centerSubalgebra_le_field {B : Subalgebra k Ω} {K : IntermediateField k Ω} (h : B ≤ K.toSubalgebra) :
    centerSubalgebra w B ≤ K.toSubalgebra := by
  rintro _ ⟨g, hg, h', hh, _, rfl⟩
  exact K.div_mem (h hg) (h hh)

theorem IsAffineModel.le {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) :
    A ≤ K.toSubalgebra :=
  fun f hf => (h.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩

theorem IsAffineModel.exists_finset_eq_adjoin {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) :
    ∃ S : Finset Ω, A = Algebra.adjoin k ((κg : Set Ω) ∪ ↑S) :=
  h.1.2.2

theorem IsAffineModel.ground_mem {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) :
    ∀ c ∈ κg, c ∈ A :=
  h.1.1

section
variable {R R' : Subalgebra k Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem MemIdealSpan.valuation_lt_one (hR : ∀ f ∈ R, w f ≤ 1) (hz : ∀ i, w (z i) < 1) (hf : MemIdealSpan R z f) :
    w f < 1 := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul]
  calc w (a i) * w (z i) ≤ 1 * w (z i) :=
        mul_le_mul_of_nonneg_right (hR _ (ha i)) (by positivity)
    _ < 1 := by rw [one_mul]; exact hz i

theorem memIdealSpan_iff_mem_span (hz : ∀ i, z i ∈ R) (f : R) :
    MemIdealSpan R z f ↔ f ∈ Ideal.span (Set.range fun i => (⟨z i, hz i⟩ : R)) := by
  simp only [Ideal.span, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha, hf⟩
    exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext (by simp [hf])⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i, fun i => (c i).2, by rw [← hc]; simp⟩

theorem memIdealSpan_sumElim_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} : MemIdealSpan R (Sum.elim x y) f ↔
    ∃ (a : Fin r → Ω) (b : Fin c → Ω), (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
      f = ∑ i, a i * x i + ∑ j, b j * y j := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a ∘ Sum.inl, a ∘ Sum.inr, fun i => ha _, fun j => ha _,
      by rw [Fintype.sum_sum_type]; rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨Sum.elim a b, by rintro (i | j); exacts [ha i, hb j],
      by rw [Fintype.sum_sum_type]; simp⟩

end

section
variable {ι : Type} [Fintype ι] {u : ι → Ω}

theorem laurentMonomial_neg (a : ι → ℤ) : laurentMonomial u (-a) = (laurentMonomial u a)⁻¹ := by
  simp [laurentMonomial, zpow_neg, Finset.prod_inv_distrib]

end

end Desingularization.LogResolution.ValuationCenters
