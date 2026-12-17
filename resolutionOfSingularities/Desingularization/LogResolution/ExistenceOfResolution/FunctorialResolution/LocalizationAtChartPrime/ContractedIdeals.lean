import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.ContractedIdeals

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.le_localization (A : Subalgebra k K) (p : Ideal A) : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A p :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.inv_mem_localization {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    (b : K)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_localization_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.coe_ne_zero_of_not_mem hs) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.le_localization A p a.2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.inv_mem_localization hb)

variable {A A' C : Subalgebra k K} {P0 : Ideal A} {P₁ : Ideal C}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal (hA'C : A' ≤ C) (P₁ : Ideal C) : Ideal A' := P₁.comap (Subalgebra.inclusion hA'C)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_contractedIdeal (hA'C : A' ≤ C) (a : A') : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁ ↔ (⟨a, hA'C a.2⟩ : C) ∈ P₁ := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal_isPrime (hA'C : A' ≤ C) (hP₁ : P₁.IsPrime) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁).IsPrime := by
  have := hP₁
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.not_mem_of_inv_mem (hP₁ : P₁.IsPrime) {c : C} (hc0 : (c : K) ≠ 0) (hc : (c : K)⁻¹ ∈ C) :
    c ∉ P₁ := by
  intro h
  apply hP₁.ne_top
  rw [Ideal.eq_top_iff_one]
  have e : (1 : C) = c * ⟨_, hc⟩ := Subtype.ext (by
    show (1 : K) = (c : K) * (c : K)⁻¹
    rw [mul_inv_cancel₀ hc0])
  rw [e]
  exact P₁.mul_mem_right _ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.le_localization_contracted (hP0 : P0.IsPrime) (hAA' : A ≤ A') (hR'C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ≤ C) (hA'C : A' ≤ C)
    (hCle : C ≤ Algebra.adjoin k ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 : Set K) ∪ (A' : Set K))) (hP₁ : P₁.IsPrime) :
    C ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁) := by
  refine hCle.trans ?_
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_localization_iff hP0).1 hx
    have hb' : (⟨b, hAA' b.2⟩ : A') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁ := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_contractedIdeal]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.not_mem_of_inv_mem (c := ⟨b, hA'C (hAA' b.2)⟩) hP₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.coe_ne_zero_of_not_mem (A := A) hb)
        (hR'C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.inv_mem_localization hb))
    rw [div_eq_mul_inv]
    exact mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.le_localization A' _ (hAA' a.2)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.inv_mem_localization hb')
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.le_localization A' _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.inv_mem_localization_contracted (hA'C : A' ≤ C) (hCL : C ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁)) (hP₁ : P₁.IsPrime) {c : C}
    (hc : c ∉ P₁) : (c : K)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁) := by
  obtain ⟨x, y, hy, e⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_localization_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal_isPrime hA'C hP₁)).1 (hCL c.2)
  have hy0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.coe_ne_zero_of_not_mem hy
  have hx : x ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.contractedIdeal hA'C P₁ := by
    intro hx
    have hx' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_contractedIdeal hA'C x).1 hx
    have : (⟨x, hA'C x.2⟩ : C) = c * ⟨y, hA'C y.2⟩ := Subtype.ext (by
      show (x : K) = (c : K) * (y : K)
      rw [e, div_mul_cancel₀ _ hy0])
    rw [this] at hx'
    exact (hP₁.mem_or_mem hx').elim hc (fun h => hy ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.mem_contractedIdeal hA'C y).2 h))
  rw [e, inv_div, div_eq_mul_inv]
  exact mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.le_localization A' _ y.2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.inv_mem_localization hx)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.ContractedIdeals
