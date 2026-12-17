import Desingularization.SemistableReduction.LogChartAlgebra.FacetFunctionals
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialGenerator
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadical
import Desingularization.SemistableReduction.LogChartAlgebra.ChartMonomialUnits
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_sub_eq_of_mem_closure {r : ℕ} {S : Set (Fin r → ℤ)} (h0 : (0 : Fin r → ℤ) ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) {x : Fin r → ℤ} (hx : x ∈ AddSubgroup.closure S) :
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, x = s₁ - s₂ := by
  refine AddSubgroup.closure_induction (p := fun x _ => ∃ s₁ ∈ S, ∃ s₂ ∈ S, x = s₁ - s₂)
    (fun x hx => ⟨x, hx, 0, h0, by simp⟩) ⟨0, h0, 0, h0, by simp⟩ ?_ ?_ hx
  · rintro x y - - ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, hadd a ha c hc, b + d, hadd b hb d hd, by abel⟩
  · rintro x - ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, by abel⟩

theorem exists_sub_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (x : Fin r → ℤ) : ∃ c₁ ∈ Q, ∃ c₂ ∈ Q, x = c₁ - c₂ :=
  exists_sub_eq_of_mem_closure Q.zero_mem (fun _ ha _ hb => Q.add_mem ha hb) (by rw [hQ]; exact AddSubgroup.mem_top x)

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (ConeMonomials.laurentMonomial_ne_zero e b), ← ConeMonomials.laurentMonomial_add, sub_add_cancel]

theorem laurentMonomial_zsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℤ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul, zpow_natCast, ConeMonomials.laurentMonomial_nsmul]
  · rw [neg_smul, natCast_zsmul, zpow_neg, zpow_natCast, ← ConeMonomials.laurentMonomial_nsmul]
    apply eq_inv_of_mul_eq_one_left
    rw [← ConeMonomials.laurentMonomial_add, neg_add_cancel, ConeMonomials.laurentMonomial_zero]

theorem isU_iff_isU_of_isU_div {R P : Subalgebra k K} (hle : R ≤ P) {x y : K} (hy : y ≠ 0) (h : Desingularization.LogRegularModels.IsUnitIn R (x / y)) :
    Desingularization.LogRegularModels.IsUnitIn P x ↔ Desingularization.LogRegularModels.IsUnitIn P y := by
  have hP := MonomialGenerators.isUnit_of_le hle h
  constructor
  · intro hx
    have : y = (x / y)⁻¹ * x := by
      have hx0 : x ≠ 0 := hx.2.1
      field_simp
    rw [this]; exact MonomialGenerators.isUnit_mul (MonomialGenerators.isUnit_inv hP) hx
  · intro hy'
    have : x = (x / y) * y := by field_simp
    rw [this]; exact MonomialGenerators.isUnit_mul hP hy'

variable {π : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem exists_sub_eq_of_isU_laurentMonomial (hUnitExpMemUnitFaceGroup : UnitMonomialExponentMemUnitFaceGroup k) (h : IsEtaleLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ Desingularization.LogRegularModels.spec A)
    {b : Fin r → ℤ} (hb : Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e b)) :
    ∃ f₁ ∈ Q, ∃ f₂ ∈ Q, Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e f₁) ∧ Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e f₂) ∧ b = f₁ - f₂ := by
  have hcl := hUnitExpMemUnitFaceGroup K π A r c d e Q y W a₀ h P hP b hb
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := exists_sub_eq_of_mem_closure (S := {b | b ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e b)})
    ⟨Q.zero_mem, by rw [ConeMonomials.laurentMonomial_zero]; exact MonomialGenerators.isUnit_one P⟩
    (fun a ha b hb => ⟨Q.add_mem ha.1 hb.1, by rw [ConeMonomials.laurentMonomial_add]; exact MonomialGenerators.isUnit_mul ha.2 hb.2⟩) hcl
  exact ⟨f₁, hf₁.1, f₂, hf₂.1, hf₁.2, hf₂.2, rfl⟩

theorem laurentMonomial_mem_of_mem (h : IsEtaleLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ Desingularization.LogRegularModels.spec A) {a : Fin r → ℤ}
    (ha : a ∈ Q) : laurentMonomial e a ∈ P :=
  MonomialIdeals.le_of_mem_spec hP (MonomialIdeals.laurentMonomial_mem h ha)

theorem exists_isU_laurentMonomial_div_zpow (h : IsEtaleLogChart π A e Q y W a₀) (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K} (hξ : ξ ∈ Desingularization.LogRegularModels.spec A)
    {g : K} (hg : MonomialGenerators.IsMonomialGenerator π ξ g) (a : Fin r → ℤ) : ∃ n : ℤ, Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial e a / g ^ n) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top h.2.2.2.1 a
  obtain ⟨n₁, hn₁⟩ := hg.2.2 _ (MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart h hξ (hπ ξ) hc₁)
  obtain ⟨n₂, hn₂⟩ := hg.2.2 _ (MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart h hξ (hπ ξ) hc₂)
  refine ⟨(n₁ : ℤ) - n₂, ?_⟩
  have hg0 := MonomialGenerators.isMonomialGenerator_ne_zero hg
  have h1 := ConeMonomials.laurentMonomial_ne_zero e c₁
  have h2 := ConeMonomials.laurentMonomial_ne_zero e c₂
  have : laurentMonomial e (c₁ - c₂) / g ^ ((n₁ : ℤ) - n₂) = (laurentMonomial e c₁ / g ^ n₁) / (laurentMonomial e c₂ / g ^ n₂) := by
    rw [laurentMonomial_sub, zpow_sub₀ hg0, zpow_natCast, zpow_natCast]
    field_simp
  rw [this]; exact MonomialGenerators.isUnit_div hn₁ hn₂

theorem ord_laurentMonomial_add (h : IsEtaleLogChart π A e Q y W a₀) (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K}
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec A) {g : K} (hg : MonomialGenerators.IsMonomialGenerator π ξ g) (a b : Fin r → ℤ) :
    ord π ξ (laurentMonomial e (a + b)) = ord π ξ (laurentMonomial e a) + ord π ξ (laurentMonomial e b) := by
  obtain ⟨n, hn⟩ := exists_isU_laurentMonomial_div_zpow h hπ hξ hg a
  obtain ⟨m, hm⟩ := exists_isU_laurentMonomial_div_zpow h hπ hξ hg b
  rw [MonomialGenerators.ord_eq_of_isUnit_div_zpow hg hn, MonomialGenerators.ord_eq_of_isUnit_div_zpow hg hm, MonomialGenerators.ord_eq_of_isUnit_div_zpow (n := n + m) hg]
  have hg0 := MonomialGenerators.isMonomialGenerator_ne_zero hg
  have : laurentMonomial e (a + b) / g ^ (n + m) = (laurentMonomial e a / g ^ n) * (laurentMonomial e b / g ^ m) := by
    rw [ConeMonomials.laurentMonomial_add, zpow_add₀ hg0]; field_simp
  rw [this]; exact MonomialGenerators.isUnit_mul hn hm

theorem exists_isFacetFunctional_eq_ord (hUnitExpMemUnitFaceGroup : UnitMonomialExponentMemUnitFaceGroup k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (h : IsEtaleLogChart π A e Q y W a₀)
    (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K} (hξ : ξ ∈ Desingularization.LogRegularModels.spec A) (hc : IsBoundaryComponent π ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ (∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial e a) → φ a = 0) ∧
      ∀ a, ord π ξ (laurentMonomial e a) = φ a := by
  obtain ⟨g, hg⟩ := MonomialGenerators.exists_isMonomialGenerator_of_isBoundaryComponent hc
  refine ⟨AddMonoidHom.mk' (fun a => ord π ξ (laurentMonomial e a)) (ord_laurentMonomial_add h hπ hξ hg), ⟨?_, ?_, ?_⟩, ?_,
    fun a => rfl⟩
  · intro a ha
    obtain ⟨n, -, hn⟩ := MonomialGenerators.exists_ord_eq_natCast_of_mem_monomials hg (MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart h hξ (hπ ξ) ha)
    show 0 ≤ ord π ξ (laurentMonomial e a)
    rw [hn]; exact Int.natCast_nonneg n
  · obtain ⟨a, ha, hu⟩ := MonomialIdeals.exists_isU_div_laurentMonomial hCG hMonomialDivisorUnit h hξ hg.1
    refine ⟨a, ha, ?_⟩
    show ord π ξ (laurentMonomial e a) = 1
    apply MonomialGenerators.ord_eq_of_isUnit_div_zpow hg
    have : laurentMonomial e a / g ^ (1 : ℤ) = (g / laurentMonomial e a)⁻¹ := by rw [zpow_one, inv_div]
    rw [this]; exact MonomialGenerators.isUnit_inv hu
  · intro b hb
    change ord π ξ (laurentMonomial e b) = 0 at hb
    obtain ⟨n, hn⟩ := exists_isU_laurentMonomial_div_zpow h hπ hξ hg b
    have hn0 : n = 0 := by rw [← MonomialGenerators.ord_eq_of_isUnit_div_zpow hg hn, hb]
    rw [hn0, zpow_zero, div_one] at hn
    obtain ⟨f₁, hf₁, f₂, hf₂, hu₁, hu₂, rfl⟩ := exists_sub_eq_of_isU_laurentMonomial hUnitExpMemUnitFaceGroup h hξ hn
    exact ⟨f₁, hf₁, f₂, hf₂, BoundaryComponents.ord_eq_zero_of_isU hu₁, BoundaryComponents.ord_eq_zero_of_isU hu₂, rfl⟩
  · intro a _ hu
    exact BoundaryComponents.ord_eq_zero_of_isU hu

end
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals
