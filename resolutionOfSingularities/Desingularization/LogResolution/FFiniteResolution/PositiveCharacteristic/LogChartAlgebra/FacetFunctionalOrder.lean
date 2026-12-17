import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeFacesAndNormalFan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialGenerator
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DvrUniformizerPower
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PositiveWeightMonomial
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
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
    (x : Fin r → ℤ) : ∃ c₁ ∈ Q, ∃ c₂ ∈ Q, x = c₁ - c₂ := by
  have hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by
    rw [hQ]; exact AddSubgroup.mem_top x
  exact exists_sub_eq_of_mem_closure Q.zero_mem (fun _ ha _ hb => Q.add_mem ha hb) hx

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (MonomialNonUnits.laurentMonomial_ne_zero e b), ← MonomialNonUnits.laurentMonomial_add, sub_add_cancel]

theorem laurentMonomial_zsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℤ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul, zpow_natCast, MonomialNonUnits.laurentMonomial_nsmul]
  · rw [neg_smul, natCast_zsmul, zpow_neg, zpow_natCast, ← MonomialNonUnits.laurentMonomial_nsmul]
    apply eq_inv_of_mul_eq_one_left
    rw [← MonomialNonUnits.laurentMonomial_add, neg_add_cancel, MonomialNonUnits.laurentMonomial_zero]

theorem isUnitIn_iff_of_isUnitIn_div {R P : Subalgebra k K} (hle : R ≤ P) {x y : K} (hy : y ≠ 0) (h : IsUnitIn R (x / y)) :
    IsUnitIn P x ↔ IsUnitIn P y := by
  have hP := BoundaryComponents.isUnitIn_of_le hle h
  constructor
  · intro hx
    have hx0 : x ≠ 0 := hx.2.1
    have hyx : y = (x / y)⁻¹ * x := by
      field_simp
    rw [hyx]
    exact BoundaryComponents.isUnitIn_mul (BoundaryComponents.isUnitIn_inv hP) hx
  · intro hy'
    have hxy : x = (x / y) * y := by field_simp
    rw [hxy]
    exact BoundaryComponents.isUnitIn_mul hP hy'

variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem exists_sub_eq_of_isUnitIn_laurentMonomial (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (h : IsLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ spec A)
    {b : Fin r → ℤ} (hb : IsUnitIn P (laurentMonomial e b)) :
    ∃ f₁ ∈ Q, ∃ f₂ ∈ Q, IsUnitIn P (laurentMonomial e f₁) ∧ IsUnitIn P (laurentMonomial e f₂) ∧ b = f₁ - f₂ := by
  have hcl := hUnitExponentMemUnitFace K π A r c d e Q y W a₀ h P hP b hb
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := exists_sub_eq_of_mem_closure (S := {b | b ∈ Q ∧ IsUnitIn P (laurentMonomial e b)})
    ⟨Q.zero_mem, by rw [MonomialNonUnits.laurentMonomial_zero]; exact BoundaryComponents.isUnitIn_one P⟩
    (fun a ha b hb => ⟨Q.add_mem ha.1 hb.1, by rw [MonomialNonUnits.laurentMonomial_add]; exact BoundaryComponents.isUnitIn_mul ha.2 hb.2⟩) hcl
  exact ⟨f₁, hf₁.1, f₂, hf₂.1, hf₁.2, hf₂.2, rfl⟩

theorem laurentMonomial_mem (h : IsLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ spec A) {a : Fin r → ℤ}
    (ha : a ∈ Q) : laurentMonomial e a ∈ P :=
  MonomialIdeals.le_of_mem_spec hP (MonomialIdeals.laurentMonomial_mem_of_isLogChart h ha)

theorem exists_isUnitIn_laurentMonomial_div_zpow (h : IsLogChart π A e Q y W a₀) (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K} (hξ : ξ ∈ spec A)
    {g : K} (hg : BoundaryComponents.IsMonomialGenerator π ξ g) (a : Fin r → ℤ) : ∃ n : ℤ, IsUnitIn ξ (laurentMonomial e a / g ^ n) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top h.2.2.2.1 a
  obtain ⟨n₁, hn₁⟩ := hg.2.2 _ (MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hξ (hπ ξ) hc₁)
  obtain ⟨n₂, hn₂⟩ := hg.2.2 _ (MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hξ (hπ ξ) hc₂)
  refine ⟨(n₁ : ℤ) - n₂, ?_⟩
  have hg0 := BoundaryComponents.ne_zero_of_isMonomialGenerator hg
  have h1 := MonomialNonUnits.laurentMonomial_ne_zero e c₁
  have h2 := MonomialNonUnits.laurentMonomial_ne_zero e c₂
  have key : laurentMonomial e (c₁ - c₂) / g ^ ((n₁ : ℤ) - n₂) = (laurentMonomial e c₁ / g ^ n₁) / (laurentMonomial e c₂ / g ^ n₂) := by
    rw [laurentMonomial_sub, zpow_sub₀ hg0, zpow_natCast, zpow_natCast]
    field_simp
  rw [key]
  exact BoundaryComponents.isUnitIn_div hn₁ hn₂

theorem ord_laurentMonomial_add (h : IsLogChart π A e Q y W a₀) (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K}
    (hξ : ξ ∈ spec A) {g : K} (hg : BoundaryComponents.IsMonomialGenerator π ξ g) (a b : Fin r → ℤ) :
    ord π ξ (laurentMonomial e (a + b)) = ord π ξ (laurentMonomial e a) + ord π ξ (laurentMonomial e b) := by
  obtain ⟨n, hn⟩ := exists_isUnitIn_laurentMonomial_div_zpow h hπ hξ hg a
  obtain ⟨m, hm⟩ := exists_isUnitIn_laurentMonomial_div_zpow h hπ hξ hg b
  rw [BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg hn, BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg hm, BoundaryComponents.ord_eq_of_isUnitIn_div_zpow (n := n + m) hg]
  have hg0 := BoundaryComponents.ne_zero_of_isMonomialGenerator hg
  have key : laurentMonomial e (a + b) / g ^ (n + m) = (laurentMonomial e a / g ^ n) * (laurentMonomial e b / g ^ m) := by
    rw [MonomialNonUnits.laurentMonomial_add, zpow_add₀ hg0]; field_simp
  rw [key]
  exact BoundaryComponents.isUnitIn_mul hn hm

theorem exists_isFacetFunctional_ord_eq (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (h : IsLogChart π A e Q y W a₀)
    (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K} (hξ : ξ ∈ spec A) (hc : IsBoundaryComponent π ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ (∀ a ∈ Q, IsUnitIn ξ (laurentMonomial e a) → φ a = 0) ∧
      ∀ a, ord π ξ (laurentMonomial e a) = φ a := by
  obtain ⟨g, hg⟩ := BoundaryComponents.exists_isMonomialGenerator_of_isBoundaryComponent hc
  refine ⟨AddMonoidHom.mk' (fun a => ord π ξ (laurentMonomial e a)) (ord_laurentMonomial_add h hπ hξ hg), ⟨?_, ?_, ?_⟩, ?_,
    fun a => rfl⟩
  · intro a ha
    obtain ⟨n, -, hn⟩ := BoundaryComponents.exists_isUnitIn_div_pow_and_ord_eq_of_mem_monomials hg (MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hξ (hπ ξ) ha)
    show 0 ≤ ord π ξ (laurentMonomial e a)
    rw [hn]
    exact Int.natCast_nonneg n
  · obtain ⟨a, ha, hu⟩ := MonomialIdeals.exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial h hξ hg.1
    refine ⟨a, ha, ?_⟩
    show ord π ξ (laurentMonomial e a) = 1
    apply BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg
    have key : laurentMonomial e a / g ^ (1 : ℤ) = (g / laurentMonomial e a)⁻¹ := by rw [zpow_one, inv_div]
    rw [key]
    exact BoundaryComponents.isUnitIn_inv hu
  · intro b hb
    change ord π ξ (laurentMonomial e b) = 0 at hb
    obtain ⟨n, hn⟩ := exists_isUnitIn_laurentMonomial_div_zpow h hπ hξ hg b
    have hn0 : n = 0 := by rw [← BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg hn, hb]
    rw [hn0, zpow_zero, div_one] at hn
    obtain ⟨f₁, hf₁, f₂, hf₂, hu₁, hu₂, rfl⟩ := exists_sub_eq_of_isUnitIn_laurentMonomial hUnitExponentMemUnitFace h hξ hn
    exact ⟨f₁, hf₁, f₂, hf₂, BoundaryValuations.ord_eq_zero_of_isUnitIn hu₁, BoundaryValuations.ord_eq_zero_of_isUnitIn hu₂, rfl⟩
  · intro a _ hu
    exact BoundaryValuations.ord_eq_zero_of_isUnitIn hu

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
