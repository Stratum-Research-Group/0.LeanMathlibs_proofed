import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalDivisibilityGeneralization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.FacetFunctionalOrder
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_not_isUnitIn_isMonomialGenerator (hL : LocalDivisibilityGeneralization k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hGS : IsGoodOver X π₀ V)
    {ξ η : Subalgebra k K} (hξV : ξ ∈ V) (hc : IsBoundaryComponent (pullback X π₀) ξ) (hηV : η ∈ V) (hle : ξ ≤ η)
    {g : K} (hg : BoundaryComponents.IsMonomialGenerator (pullback X π₀) ξ g) (hgη : ¬ IsUnitIn η g) : η ≤ ξ := by
  obtain ⟨⟨m, hm, hmu, hmc⟩, -⟩ := hL.gen K X π₀ V hGS ξ hξV η hηV hle
  obtain ⟨n, hn, hord⟩ := BoundaryComponents.exists_isUnitIn_div_pow_and_ord_eq_of_mem_monomials hg hm
  apply (hmc ξ ⟨hξV, le_rfl, hc⟩).2
  rw [hord]
  have hg0 := BoundaryComponents.ne_zero_of_isMonomialGenerator hg
  have hm0 : m ≠ 0 := hm.2.1
  have hu : IsUnitIn η (g ^ (n : ℤ)) := by
    have hx : g ^ (n : ℤ) = m / (m / g ^ n) := by
      rw [zpow_natCast]; field_simp
    rw [hx]; exact BoundaryComponents.isUnitIn_div hmu (BoundaryComponents.isUnitIn_of_le hle hn)
  have hz := BoundaryComponents.eq_zero_of_isUnitIn_zpow (hle hg.1.1) hgη hu
  exact_mod_cast hz

variable {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
  {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem eq_of_isUnitIn_laurentMonomial_iff (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hL : LocalDivisibilityGeneralization k) (hFP : FaceRadicalIsPrime k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V) (h : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ spec A) {ξ₁ ξ₂ : Subalgebra k K} (h₁ : ξ₁ ∈ components V (pullback X π₀) R)
    (h₂ : ξ₂ ∈ components V (pullback X π₀) R) (hu : ∀ a ∈ Q, (IsUnitIn ξ₁ (laurentMonomial e a) ↔ IsUnitIn ξ₂ (laurentMonomial e a))) : ξ₁ = ξ₂ := by
  have hV := hGS.2.2.1
  have hRV := hAV hR
  have hπ : ∀ P, pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodOver hGS
  obtain ⟨C, φR, -, hCQ, -, hrat, -⟩ := hCG K (pullback X π₀) A r c d e Q y W a₀ h R hR
  have hCR : ∀ b ∈ C.Q, laurentMonomial C.e b ∈ R := fun b hb => MonomialNonUnits.laurentMonomial_mem_of_mem_monoid C hb
  let FC : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {b | b ∈ C.Q ∧ IsUnitIn ξ₁ (laurentMonomial C.e b)}
      add_mem' := fun {a b} ha hb => ⟨C.Q.add_mem ha.1 hb.1, by
        rw [MonomialNonUnits.laurentMonomial_add]; exact BoundaryComponents.isUnitIn_mul ha.2 hb.2⟩
      zero_mem' := ⟨C.Q.zero_mem, by rw [MonomialNonUnits.laurentMonomial_zero]; exact BoundaryComponents.isUnitIn_one _⟩ }
  have hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ FC → a ∈ FC := by
    intro a ha b hb hab
    refine ⟨ha, ?_⟩
    have h2 : IsUnitIn ξ₁ (laurentMonomial C.e a * laurentMonomial C.e b) := by rw [← MonomialNonUnits.laurentMonomial_add]; exact hab.2
    exact BoundaryComponents.isUnitIn_left_of_mul_of_mem (h₁.2.1 (hCR a ha)) (h₁.2.1 (hCR b hb)) h2
  obtain ⟨η, hηR, hηiff⟩ := hFP K (pullback X π₀) R ⟨A, h.1, hR⟩ C FC (fun b hb => hb.1) hface
  have hηV : η ∈ V := ((hVar.gen hV hRV).1 hηR).1
  have hRη : R ≤ η := ((hVar.gen hV hRV).1 hηR).2
  have htr : ∀ P, R ≤ P → ∀ a, (IsUnitIn P (laurentMonomial e a) ↔ IsUnitIn P (laurentMonomial C.e (φR a))) := fun P hP a =>
    isUnitIn_iff_of_isUnitIn_div hP (MonomialNonUnits.laurentMonomial_ne_zero _ _) (hrat a)
  have hmap : ∀ b ∈ C.Q, ∃ a ∈ Q, φR a = b := by
    intro b hb; rw [hCQ] at hb; exact AddSubmonoid.mem_map.mp hb
  have key : ∀ ξ ∈ components V (pullback X π₀) R, (∀ a ∈ Q, (IsUnitIn ξ₁ (laurentMonomial e a) ↔ IsUnitIn ξ (laurentMonomial e a))) → ξ = η := by
    intro ξ hξ hξu
    have hξspec : ξ ∈ spec R := (hVar.gen hV hRV).2 ⟨hξ.1, hξ.2.1⟩
    have hξA : ξ ∈ spec A := MonomialIdeals.mem_spec_of_le_of_mem hB hVar hV hR hRV hξ.1 hξ.2.1
    have hξη : ξ ≤ η := by
      apply (hηiff ξ hξspec).1
      intro b hb hbF hbu
      obtain ⟨a, ha, rfl⟩ := hmap b hb
      have h1 : IsUnitIn ξ (laurentMonomial e a) := (htr ξ hξ.2.1 a).2 hbu
      exact hbF ⟨hb, (htr ξ₁ h₁.2.1 a).1 ((hξu a ha).2 h1)⟩
    obtain ⟨g, hg⟩ := BoundaryComponents.exists_isMonomialGenerator_of_isBoundaryComponent hξ.2.2
    obtain ⟨a, ha, hga⟩ := MonomialIdeals.exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial h hξA hg.1
    have hηle : η ≤ ξ := by
      refine le_of_not_isUnitIn_isMonomialGenerator hL hGS hξ.1 hξ.2.2 hηV hξη hg ?_
      intro hgη
      have hau : IsUnitIn η (laurentMonomial e a) := (isUnitIn_iff_of_isUnitIn_div hξη (MonomialNonUnits.laurentMonomial_ne_zero _ _) hga).1 hgη
      have hnot := (hηiff η hηR).2 le_rfl (φR a) (by rw [hCQ]; exact AddSubmonoid.mem_map_of_mem φR ha)
      apply hnot ?_ ((htr η hRη a).1 hau)
      intro hF
      have h1 : IsUnitIn ξ (laurentMonomial e a) := (hξu a ha).1 ((htr ξ₁ h₁.2.1 a).2 hF.2)
      exact hg.2.1 ((isUnitIn_iff_of_isUnitIn_div le_rfl (MonomialNonUnits.laurentMonomial_ne_zero _ _) hga).2 h1)
    exact le_antisymm hξη hηle
  rw [key ξ₁ h₁ (fun a _ => Iff.rfl), key ξ₂ h₂ hu]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
