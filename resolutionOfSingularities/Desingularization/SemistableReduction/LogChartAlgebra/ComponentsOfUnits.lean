import Desingularization.SemistableReduction.LogChartAlgebra.LocalMonomialOrders
import Desingularization.SemistableReduction.LogChartAlgebra.FacetFunctionalOrders
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_not_isU_monomialGenerator (hL : LocalMonomialOrders k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hGS : IsGoodModelOver X π₀ V)
    {ξ η : Subalgebra k K} (hξV : ξ ∈ V) (hc : IsBoundaryComponent (Desingularization.LogRegularModels.pullback X π₀) ξ) (hηV : η ∈ V) (hle : ξ ≤ η)
    {g : K} (hg : MonomialGenerators.IsMonomialGenerator (Desingularization.LogRegularModels.pullback X π₀) ξ g) (hgη : ¬ Desingularization.LogRegularModels.IsUnitIn η g) : η ≤ ξ := by
  obtain ⟨⟨m, hm, hmu, hmc⟩, -⟩ := hL.gen K X π₀ V hGS ξ hξV η hηV hle
  obtain ⟨n, hn, hord⟩ := MonomialGenerators.exists_ord_eq_natCast_of_mem_monomials hg hm
  apply (hmc ξ ⟨hξV, le_rfl, hc⟩).2
  rw [hord]
  have hg0 := MonomialGenerators.isMonomialGenerator_ne_zero hg
  have hm0 : m ≠ 0 := hm.2.1
  have hu : Desingularization.LogRegularModels.IsUnitIn η (g ^ (n : ℤ)) := by
    have hq : g ^ (n : ℤ) = m / (m / g ^ n) := by
      rw [zpow_natCast]; field_simp
    rw [hq]; exact MonomialGenerators.isUnit_div hmu (MonomialGenerators.isUnit_of_le hle hn)
  have hz := MonomialGenerators.eq_zero_of_isUnit_zpow_of_not_isUnit (hle hg.1.1) hgη hu
  exact_mod_cast hz

variable {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
  {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem components_eq_of_isU_iff (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hL : LocalMonomialOrders k) (hFP : RadicalOfFaceComplementIsPrime k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (hGS : IsGoodModelOver X π₀ V) (h : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀) (hAV : Desingularization.LogRegularModels.spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) {ξ₁ ξ₂ : Subalgebra k K} (h₁ : ξ₁ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R)
    (h₂ : ξ₂ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R) (hu : ∀ a ∈ Q, (Desingularization.LogRegularModels.IsUnitIn ξ₁ (laurentMonomial e a) ↔ Desingularization.LogRegularModels.IsUnitIn ξ₂ (laurentMonomial e a))) : ξ₁ = ξ₂ := by
  have hV := hGS.2.2.1
  have hRV := hAV hR
  obtain ⟨C, φR, -, hCQ, -, hrat, -⟩ := hCG K (Desingularization.LogRegularModels.pullback X π₀) A r c d e Q y W a₀ h R hR
  have hCR : ∀ b ∈ C.Q, laurentMonomial C.e b ∈ R := fun b hb => ConeMonomials.laurentMonomial_mem_of_mem_cone C hb
  let FC : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {b | b ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn ξ₁ (laurentMonomial C.e b)}
      add_mem' := fun {a b} ha hb => ⟨C.Q.add_mem ha.1 hb.1, by
        rw [ConeMonomials.laurentMonomial_add]; exact MonomialGenerators.isUnit_mul ha.2 hb.2⟩
      zero_mem' := ⟨C.Q.zero_mem, by rw [ConeMonomials.laurentMonomial_zero]; exact MonomialGenerators.isUnit_one _⟩ }
  have hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ FC → a ∈ FC := by
    intro a ha b hb hab
    refine ⟨ha, ?_⟩
    have h2 : Desingularization.LogRegularModels.IsUnitIn ξ₁ (laurentMonomial C.e a * laurentMonomial C.e b) := by rw [← ConeMonomials.laurentMonomial_add]; exact hab.2
    exact MonomialGenerators.isUnit_left_of_isUnit_mul (h₁.2.1 (hCR a ha)) (h₁.2.1 (hCR b hb)) h2
  obtain ⟨η, hηR, hηiff⟩ := hFP K (Desingularization.LogRegularModels.pullback X π₀) R ⟨A, h.1, hR⟩ C FC (fun b hb => hb.1) hface
  have hηV : η ∈ V := ((hVar.gen hV hRV).1 hηR).1
  have hRη : R ≤ η := ((hVar.gen hV hRV).1 hηR).2
  have htr : ∀ P, R ≤ P → ∀ a, (Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e a) ↔ Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial C.e (φR a))) := fun P hP a =>
    isU_iff_isU_of_isU_div hP (ConeMonomials.laurentMonomial_ne_zero _ _) (hrat a)
  have hmap : ∀ b ∈ C.Q, ∃ a ∈ Q, φR a = b := by
    intro b hb; rw [hCQ] at hb; exact AddSubmonoid.mem_map.mp hb
  have key : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, (∀ a ∈ Q, (Desingularization.LogRegularModels.IsUnitIn ξ₁ (laurentMonomial e a) ↔ Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial e a))) → ξ = η := by
    intro ξ hξ hξu
    have hξspec : ξ ∈ Desingularization.LogRegularModels.spec R := (hVar.gen hV hRV).2 ⟨hξ.1, hξ.2.1⟩
    have hξA : ξ ∈ Desingularization.LogRegularModels.spec A := MonomialIdeals.mem_spec_of_le_of_mem_spec hB hVar hV hR hRV hξ.1 hξ.2.1
    have hξη : ξ ≤ η := by
      apply (hηiff ξ hξspec).1
      intro b hb hbF hbu
      obtain ⟨a, ha, rfl⟩ := hmap b hb
      have h1 : Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial e a) := (htr ξ hξ.2.1 a).2 hbu
      exact hbF ⟨hb, (htr ξ₁ h₁.2.1 a).1 ((hξu a ha).2 h1)⟩
    obtain ⟨g, hg⟩ := MonomialGenerators.exists_isMonomialGenerator_of_isBoundaryComponent hξ.2.2
    obtain ⟨a, ha, hga⟩ := MonomialIdeals.exists_isU_div_laurentMonomial hCG hMonomialDivUnitTimesMonomial h hξA hg.1
    have hηle : η ≤ ξ := by
      refine le_of_not_isU_monomialGenerator hL hGS hξ.1 hξ.2.2 hηV hξη hg ?_
      intro hgη
      have hau : Desingularization.LogRegularModels.IsUnitIn η (laurentMonomial e a) := (isU_iff_isU_of_isU_div hξη (ConeMonomials.laurentMonomial_ne_zero _ _) hga).1 hgη
      have hnot := (hηiff η hηR).2 le_rfl (φR a) (by rw [hCQ]; exact AddSubmonoid.mem_map_of_mem φR ha)
      apply hnot ?_ ((htr η hRη a).1 hau)
      intro hF
      have h1 : Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial e a) := (hξu a ha).1 ((htr ξ₁ h₁.2.1 a).2 hF.2)
      exact hg.2.1 ((isU_iff_isU_of_isU_div le_rfl (ConeMonomials.laurentMonomial_ne_zero _ _) hga).2 h1)
    exact le_antisymm hξη hηle
  rw [key ξ₁ h₁ (fun a _ => Iff.rfl), key ξ₂ h₂ hu]

end
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals
