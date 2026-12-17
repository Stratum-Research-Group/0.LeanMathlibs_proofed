import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SpecSubsetExtensionField
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductTiltInvertibleIdealRoot
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
universe u
namespace PrimesInMixedLaurentExtension

variable {Λ K₂ K₃ : Type u} [CommRing Λ] [Field K₂] [Field K₃] [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K₂ K₃]
  [IsScalarTower Λ K₂ K₃]

theorem isPrime_span_algebraMap_of_isSurjectiveOnLocalRings {A : Subalgebra Λ K₂} {B : Subalgebra Λ K₃} {j j' : ℕ} (G₂ : TorusGrading Λ K₂ j)
    (G₃ : TorusGrading Λ K₃ j') (x : A) (y : B) (honto : IsSurjectiveOnLocalRings (spec A) (spec B))
    (hloc : IsLocallyProductAffineTorusGraded G₂ G₃ (spec A) (spec B)) (hx : (Ideal.span {x} : Ideal A).IsPrime)
    (hy : (y : K₃) = algebraMap K₂ K₃ x) : (Ideal.span {y} : Ideal B).IsPrime := by
  by_cases hx0 : (x : K₂) = 0
  · have : y = 0 := Subtype.ext (by rw [hy, hx0, map_zero]; rfl)
    rw [this, Ideal.span_singleton_eq_bot.2 rfl]; exact Ideal.isPrime_bot
  set Y := algebraMap K₂ K₃ x with hYdef
  have hY0 : Y ≠ 0 := (map_ne_zero _).2 hx0
  have hBR : ∀ R ∈ spec B, B ≤ R := by rintro R ⟨q, _, rfl⟩; exact le_localizationAt B q
  have hmemdiv : ∀ b : B, (b : K₃) / Y ∈ B → b ∈ Ideal.span {y} := fun b h =>
    Ideal.mem_span_singleton'.2 ⟨⟨_, h⟩, Subtype.ext (by push_cast; rw [hy]; field_simp)⟩
  have hnot : ∀ b : B, b ∉ Ideal.span {y} → ∃ R ∈ spec B, (b : K₃) / Y ∉ R := by
    intro b hb; by_contra h; push_neg at h; exact hb (hmemdiv b (mem_of_forall_mem_spec h))
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : B) ∈ (Ideal.span {y} : Ideal B) := by rw [htop]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
    have hcK : (c : K₃) * Y = 1 := by rw [← hy]; simpa using congrArg Subtype.val hc
    obtain ⟨R', hR', hdom⟩ := honto.2 _ ⟨_, hx, rfl⟩
    have hxN : (x : K₂) ∈ nonUnitsIn (localizationAt A (Ideal.span {x})) :=
      ⟨le_localizationAt _ _ x.2, not_isUnitIn_of_mem hx (Ideal.subset_span rfl)⟩
    have h2 := hdom.2 hxN
    apply h2.2
    refine ⟨h2.1, hx0, ?_⟩
    show (IsScalarTower.toAlgHom Λ K₂ K₃) (x : K₂)⁻¹ ∈ R'
    rw [IsScalarTower.toAlgHom_apply, map_inv₀, ← hYdef, inv_eq_of_mul_eq_one_left hcK]
    exact hBR R' hR' c.2
  · intro a b hab
    by_contra h
    push_neg at h
    obtain ⟨R₁, hR₁, ha1⟩ := hnot a h.1
    obtain ⟨R₂, hR₂, hb2⟩ := hnot b h.2
    obtain ⟨D₁, e₁, e₂, z₁, -, -, hD₁, hz₁, -, hR₁C, hC₁⟩ := hloc R₁ hR₁
    obtain ⟨D₂, f₁, f₂, z₂, -, -, hD₂, hz₂, -, hR₂C, hC₂⟩ := hloc R₂ hR₂
    have hC₁' : spec (mixedLaurentExtension D₁ e₁ e₂ z₁) = {R | R ∈ spec B ∧ ∀ a ∈ D₁, algebraMap K₂ K₃ a ∈ R} := hC₁
    have hC₂' : spec (mixedLaurentExtension D₂ f₁ f₂ z₂) = {R | R ∈ spec B ∧ ∀ a ∈ D₂, algebraMap K₂ K₃ a ∈ R} := hC₂
    have hB₁ : B ≤ mixedLaurentExtension D₁ e₁ e₂ z₁ := le_of_spec_subset_in_extensionField (hC₁' ▸ fun R hR => hR.1)
    have hCR₁ : mixedLaurentExtension D₁ e₁ e₂ z₁ ≤ R₁ := fun c hc => by
      obtain ⟨q, _, hq⟩ := hR₁C; rw [hq]; exact le_localizationAt _ q hc
    have hCR₂ : mixedLaurentExtension D₂ f₁ f₂ z₂ ≤ R₂ := fun c hc => by
      obtain ⟨q, _, hq⟩ := hR₂C; rw [hq]; exact le_localizationAt _ q hc
    have hxD₁ : (x : K₂)⁻¹ ∉ D₁ := by
      intro hi; apply ha1
      have : Y⁻¹ ∈ R₁ := hCR₁ (by rw [hYdef, ← map_inv₀]; exact algebraMap_mem_mixedLaurentExtension D₁ z₁ hi)
      rw [div_eq_mul_inv]; exact mul_mem (hBR R₁ hR₁ a.2) this
    have hxD₂ : (x : K₂)⁻¹ ∉ D₂ := by
      intro hi; apply hb2
      have : Y⁻¹ ∈ R₂ := hCR₂ (by rw [hYdef, ← map_inv₀]; exact algebraMap_mem_mixedLaurentExtension D₂ z₂ hi)
      rw [div_eq_mul_inv]; exact mul_mem (hBR R₂ hR₂ b.2) this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hab
    have hcK : (a : K₃) * b = Y * c := by
      have := congrArg Subtype.val hc; push_cast at this; rw [← this, hy]; ring
    rcases prime_algebraMap_mixedLaurentExtension D₁ hz₁ (isPrime_span_of_inv_not_mem hx hx0 hD₁ hxD₁) (hB₁ a.2) (hB₁ b.2) (hB₁ c.2) hcK with
      ⟨a', ha', e⟩ | ⟨b', hb', e⟩
    · apply ha1
      have e' : (a : K₃) = Y * a' := e
      rw [e', mul_div_cancel_left₀ _ hY0]; exact hCR₁ ha'
    · obtain ⟨b'', hb'', e'⟩ := exists_eq_mul_of_mem_other_mixedLaurentExtension hx hx0 hD₁ hz₁ hC₁' hxD₁ hD₂ hz₂ hC₂' hxD₂ b.2 hb' e
      apply hb2
      have e'' : (b : K₃) = Y * b'' := e'
      rw [e'', mul_div_cancel_left₀ _ hY0]; exact hCR₂ hb''

end PrimesInMixedLaurentExtension

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
