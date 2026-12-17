import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ProductAffineLine
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k : Type u} [CommRing k]

theorem exists_finite_cover_isRadiusTorsorChartData (hb : ChartAxioms k) (hgr : GradingProperties k) (hm : ModelProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {N D : IdealSheaf k K} {r : ℕ} (hH : RadiusTorsorHypotheses F W V' N D r) :
    ∃ S0 : Set (Subalgebra k K × K × K), S0.Finite ∧ (∀ c ∈ S0, IsRadiusTorsorChartData F.G V' N D c.1 c.2.1 c.2.2) ∧
      ∀ R ∈ V', ∃ c ∈ S0, R ∈ spec c.1 := by
  classical
  have hW : IsNormalVariety W := (hm.var hH.1).1
  obtain ⟨⟨s, hsf, -, hsc, hWs⟩, -⟩ := hW
  have hch := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties hb hgr
  have key : ∀ Ai ∈ s, ∃ S : Set (Subalgebra k K × K × K), S.Finite ∧
      (∀ c ∈ S, IsRadiusTorsorChartData F.G V' N D c.1 c.2.1 c.2.2) ∧ ∀ R ∈ V', R ∈ spec Ai → ∃ c ∈ S, R ∈ spec c.1 := by
    intro Ai hAi
    let Ti : Set K := {f | f ∈ Ai ∧ f ≠ 0 ∧ ∃ c : Subalgebra k K × K × K,
      IsRadiusTorsorChartData F.G V' N D c.1 c.2.1 c.2.2 ∧ spec (away Ai f) ⊆ spec c.1}
    obtain ⟨T', hT'T, hT'f, hT'⟩ := hb.qc (hsc Ai hAi) (fun f (hf : f ∈ Ti) => hf.1)
    choose! c hc using fun f (hf : f ∈ Ti) => hf.2.2
    refine ⟨c '' T', hT'f.image c, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩; exact (hc f (hT'T hf)).1
    · intro R hRV hRi
      obtain ⟨A, m₁, m₂, hD, hRA⟩ := hch K j F W V' N D r hH R hRV
      obtain ⟨f, hfA, g, hgA, hfU, hgU, heq⟩ := hb.refine (hsc Ai hAi) hD.1 hRi hRA
      have hfT : f ∈ Ti := ⟨hfA, hfU.2.1, (A, m₁, m₂), hD, by
        rw [heq, (hb.away_chart hD.1 hgA hgU.2.1).2]; exact fun R h => h.1⟩
      obtain ⟨f', hf'T, hf'U⟩ := hT' R hRi ⟨f, hfT, hfU⟩
      refine ⟨c f', ⟨f', hf'T, rfl⟩, (hc f' (hT'T hf'T)).2 ?_⟩
      rw [(hb.away_chart (hsc Ai hAi) (hT'T hf'T).1 (hT'T hf'T).2.1).2]
      exact ⟨hRi, hf'U⟩
  choose! S hS using key
  refine ⟨⋃ Ai ∈ s, S Ai, hsf.biUnion (fun Ai hAi => (hS Ai hAi).1), ?_, ?_⟩
  · intro c hc
    simp only [Set.mem_iUnion] at hc
    obtain ⟨Ai, hAi, hc⟩ := hc
    exact (hS Ai hAi).2.1 c hc
  · intro R hRV
    have hRW : R ∈ W := hH.2.1.1 hRV
    rw [hWs] at hRW
    simp only [Set.mem_iUnion] at hRW
    obtain ⟨Ai, hAi, hRi⟩ := hRW
    obtain ⟨c, hc, hRc⟩ := (hS Ai hAi).2.2 R hRV hRi
    exact ⟨c, Set.mem_biUnion hAi hc, hRc⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
universe u

theorem radiusTorsorIsVariety_of_krullDomainProperty (k : Type u) [CommRing k] (hb : ChartAxioms k) (hgr : GradingProperties k) (hm : ModelProperties k) (hk : KrullDomainProperty k)
    (hnf : NormalizationFinite k) : RadiusTorsorIsVariety k := by
  intro K _ _ _ j F W V' N D r hH K' _ _ _ _ T hT hTK
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨-, -, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨S0, hS0f, hS0D, hS0c⟩ := exists_finite_cover_isRadiusTorsorChartData hb hgr hm hH
  have htr : ∀ A m₁ m₂, IsRadiusTorsorChartData F.G V' N D A m₁ m₂ → ∀ R' ∈ spec (radiusTorsorChart A m₁ m₂ r T), comapBase R' ∈ spec A := by
    intro A m₁ m₂ hD R' hRA
    obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
    exact comapBase_mem_spec_of_mem_spec_normalization hb hk hD.1 (u := radiusTorsorUnit m₁ m₂ r T) (RadiusTorsor.transcendental_radiusTorsorUnit h₁ h₂ hr hT) hRA
  have hchart : ∀ c ∈ S0, IsNormalAffineChart (radiusTorsorChart c.1 c.2.1 c.2.2 r T) := by
    intro c hc
    have hD := hS0D c hc
    obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
    have hq : c.2.1 / c.2.2 ∈ c.1 := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
    exact RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTK
  have hdown : ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T, comapBase R' ∈ V' ∧
      ∃ c ∈ S0, R' ∈ spec (radiusTorsorChart c.1 c.2.1 c.2.2 r T) := by
    rintro R' ⟨A, m₁, m₂, hD, hRA⟩
    have hRV := hD.2.2.1 (htr A m₁ m₂ hD R' hRA)
    obtain ⟨c, hc, hRc⟩ := hS0c _ hRV
    exact ⟨hRV, c, hc, mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hH hT hTK hD (hS0D c hc) hRA hRc⟩
  obtain ⟨R0, hR0⟩ := hH.2.2.1
  obtain ⟨c0, hc0, -⟩ := hS0c R0 hR0
  refine ⟨⟨(fun c => radiusTorsorChart c.1 c.2.1 c.2.2 r T) '' S0, hS0f.image _, ⟨_, c0, hc0, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩; exact hchart c hc
  · ext R'
    simp only [Set.mem_iUnion]
    constructor
    · intro hR'
      obtain ⟨-, c, hc, h⟩ := hdown R' hR'
      exact ⟨_, ⟨c, hc, rfl⟩, h⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
      exact ⟨c.1, c.2.1, c.2.2, hS0D c hc, h⟩
  · intro R₁ h₁ R₂ h₂ O hO d₁ d₂
    have hW : IsNormalVariety W := (hm.var hH.1).1
    obtain ⟨hR1V, c, hc, hc1⟩ := hdown R₁ h₁
    obtain ⟨hR2V, -⟩ := hdown R₂ h₂
    have heq := hW.2 _ (hH.2.1.1 hR1V) _ (hH.2.1.1 hR2V) (comapBase O) (CubeVariety.forall_mem_or_inv_mem_comapBase hO)
      (CubeVariety.dominates_comapBase d₁) (CubeVariety.dominates_comapBase d₂)
    have hR1c : comapBase R₁ ∈ spec c.1 := htr _ _ _ (hS0D c hc) R₁ hc1
    obtain ⟨A₂, n₁, n₂, hD₂, hR2A⟩ := h₂
    have hc2 : R₂ ∈ spec (radiusTorsorChart c.1 c.2.1 c.2.2 r T) :=
      mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hH hT hTK hD₂ (hS0D c hc) hR2A (heq ▸ hR1c)
    obtain ⟨_, -, huniq⟩ := hb.centre (hb.val hO).1 ((RadiusTorsor.le_of_mem_spec hc2).trans d₂.1)
    exact (huniq R₁ ⟨hc1, d₁⟩).trans (huniq R₂ ⟨hc2, d₂⟩).symm

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
