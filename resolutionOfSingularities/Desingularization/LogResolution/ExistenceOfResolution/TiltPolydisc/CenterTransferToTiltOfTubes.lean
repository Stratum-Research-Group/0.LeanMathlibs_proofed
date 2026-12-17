import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.NonUnitsOfLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.TiltPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToTiltOfTubes
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToTilt_of_tubesChart_conditional (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb)
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm V Λ kb := by
  intro _hF1 hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb _hι _hιb _hfin hCR hRX hCRb hRbX hred hRC hπ hπb hMP P τP R Rb
    hCU hR hRb S' _ C' L Lb A' σ' z δ f₀ hpack z₂ j₂ τ₀₂ P₂ R₂ _hz₂ _hFF₂ _hx₂ hl₂ hd₂ hn₂ hP₂ hR₂
  have hT := hTC hAC K Kb jj F Fb red D T Tb hCR hRX hCRb hRbX hred hRC hπ hπb hMP
  have hpack' := hpack
  obtain ⟨-, -, hRbA, -, hsurj, hker, -, -, -, hpz, -, -, hnon, -⟩ := hpack'
  have hkerz : ∀ {x y : S'}, σ' x = σ' y → x ∈ z → y ∈ z := by
    intro x y hxy hx
    have h1 : x - y ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, hxy, sub_self]
    rw [hker, Ideal.mem_span_singleton'] at h1
    obtain ⟨c, hc⟩ := h1
    have h2 : x - y ∈ z := hc ▸ z.mul_mem_left c hpz
    have h3 := z.sub_mem hx h2
    rwa [sub_sub_cancel] at h3
  have hnz : ∀ s' : S', ((σ' s' : _) : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ s' ∈ z := by
    intro s'
    rw [hnon]
    constructor
    · rintro ⟨t, ht, he⟩
      exact hkerz he ht
    · intro h
      exact ⟨s', h, rfl⟩
  obtain ⟨τQ₂, Rb₂, hCU₂, hRb₂, hsp₂, hn₂'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.exists_tiltPoint_center_of_lift V hkb hPk hAC D Tb Rb C' L Lb A' σ' z δ f₀ hpack z₂ j₂ τ₀₂ P₂ hl₂ hd₂ hn₂ hP₂
  have hiff : R₂ = R ↔ Rb₂ = Rb := by
    have a := hT P P₂ τP τQ₂ R R₂ Rb Rb₂ hCU hCU₂ hR hR₂ hRb hRb₂
    have b := hT P₂ P τQ₂ τP R₂ R Rb₂ Rb hCU₂ hCU hR₂ hR hRb₂ hRb
    exact ⟨fun h => le_antisymm (a.1 h.le) (b.1 h.ge), fun h => le_antisymm (a.2 h.le) (b.2 h.ge)⟩
  refine ⟨hiff.trans ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · ext s'
    rw [← hn₂' s', ← hnz s', h]
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.spec_eq_of_nonUnitsIn_iff hsp₂ hRbA
    intro a
    obtain ⟨s', rfl⟩ := hsurj a
    rw [hn₂' s', hnz s', h]
  · intro z₃ j₃ τ₀₃ P₃ R₃ _hz₃ _hFF₃ _hx₃ hl₃ hd₃ hn₃ hP₃ hR₃ heq
    obtain ⟨τQ₃, Rb₃, hCU₃, hRb₃, -, hn₃'⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltCentersMatchPrimesGivenEvalSeminorm.exists_tiltPoint_center_of_lift V hkb hPk hAC D Tb Rb C' L Lb A' σ' z δ f₀ hpack z₃ j₃ τ₀₃ P₃ hl₃ hd₃ hn₃ hP₃
    have a := hT P₂ P₃ τQ₂ τQ₃ R₂ R₃ Rb₂ Rb₃ hCU₂ hCU₃ hR₂ hR₃ hRb₂ hRb₃
    have b := hT P₃ P₂ τQ₃ τQ₂ R₃ R₂ Rb₃ Rb₂ hCU₃ hCU₂ hR₃ hR₂ hRb₃ hRb₂
    have hRbe : Rb₃ = Rb₂ := le_antisymm (a.1 heq.le) (b.1 heq.ge)
    ext s'
    rw [← hn₃' s', ← hn₂' s', hRbe]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToTiltOfTubes
