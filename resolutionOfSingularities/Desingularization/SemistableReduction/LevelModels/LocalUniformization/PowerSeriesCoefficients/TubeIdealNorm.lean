import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointCharacterization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem mem_tube_and_idealNorm_eq (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk) (hM : ModelProperties vk)
    (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hSt : StabilityProperties vk) {W : ModelSpace vk K} (c : PresentationChain F V)
    (hW : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W) (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V)
    {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} {l : List (LocalPresentation vk K)} (hwt : w ∈ F.tube V) (hz : z ∈ V) (hw : w.HasCenter z)
    (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z) (hηξ : η.HasCenter ξ)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((expansionOfList l).τ f)) :
    η ∈ F.tube V ∧ idealNorm F.X F.π η = idealNorm F.X F.π w := by
  obtain ⟨hWv, _, hMod, hQ, _, hiff⟩ := hM.var hW
  have hIW : IsCoherentIdealSheaf W (pullback F.X F.π) := hQ.1
  have hWW : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨hηV, hzη⟩ := (hV.gen hVv hz).mp hηR
  obtain ⟨hξV, hzξ⟩ := (hV.gen hVv hz).mp hξz
  have hzW := hVW.1 hz
  have hηW := hVW.1 hηV
  have hξW := hVW.1 hξV
  obtain ⟨h1, hkw⟩ := mapsCoeffsInto_expansionOfList hA hC c hVv hInv hz hl
  have hSw := hG.isBoundedMulSeminorm_toFun_of_hasCenter hw
  have hSη := hG.isBoundedMulSeminorm_toFun_of_hasCenter hηξ
  obtain ⟨hπz, _, Tz, hTzf, hTzne, hTz⟩ := hI.at_pt hWW hIW hzW
  have hge : ∀ f ∈ z, w.v f ≤ η.v f := fun f hf => by
    rw [hv f hf]; have := constantCoeff_le_gaussNorm hG hSw (hkw f hf); rwa [constantCoeff_expansionOfList hA] at this
  have hwt' := hwt
  obtain ⟨hwX, hw1, _⟩ := hwt'
  obtain ⟨hwW, hw1'⟩ := (hiff w.R).mpr ⟨hwX, hw1⟩
  have hgenw := hI.gen hWv hIW hzW hwW hw.1
  have hex : ∃ g ∈ pullback F.X F.π z, IsUnitIn w.R g := by
    by_contra hne
    push Not at hne
    have hsub : pullback F.X F.π z ⊆ nonunitsIn w.R := fun g hg => ⟨hw.1 (hπz hg), hne g hg⟩
    have h1n : (1 : K) ∈ nonunitsIn w.R := by
      rw [← hB.nonU_add (hP.loc w)]; rw [hgenw] at hw1'
      exact Submodule.span_mono hsub hw1'
    exact h1n.2 (isUnitIn_one w.R)
  obtain ⟨g, hgπ, hgU⟩ := hex
  have hgz : g ∈ z := hπz hgπ
  have hgη : g ∈ η.R := hzη hgz
  have hwg : w.v g ≠ 0 := fun h0 => ((w.supp g (hw.1 hgz)).mp h0) hgU
  have hηg : IsUnitIn η.R g := by
    by_contra hn
    have := (η.supp g hgη).mpr hn
    have h2 := hge g hgz
    have h3 := w.nonneg g
    exact hwg (le_antisymm (by linarith) h3)
  have hη1 : (1 : K) ∈ pullback F.X F.π η.R := by
    rw [hI.gen hWv hIW hzW hηW hzη]
    have := Submodule.smul_mem (Submodule.span η.R (pullback F.X F.π z)) (⟨g⁻¹, hηg.2.2⟩ : η.R)
      (subset_span (R := η.R) hgπ)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hηg.2.1] at this
  obtain ⟨hηX, hηπ⟩ := (hiff η.R).mp ⟨hηW, hη1⟩
  refine ⟨⟨hηX, hηπ, ξ, hξV, hηξ⟩, ?_⟩
  have hOver : IsOver W F.X := hMod.1
  rw [← hP.norm_pull F.var hWv hOver F.idl ⟨ξ, hξW, hηξ⟩, ← hP.norm_pull F.var hWv hOver F.idl ⟨z, hzW, hw⟩]
  have hTzs : Tz ⊆ z := fun x hx => hπz (by rw [hTz]; exact subset_span hx)
  obtain ⟨⟨g0, hg0T, hg0⟩, hwle⟩ := hP.norm hWv hzW hw hTzf (let ⟨x, hx, _⟩ := hTzne; ⟨x, hx⟩) hTzs hTz
  obtain ⟨hπξ, _, Tξ, hTξf, hTξne, hTξ⟩ := hI.at_pt hWW hIW hξW
  have hTξs : Tξ ⊆ ξ := fun x hx => hπξ (by rw [hTξ]; exact subset_span hx)
  obtain ⟨⟨g1, hg1T, hg1⟩, hηle⟩ := hP.norm hWv hξW hηξ hTξf (let ⟨x, hx, _⟩ := hTξne; ⟨x, hx⟩) hTξs hTξ
  have hgenξ := hI.gen hWv hIW hzW hξW hzξ
  have ht : 0 ≤ idealNorm W (pullback F.X F.π) w := by rw [hg0]; exact w.nonneg _
  have hInvπ := (hC.pi c hW hVW hInv).1
  have hEqv := (hC.isEquivariant_and_isEquivariant_blowup c hVv hInv hInvπ).1
  have hSI := (hSt.icl_rad c hVv hInv hEqv hInvπ).1
  have hki : MapsCoeffsInto (expansionOfList l).τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (pullback F.X F.π z)) :=
    hA.word_keeps l ((hIc.span (R := z) (I := pullback F.X F.π z)).1 ▸ Submodule.zero_mem _)
      (fun p hp => hSI.2 z hz p ((hC.word_ok c hz hl).1 p hp))
  have hup : ∀ s ∈ pullback F.X F.π z, η.v s ≤ idealNorm W (pullback F.X F.π) w := by
    intro s hs
    rw [hv s (hπz hs)]
    apply gaussNorm_le; intro d
    have hsi : s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (pullback F.X F.π z) := (hIc.span (R := z)).2.2.1 (subset_span hs)
    exact hIc.norm hw (fun x hx => hw.1 (hπz hx)) (hw.1 (hkw s (hπz hs) d)) (hki s hsi d) ht hwle
  apply le_antisymm
  · rw [hg1]
    have hg1π : g1 ∈ pullback F.X F.π ξ := by rw [hTξ]; exact subset_span hg1T
    rw [hgenξ] at hg1π
    exact (hG.span_le hSη (fun x hx => hzξ (hπz hx)) ht hup).1 g1 hg1π
  · rw [hg0]
    have hg0π : g0 ∈ pullback F.X F.π z := by rw [hTz]; exact subset_span hg0T
    refine le_trans (hge g0 (hπz hg0π)) (hηle g0 ?_)
    rw [hgenξ]; exact subset_span hg0π
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
