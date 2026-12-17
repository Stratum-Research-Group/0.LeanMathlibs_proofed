import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointCharacterization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem mem_tube_and_idealNorm_eq (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hSt : StabilityProperties k) {W : BirationalSpace k K} (c : PresentationChain F V)
    (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hwt : w ∈ F.tube V) (hz : z ∈ V) (hw : w.HasCenterOn z)
    (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z) (hηξ : η.HasCenterOn ξ)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) :
    η ∈ F.tube V ∧ idealNorm F.X F.π η = idealNorm F.X F.π w := by
  obtain ⟨hWv, _, hMod, hQ, _, hiff⟩ := hM.var hW
  have hIW : IsCoherentIdeal W (pullback F.X F.π) := hQ.1
  have hWW : IsOpenIn W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨hηV, hzη⟩ := (hV.gen hVv hz).mp hηR
  obtain ⟨hξV, hzξ⟩ := (hV.gen hVv hz).mp hξz
  have hzW := hVW.1 hz
  have hηW := hVW.1 hηV
  have hξW := hVW.1 hξV
  obtain ⟨h1, hkw⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl
  have hSw := hG.isNonarchimedeanMulSeminorm_of_hasCenter hw
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  obtain ⟨hπz, _, Tz, hTzf, hTzne, hTz⟩ := hI.at_pt hWW hIW hzW
  have hge : ∀ f ∈ z, w.v f ≤ η.v f := fun f hf => by
    rw [hv f hf]; have := apply_constantCoeff_le_gaussNorm hG hSw (hkw f hf); rwa [constantCoeff_wordExpansion hA] at this
  have hwt' := hwt
  obtain ⟨hwX, hw1, _⟩ := hwt'
  obtain ⟨hwW, hw1'⟩ := (hiff w.R).mpr ⟨hwX, hw1⟩
  have hgenw := hI.gen hWv hIW hzW hwW hw.1
  have hex : ∃ g ∈ pullback F.X F.π z, IsUnitIn w.R g := by
    by_contra hne
    push Not at hne
    have hsub : pullback F.X F.π z ⊆ nonUnitsIn w.R := fun g hg => ⟨hw.1 (hπz hg), hne g hg⟩
    have h1n : (1 : K) ∈ nonUnitsIn w.R := by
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
      (subset_spanIn (R := η.R) hgπ)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hηg.2.1] at this
  obtain ⟨hηX, hηπ⟩ := (hiff η.R).mp ⟨hηW, hη1⟩
  refine ⟨⟨hηX, hηπ, ξ, hξV, hηξ⟩, ?_⟩
  have hOver : LiesOver W F.X := hMod.1
  rw [← hP.norm_pull F.var hWv hOver F.idl ⟨ξ, hξW, hηξ⟩, ← hP.norm_pull F.var hWv hOver F.idl ⟨z, hzW, hw⟩]
  have hTzs : Tz ⊆ z := fun x hx => hπz (by rw [hTz]; exact subset_spanIn hx)
  obtain ⟨⟨g0, hg0T, hg0⟩, hwle⟩ := hP.norm hWv hzW hw hTzf (let ⟨x, hx, _⟩ := hTzne; ⟨x, hx⟩) hTzs hTz
  obtain ⟨hπξ, _, Tξ, hTξf, hTξne, hTξ⟩ := hI.at_pt hWW hIW hξW
  have hTξs : Tξ ⊆ ξ := fun x hx => hπξ (by rw [hTξ]; exact subset_spanIn hx)
  obtain ⟨⟨g1, hg1T, hg1⟩, hηle⟩ := hP.norm hWv hξW hηξ hTξf (let ⟨x, hx, _⟩ := hTξne; ⟨x, hx⟩) hTξs hTξ
  have hgenξ := hI.gen hWv hIW hzW hξW hzξ
  have ht : 0 ≤ idealNorm W (pullback F.X F.π) w := by rw [hg0]; exact w.nonneg _
  have hInvπ := (hC.pi c hW hVW hInv).1
  have hEqv := (hC.isEquivariant_and_blowup_of_isStable c hVv hInv hInvπ).1
  have hSI := (hSt.icl_rad c hVv hInv hEqv hInvπ).1
  have hki : Preserves (wordExpansion l).τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback F.X F.π z)) :=
    hA.word_keeps l ((hIc.span (R := z) (I := pullback F.X F.π z)).1 ▸ Submodule.zero_mem _)
      (fun p hp => hSI.2 z hz p ((hC.word_ok c hz hl).1 p hp))
  have hup : ∀ s ∈ pullback F.X F.π z, η.v s ≤ idealNorm W (pullback F.X F.π) w := by
    intro s hs
    rw [hv s (hπz hs)]
    apply gaussNorm_le; intro d
    have hsi : s ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback F.X F.π z) := (hIc.span (R := z)).2.2.1 (subset_spanIn hs)
    exact hIc.norm hw (fun x hx => hw.1 (hπz hx)) (hw.1 (hkw s (hπz hs) d)) (hki s hsi d) ht hwle
  apply le_antisymm
  · rw [hg1]
    have hg1π : g1 ∈ pullback F.X F.π ξ := by rw [hTξ]; exact subset_spanIn hg1T
    rw [hgenξ] at hg1π
    exact (hG.span_le hSη (fun x hx => hzξ (hπz hx)) ht hup).1 g1 hg1π
  · rw [hg0]
    have hg0π : g0 ∈ pullback F.X F.π z := by rw [hTz]; exact subset_spanIn hg0T
    refine le_trans (hge g0 (hπz hg0π)) (hηle g0 ?_)
    rw [hgenξ]; exact subset_spanIn hg0π
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
