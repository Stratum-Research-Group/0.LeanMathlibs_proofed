import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TubeIdealNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isInvariantPoint_of_hasCenter (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hξz : ξ ∈ spec z) (hηξ : η.HasCenterOn ξ)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) : IsInvariantPoint c ξ := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  have hnξ := isNoetherianRing_of_mem hB hV hVv hξV
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  intro p hp f hf d
  have hkp : Preserves p.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV hp).1
  have hx := hkp f hf.1 d
  refine ⟨hx, ?_⟩
  rw [← (hηξ.2 _ hx).2]
  have h1 := (hG.le_gaussNorm hSη (hkp f hf.1)).1 d
  rw [gaussNorm_expansion_eq_at_center_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv hp f hf.1] at h1
  exact lt_of_le_of_lt h1 ((hηξ.2 f hf.1).2.mpr hf.2)

theorem isInvariantPoint_support (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z)
    (hηξ : η.HasCenterOn ξ) (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) : IsInvariantPoint c η.R := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hηV : η.R ∈ V := ((hV.gen hVv hz).mp hηR).1
  have hηRξ : η.R ∈ spec ξ := (hV.gen hVv hξV).mpr ⟨hηV, hηξ.1⟩
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  have hnξ := isNoetherianRing_of_mem hB hV hVv hξV
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  have hok := hC.word_ok c hz hl
  have hspan : spanIn η.R (nonUnitsIn η.R) = nonUnitsIn η.R := hB.nonU_add (hP.loc η)
  have key : ∀ p0 ∈ l, Preserves p0.τ (nonUnitsIn η.R) := by
    intro p0 hp0 f hf
    have hmξ := isMember_of_mem_spec hC c hVv hz hξz (hok.1 p0 hp0)
    have hmη := isMember_of_mem_spec hC c hVv hz hηR (hok.1 p0 hp0)
    have hkη : Preserves p0.τ η.R := (hC.mapsCoeffsInto_of_isMember c hVv hInv hηV hmη).1
    have hkξ : Preserves p0.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV hmξ).1
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.mp hηRξ).2.2 f hf.1
    have hbη : b ∈ η.R := hηξ.1 hb
    have hf0 : η.v (a / b) = 0 := (η.supp _ hf.1).mpr hf.2
    have hab : a = a / b * b := by field_simp [hbU.2.1]
    have ha0 : η.v a = 0 := by rw [hab, η.mul _ hf.1 _ hbη, hf0, zero_mul]
    have hgs := gaussNorm_expansion_eq_at_center_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv hmξ a ha
    rw [ha0] at hgs
    have hA0 : HasCoeffsIn (spanIn η.R (nonUnitsIn η.R)) (p0.τ a) := fun d => by
      apply subset_spanIn
      have hx := hkξ a ha d
      have h1 := (hG.le_gaussNorm hSη (hkξ a ha)).1 d
      rw [hgs] at h1
      exact ⟨hηξ.1 hx, (η.supp _ (hηξ.1 hx)).mp (le_antisymm h1 (η.nonneg _))⟩
    have hinv := hA.coefIn_inv (R := η.R) (hkη b hbη) (by rw [p0.id0]; exact hbU)
    have hmul := hA.coefIn_mul hinv.1 hA0
    rw [hspan] at hmul
    have he : p0.τ a = p0.τ (a / b) * p0.τ b := by rw [← map_mul, ← hab]
    have he2 : p0.τ (a / b) = (p0.τ b)⁻¹ * p0.τ a := by
      rw [he, mul_comm, mul_assoc, hinv.2, mul_one]
    rw [he2]; exact hmul
  intro p hp
  rcases hp with h | ⟨m, hm, hpm⟩
  · subst h; exact key _ hok.2.2.1
  · obtain ⟨p0, hp0l, hp0m⟩ := hok.2.2.2 m hm
    have hp0η : p0 ∈ m.presentationsAt η.R := hC.at_gen m hVv hz hηR hp0m
    have := (hC.keeps_rep m hVv hηV (le_refl η.R) hp0η hpm (I := nonUnitsIn η.R)).1
    rw [hspan] at this
    exact this (key p0 hp0l)

theorem isGaussPoint_self (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z)
    (hηξ : η.HasCenterOn ξ) (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) : c.IsGaussPoint η η := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hηV : η.R ∈ V := ((hV.gen hVv hz).mp hηR).1
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  have hnξ := isNoetherianRing_of_mem hB hV hVv hξV
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  obtain ⟨l', hl'⟩ := hC.word_ex c hVv hξV
  have hok := hC.word_ok c hξV hl'
  refine ⟨ξ, hξV, hηξ, hηξ.1, hηV, l', hl', fun f hf => ?_⟩
  rw [gaussNorm_eq_gaussNorm_toFun]
  refine (gaussNorm_wordExpansion_eq_of_forall_mem hA hG hSη l' (fun p hp => ⟨(hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (hok.1 p hp)).1,
    gaussNorm_expansion_eq_at_center_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv (hok.1 p hp)⟩) f hf).symm
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
