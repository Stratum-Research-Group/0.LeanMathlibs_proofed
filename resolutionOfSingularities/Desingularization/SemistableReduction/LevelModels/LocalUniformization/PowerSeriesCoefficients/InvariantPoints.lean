import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TubeIdealNorm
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

theorem isInvariantPoint_of_hasCenter (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (c : PresentationChain F V)
    {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} {l : List (LocalPresentation vk K)} (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V)
    (hz : z ∈ V) (hw : w.HasCenter z) (hl : c.IsPresentationWordAt z l) (hξz : ξ ∈ spec z) (hηξ : η.HasCenter ξ)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((expansionOfList l).τ f)) : IsInvariantPoint c ξ := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hn := isPoint_or_isAffineChart_of_mem hB hV hVv hz
  have hnξ := isPoint_or_isAffineChart_of_mem hB hV hVv hξV
  have hSη := hG.isBoundedMulSeminorm_toFun_of_hasCenter hηξ
  intro p hp f hf d
  have hkp : MapsCoeffsInto p.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV hp).1
  have hx := hkp f hf.1 d
  refine ⟨hx, ?_⟩
  rw [← (hηξ.2 _ hx).2]
  have h1 := (hG.le_gaussNorm hSη (hkp f hf.1)).1 d
  rw [gaussNorm_expansion_eq_self_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv hp f hf.1] at h1
  exact lt_of_le_of_lt h1 ((hηξ.2 f hf.1).2.mpr hf.2)

theorem isInvariantPoint_support (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hP : ValuationPointProperties vk) (c : PresentationChain F V)
    {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} {l : List (LocalPresentation vk K)} (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V)
    (hz : z ∈ V) (hw : w.HasCenter z) (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z)
    (hηξ : η.HasCenter ξ) (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((expansionOfList l).τ f)) : IsInvariantPoint c η.R := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hηV : η.R ∈ V := ((hV.gen hVv hz).mp hηR).1
  have hηRξ : η.R ∈ spec ξ := (hV.gen hVv hξV).mpr ⟨hηV, hηξ.1⟩
  have hn := isPoint_or_isAffineChart_of_mem hB hV hVv hz
  have hnξ := isPoint_or_isAffineChart_of_mem hB hV hVv hξV
  have hSη := hG.isBoundedMulSeminorm_toFun_of_hasCenter hηξ
  have hok := hC.word_ok c hz hl
  have hspan : span η.R (nonunitsIn η.R) = nonunitsIn η.R := hB.nonU_add (hP.loc η)
  have key : ∀ p0 ∈ l, MapsCoeffsInto p0.τ (nonunitsIn η.R) := by
    intro p0 hp0 f hf
    have hmξ := isMember_of_mem_spec hC c hVv hz hξz (hok.1 p0 hp0)
    have hmη := isMember_of_mem_spec hC c hVv hz hηR (hok.1 p0 hp0)
    have hkη : MapsCoeffsInto p0.τ η.R := (hC.mapsCoeffsInto_of_isMember c hVv hInv hηV hmη).1
    have hkξ : MapsCoeffsInto p0.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV hmξ).1
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.mp hηRξ).2.2 f hf.1
    have hbη : b ∈ η.R := hηξ.1 hb
    have hf0 : η.v (a / b) = 0 := (η.supp _ hf.1).mpr hf.2
    have hab : a = a / b * b := by field_simp [hbU.2.1]
    have ha0 : η.v a = 0 := by rw [hab, η.mul _ hf.1 _ hbη, hf0, zero_mul]
    have hgs := gaussNorm_expansion_eq_self_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv hmξ a ha
    rw [ha0] at hgs
    have hA0 : HasCoeffsIn (span η.R (nonunitsIn η.R)) (p0.τ a) := fun d => by
      apply subset_span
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
    have := (hC.keeps_rep m hVv hηV (le_refl η.R) hp0η hpm (I := nonunitsIn η.R)).1
    rw [hspan] at this
    exact this (key p0 hp0l)

theorem isGaussPoint_self_of_eq_gaussNorm (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hG : GaussNormProperties vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (c : PresentationChain F V)
    {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} {l : List (LocalPresentation vk K)} (hVv : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V)
    (hz : z ∈ V) (hw : w.HasCenter z) (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z)
    (hηξ : η.HasCenter ξ) (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((expansionOfList l).τ f)) : c.IsGaussPoint η η := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hηV : η.R ∈ V := ((hV.gen hVv hz).mp hηR).1
  have hn := isPoint_or_isAffineChart_of_mem hB hV hVv hz
  have hnξ := isPoint_or_isAffineChart_of_mem hB hV hVv hξV
  have hSη := hG.isBoundedMulSeminorm_toFun_of_hasCenter hηξ
  obtain ⟨l', hl'⟩ := hC.word_ex c hVv hξV
  have hok := hC.word_ok c hξV hl'
  refine ⟨ξ, hξV, hηξ, hηξ.1, hηV, l', hl', fun f hf => ?_⟩
  rw [gaussNorm_eq_gaussNorm_toFun]
  refine (gaussNorm_expansionOfList_eq_self hA hG hSη l' (fun p hp => ⟨(hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (hok.1 p hp)).1,
    gaussNorm_expansion_eq_self_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv (hok.1 p hp)⟩) f hf).symm
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms
