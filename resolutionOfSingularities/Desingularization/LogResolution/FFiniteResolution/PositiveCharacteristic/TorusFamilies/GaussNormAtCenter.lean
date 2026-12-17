import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormOfWordExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem gaussNorm_C (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}
    (hS : IsNonarchimedeanMulSeminorm R ν) {f : K} (hf : f ∈ R) : gaussNorm ν (C f : MvPowerSeries σ K) = ν f := by
  classical
  have hc : HasCoeffsIn R (C f : MvPowerSeries σ K) := fun d => by
    rw [coeff_C]
    split_ifs
    · exact hf
    · exact R.zero_mem
  apply le_antisymm
  · apply gaussNorm_le
    intro d
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [hS.zero]
      exact hS.nonneg f
  · have h := apply_constantCoeff_le_gaussNorm hG hS hc
    simpa using h

theorem gaussNorm_wordExpansion_eq_of_forall_mem (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}
    (hS : IsNonarchimedeanMulSeminorm R ν) : ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ R ∧ ∀ g ∈ R, gaussNorm ν (p.τ g) = ν g) →
    ∀ f ∈ R, gaussNorm ν ((wordExpansion l).τ f) = ν f := by
  intro l
  induction l with
  | nil =>
    intro _ f hf
    exact gaussNorm_C hG hS hf
  | cons p l ih =>
    intro h f hf
    have hl : ∀ q ∈ l, Preserves q.τ R ∧ ∀ g ∈ R, gaussNorm ν (q.τ g) = ν g :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hkl : Preserves (wordExpansion l).τ R := hA.word_keeps l R.zero_mem (fun q hq => (hl q hq).1)
    have hp := h p (List.mem_cons_self ..)
    show gaussNorm ν (compExpansion p.τ (wordExpansion l).τ f) = ν f
    rw [hG.gaussNorm_compExpansion p.τ (wordExpansion l).τ hS hp.1 hkl f hf]
    rw [gaussNorm_congr (ν' := ν) (fun d => hp.2 _ (hkl f hf d))]
    exact ih hl f hf

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isMember_of_mem_spec (hC : ChainProperties k) (c : PresentationChain F V) {z ξ : Subalgebra k K} {p : LocalPresentation k K} (hVv : IsNormalSeparatedVariety V)
    (hz : z ∈ V) (hξ : ξ ∈ spec z) (hp : IsMember c z p) : IsMember c ξ p := by
  rcases hp with h | ⟨m, hm, hpm⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, hC.at_gen m hVv hz hξ hpm⟩

theorem gaussNorm_expansion_eq_at_center_of_mem_word (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hn : IsNoetherianRing z) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hξz : ξ ∈ spec z)
    (hnξ : IsNoetherianRing ξ) (hηξ : η.HasCenterOn ξ) (hηz : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f))
    {p : LocalPresentation k K} (hp : p ∈ l) : ∀ f ∈ ξ, gaussNorm η.v (p.τ f) = η.v f := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hmz : IsMember c z p := (hC.word_ok c hz hl).1 p hp
  have hkξ : Preserves p.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (isMember_of_mem_spec hC c hVv hz hξz hmz)).1
  have hkz : Preserves p.τ z := (hC.mapsCoeffsInto_of_isMember c hVv hInv hz hmz).1
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  have hS1 := hG.isNonarchimedeanMulSeminorm_gaussNorm_comp p.τ hnξ hSη hkξ
  refine hG.loc_ext hξz hS1 hSη ?_
  intro f hf
  show gaussNorm η.v (p.τ f) = η.v f
  rw [gaussNorm_congr (ν' := fun g => gaussNorm w.v ((wordExpansion l).τ g)) (fun d => hηz _ (hkz f hf d))]
  rw [gaussNorm_expansion_eq_of_mem_word hA hC hG c hVv hInv hz hn hw hl hp f hf, hηz f hf]

theorem gaussNorm_expansion_eq_at_center_of_isMember (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hn : IsNoetherianRing z) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hξz : ξ ∈ spec z)
    (hnξ : IsNoetherianRing ξ) (hηξ : η.HasCenterOn ξ) (hηz : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f))
    {p : LocalPresentation k K} (hp : IsMember c ξ p) : ∀ f ∈ ξ, gaussNorm η.v (p.τ f) = η.v f := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hok := hC.word_ok c hz hl
  rcases hp with h | ⟨m, hm, hpm⟩
  · subst h
    exact gaussNorm_expansion_eq_at_center_of_mem_word hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hηz hok.2.2.1
  · obtain ⟨p0, hp0l, hp0m⟩ := hok.2.2.2 m hm
    have hp0ξ : p0 ∈ m.presentationsAt ξ := hC.at_gen m hVv hz hξz hp0m
    have h0 := gaussNorm_expansion_eq_at_center_of_mem_word hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hηz hp0l
    obtain ⟨_, cc, hcc, hτ⟩ := hC.at_rep m hVv hξV hp0ξ hpm
    have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
    have hk0 : Preserves p0.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (Or.inr ⟨m, hm, hp0ξ⟩)).1
    have hkp : Preserves p.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (Or.inr ⟨m, hm, hpm⟩)).1
    intro f hf
    apply le_antisymm
    · rw [← h0 f hf]
      exact gaussNorm_le_of_coeffSpan_subset hG hSη hk0 hkp hf (hA.coeffSpan_subst_subset hcc.1 hτ)
    · have hge := apply_constantCoeff_le_gaussNorm hG hSη (hkp f hf)
      rwa [p.id0] at hge
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
