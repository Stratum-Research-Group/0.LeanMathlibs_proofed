import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.BaseSubstitution
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations.NormDetectingFibers Desingularization.FiniteGeneration.SubstitutionOrder

theorem stateConjugateTriangular_of_tangentSystemIsFiberSystem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) : StateConjugateTriangular k p := by
  intro K Q _ _ _ _ _ η η' n t j hj S S' g hQ hEssFiniteType hSepB hM hg hgη hsm
  obtain ⟨M', a', pw', bm', Φ', vc', base'⟩ := S'
  change M' = S.M at hM
  have hsmM : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp S.M.val)) := by
    have hsub : Set.range (η.comp S.M.val) ⊆ Set.range η := by rintro _ ⟨h, rfl⟩; exact ⟨h, rfl⟩
    exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt hsm.1, hsm.2⟩
  have hsmM' : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η'.comp S.M.val)) := by
    have hsub : Set.range (η'.comp S.M.val) ⊆ (⇑g) '' Set.range η := by
      rintro _ ⟨h, rfl⟩; exact ⟨η h, ⟨h, rfl⟩, hgη h⟩
    exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt hsm.1), hsm.2⟩
  subst hM
  set b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → S.M := fun m => ⟨t m.1, S.base_mem m⟩ with hbdef
  obtain ⟨-, y, hrel, -⟩ := hSep K n j S.a t S.M S.base_mem hSepB S.pow_mem
  set t'' : Fin n → S.M := Sum.elim b y ∘ finEquivBaseSumVertical n j with ht''def
  have ht'' : IsSeparatingBasis k t'' := isSeparatingBasis_comp_of_isRelativePBasis (p := p) (Sum.elim b y) (finEquivBaseSumVertical n j) hrel
  have htb : ∀ m : Fin j, t'' (Fin.castLE hj m) = b ⟨Fin.castLE hj m, m.2⟩ := by
    intro m
    show Sum.elim b y (finEquivBaseSumVertical n j (Fin.castLE hj m)) = _
    rw [finEquivBaseSumVertical_of_lt (Fin.castLE hj m) m.2]
    rfl
  obtain ⟨τ, τ₂, hτ, hτ₂, heq, heq₂, hlin, hlin'⟩ := exists_subst_map_eq_both_ways hVC (η.comp S.M.val) (η'.comp S.M.val)
    S.Φ Φ' S.vc vc' g hg (fun h => by simp [hgη]) t'' ht'' hsmM hsmM'
  obtain ⟨hτA, σ, hσA, hτσ, hβ⟩ :=
    isAutFixingOrigin_and_exists_base_subst_map hj S.Φ Φ' b t'' htb S.base base' g hg τ τ₂ hτ hτ₂ heq heq₂ hlin hlin'
  obtain ⟨-, σ₂, hσ₂A, hτσ₂, -⟩ :=
    isAutFixingOrigin_and_exists_base_subst_map hj Φ' S.Φ b t'' htb base' S.base g.symm (isIsometric_symm g hg) τ₂ τ hτ₂ hτ heq₂
      (fun h => by rw [AlgEquiv.symm_symm]; exact heq h) hlin' hlin
  obtain ⟨Ψ, hΨ, hfib⟩ := (hVC S.M Q n (η.comp S.M.val) S.Φ S.vc hsmM).2 j b y hrel S.base
  have hetv : jacobianAtOrigin (fun a => restrictToFiber (j := j) (S.Φ (y a))) ≠ 0 := by
    have := hfib.et; simp only [hΨ] at this; exact this
  set ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q := fun l => restrictToFiber (j := j) (τ l.1) with hρdef
  set ρ₂ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q := fun l => restrictToFiber (j := j) (τ₂ l.1) with hρ₂def
  have hfibI : ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q), CoeffNormLeOne f → constantCoeff f = 0 →
      CoeffNormLeOne (restrictToFiber (j := j) f) ∧ constantCoeff (restrictToFiber (j := j) f) = 0 := by
    intro f hf h0
    refine ⟨fun I => hf _, ?_⟩
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff (Finsupp.mapDomain Subtype.val (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ)) f = 0
    rw [Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, h0]
  have hρ : ∀ l, CoeffNormLeOne (ρ l) ∧ constantCoeff (ρ l) = 0 := fun l => hfibI _ (hτ _).1 (hτ _).2
  have hρ₂ : ∀ l, CoeffNormLeOne (ρ₂ l) ∧ constantCoeff (ρ₂ l) = 0 := fun l => hfibI _ (hτ₂ _).1 (hτ₂ _).2
  have h1 : ∀ h, restrictToFiber (j := j) (Φ' h) = subst ρ (map (g : Q →+* Q) (restrictToFiber (j := j) (S.Φ h))) := by
    intro h
    rw [heq, restrictToFiber_subst hj τ (fun m => (hτ m).2) σ hσA.2 hτσ, restrictToFiber_map]
  have h2 : ∀ h, restrictToFiber (j := j) (S.Φ h) = subst ρ₂ (map (g.symm : Q →+* Q) (restrictToFiber (j := j) (Φ' h))) := by
    intro h
    rw [heq₂, restrictToFiber_subst hj τ₂ (fun m => (hτ₂ m).2) σ₂ hσ₂A.2 hτσ₂, restrictToFiber_map]
  have hc := subst_map_comp_eq_X g.symm (fun a => restrictToFiber (j := j) (S.Φ (y a))) hetv ρ₂ ρ (fun l => (hρ₂ l).2)
    (fun l => (hρ l).2) (fun a => restrictToFiber (j := j) (Φ' (y a))) (fun a => h2 _)
    (fun a => by rw [AlgEquiv.symm_symm]; exact h1 _)
  have hinv := subst_map_symm_subst_map_eq_self g ρ ρ₂ (fun l => (hρ l).2) (fun l => (hρ₂ l).2) hc
  have hΦ : ∀ (h : S.M) (h' : S.M), (h' : K) = h → Φ' h' = subst τ (map (g : Q →+* Q) (S.Φ h)) := by
    intro h h' e
    have : h' = h := Subtype.ext e
    subst this
    exact heq h'
  refine ⟨τ, σ, hτA, hσA, hτσ, hΦ, fun hJ => hasNormDetectingFibers_of_subst_map S.Φ Φ' g hg ρ ρ₂ hρ hρ₂ h1 hinv hJ, ?_⟩
  exact quotientRel_iff_of_subst_map hQ hj S ⟨S.M, a', pw', bm', Φ', vc', base'⟩ rfl g hg hτA hσA hτσ hΦ (fun m => hβ m)

end Desingularization.LogResolution.DeckTransformations
