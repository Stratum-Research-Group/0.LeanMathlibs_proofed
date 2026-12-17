import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CoeffVectorLift
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions

theorem exists_conjugate_standard {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : HullDynamics.valuationCompatibleFiber k p) (hSep : UniversalSplitting.SeparableIntermediate k p) : StandardFormConjecture k p := by
  intro K Q _ _ _ _ _ η η' n t j hj S S' g hQ hEssFiniteType hSepB hM hg hgη
  obtain ⟨M', a', pw', bm', Φ', vc', base'⟩ := S'
  change M' = S.M at hM
  subst hM
  set b : basisSet n j → S.M := fun m => ⟨t m.1, S.base_mem m⟩ with hbdef
  obtain ⟨-, y, hrel, -⟩ := hSep K n j S.a t S.M S.base_mem hSepB hEssFiniteType S.pow_mem
  set t'' : Fin n → S.M := Sum.elim b y ∘ splittingEquiv n j with ht''def
  have ht'' : IsSeparatingBasis k t'' := exists_separatingBasis_of_isSeparable (Sum.elim b y) (splittingEquiv n j) hrel
  have htb : ∀ m : Fin j, t'' (Fin.castLE hj m) = b ⟨Fin.castLE hj m, m.2⟩ := by
    intro m
    show Sum.elim b y (splittingEquiv n j (Fin.castLE hj m)) = _
    rw [splittingField_base (Fin.castLE hj m) m.2]
    rfl
  obtain ⟨τ, τ₂, hτ, hτ₂, heq, heq₂, hlin, hlin'⟩ := exists_substitution hVC (η.comp S.M.val) (η'.comp S.M.val)
    S.Φ Φ' S.vc vc' g hg (fun h => by simp [hgη]) t'' ht''
  obtain ⟨hτA, σ, hσA, hτσ, hβ⟩ :=
    norm_le_half hj S.Φ Φ' b t'' htb S.base base' g hg τ τ₂ hτ hτ₂ heq heq₂ hlin hlin'
  obtain ⟨-, σ₂, hσ₂A, hτσ₂, -⟩ :=
    norm_le_half hj Φ' S.Φ b t'' htb base' S.base g.symm (equiv_symm g hg) τ₂ τ hτ₂ hτ heq₂
      (fun h => by rw [AlgEquiv.symm_symm]; exact heq h) hlin' hlin
  obtain ⟨Ψ, hΨ, hfib⟩ := (hVC S.M Q n (η.comp S.M.val) S.Φ S.vc).2 j b y hrel S.base
  have hetv : linearPart (fun a => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ (y a))) ≠ 0 := by
    have := hfib.et; simp only [hΨ] at this; exact this
  set ρ : valuationVector n j → MvPowerSeries (valuationVector n j) Q := fun l => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (τ l.1) with hρdef
  set ρ₂ : valuationVector n j → MvPowerSeries (valuationVector n j) Q := fun l => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (τ₂ l.1) with hρ₂def
  have hfibI : ∀ (f : series n Q), IntegralityCondition f → constantCoeff f = 0 →
      IntegralityCondition (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f) ∧ constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f) = 0 := by
    intro f hf h0
    refine ⟨fun I => hf _, ?_⟩
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff (Finsupp.mapDomain Subtype.val (0 : valuationVector n j →₀ ℕ)) f = 0
    rw [Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, h0]
  have hρ : ∀ l, IntegralityCondition (ρ l) ∧ constantCoeff (ρ l) = 0 := fun l => hfibI _ (hτ _).1 (hτ _).2
  have hρ₂ : ∀ l, IntegralityCondition (ρ₂ l) ∧ constantCoeff (ρ₂ l) = 0 := fun l => hfibI _ (hτ₂ _).1 (hτ₂ _).2
  have h1 : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Φ' h) = subst ρ (map (g : Q →+* Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h))) := by
    intro h
    rw [heq, fiber_subst hj τ (fun m => (hτ m).2) σ hσA.2 hτσ, fiber_map]
  have h2 : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h) = subst ρ₂ (map (g.symm : Q →+* Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Φ' h))) := by
    intro h
    rw [heq₂, fiber_subst hj τ₂ (fun m => (hτ₂ m).2) σ₂ hσ₂A.2 hτσ₂, fiber_map]
  have hc := comp_eq_X g.symm (fun a => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ (y a))) hetv ρ₂ ρ (fun l => (hρ₂ l).2)
    (fun l => (hρ l).2) (fun a => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Φ' (y a))) (fun a => h2 _)
    (fun a => by rw [AlgEquiv.symm_symm]; exact h1 _)
  have hinv := eq_symm_of_comp_eq_id g ρ ρ₂ (fun l => (hρ l).2) (fun l => (hρ₂ l).2) hc
  have hΦ : ∀ (h : S.M) (h' : S.M), (h' : K) = h → Φ' h' = subst τ (map (g : Q →+* Q) (S.Φ h)) := by
    intro h h' e
    have : h' = h := Subtype.ext e
    subst this
    exact heq h'
  refine ⟨τ, σ, hτA, hσA, hτσ, hΦ, fun hJ => ideal_transport S.Φ Φ' g hg ρ ρ₂ hρ hρ₂ h1 hinv hJ, ?_⟩
  exact conj_related hQ hj S ⟨S.M, a', pw', bm', Φ', vc', base'⟩ rfl g hg hτA hσA hτσ hΦ (fun m => hβ m)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
