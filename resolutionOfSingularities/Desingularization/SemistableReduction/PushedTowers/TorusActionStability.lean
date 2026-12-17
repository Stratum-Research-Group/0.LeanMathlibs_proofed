import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PushedTowers.TorusActionHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace TorusActionHenselization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isTorusAction_of_isometry_of_fixes {L : IntermediateField k Ω} {m N M : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {c : Fin M → Ω}
    {g : Ω ≃ₐ[k] Ω} (i : Fin m) (l : Fin N) (hiso : ∀ z, ‖g z‖ = ‖z‖) (hfix : ∀ i, g (Fin.append a c i) = Fin.append a c i)
    (hL : ∀ f ∈ L, g f = f) (hbv : ∀ i', g (bv i') = if i' = i then bv i' * (1 + a l) else bv i') :
    IsTorusAction (L : Set Ω) (Set.range bv) a g := by
  refine ⟨hiso, fun j => by simpa using hfix (Fin.castAdd M j), hL, ?_⟩
  rintro _ ⟨i', rfl⟩
  rw [hbv i']
  split_ifs
  · exact Or.inr ⟨l, rfl⟩
  · exact Or.inl rfl

theorem isStableInHenselization_of_isTorusAction (hTS : StableAtOfTorusComposite k Ω) (hStabilityCriteria : StabilityCriteriaHold k Ω) [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : LargeField k Ω) {L : IntermediateField k Ω} {m N M : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {c : Fin M → Ω}
    (hN : 0 < N) {F : IntermediateField k Ω} (hF : F = adjoinTuple L bv) (C : MonomialChart (normValuation Ω) F)
    (hGac : IsGaussTuple (normValuation Ω) F.val (Fin.append a c) 1)
    (htor : ∀ i, ∃ (g : Ω ≃ₐ[k] Ω) (l : Fin N), (∀ z, ‖g z‖ = ‖z‖) ∧
      (∀ i, g (Fin.append a c i) = Fin.append a c i) ∧ (∀ f ∈ L, g f = f) ∧
      (∀ i', g (bv i') = if i' = i then bv i' * (1 + a l) else bv i') ∧ StableAt C (Fin.append a c) g) :
    ∀ g, IsTorusAction (L : Set Ω) (Set.range bv) a g → IsStableInHenselization C a g := by
  subst hF
  have hGa := isGaussTuple_of_isGaussTuple_append _ hGac
  have key : ∀ g, IsTorusAction (L : Set Ω) (Set.range bv) a g → (∀ i, g (Fin.append a c i) = Fin.append a c i) →
      StableAt C (Fin.append a c) g → StableAt C a g := by
    intro g hg hfac hst
    have h3 := (hStabilityCriteria (adjoinTuple L bv) C N a g hGa hg.1 hg.2.1).2.2 M c g hN hGac fun f hf =>
      ⟨rfl, rfl, (mem_henselization_of_isTorusAction hGa hg f hf).1, (mem_henselization_of_isTorusAction hGa hg f hf).2⟩
    have h1 := (hStabilityCriteria (adjoinTuple L bv) C (N + M) (Fin.append a c) g hGac hg.1 hfac).1
    exact (hStabilityCriteria (adjoinTuple L bv) C N a g hGa hg.1 hg.2.1).1.1 (h3.1 (h1.2 hst))
  intro g hg
  have hst : StableAt C a g := by
    refine hTS hB L m bv N a C hN hGa (fun i => ?_) g hg (fun f hf => ?_)
    · obtain ⟨g', l, hiso, hfix, hL, hbv, hst'⟩ := htor i
      have hg' := isTorusAction_of_isometry_of_fixes i l hiso hfix hL hbv
      exact ⟨isometricFamilyOfIsTorus hGa g' hg', ⟨l, hL, hbv⟩, key g' hg' hfix hst'⟩
    · rw [← image_henselization_eq_of_isTorusAction hGa hg]; exact ⟨f, hf, rfl⟩
  exact (hStabilityCriteria (adjoinTuple L bv) C N a g hGa hg.1 hg.2.1).1.2 hst

end TorusActionHenselization
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
