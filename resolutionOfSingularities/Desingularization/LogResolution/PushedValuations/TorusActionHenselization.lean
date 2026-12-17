import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PushedValuations.TorusFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace TorusFamily
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isTorusAction_of_mul_one_add {L : IntermediateField k Ω} {m N M : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {c : Fin M → Ω}
    {g : Ω ≃ₐ[k] Ω} (i : Fin m) (l : Fin N) (hiso : ∀ z, ‖g z‖ = ‖z‖) (hfix : ∀ i, g (Fin.append a c i) = Fin.append a c i)
    (hL : ∀ f ∈ L, g f = f) (hbv : ∀ i', g (bv i') = if i' = i then bv i' * (1 + a l) else bv i') :
    IsTorusAction (L : Set Ω) (Set.range bv) a g := by
  refine ⟨hiso, fun i => by simpa using hfix (Fin.castAdd M i), hL, ?_⟩
  rintro _ ⟨i', rfl⟩
  rw [hbv i']
  split_ifs
  · exact Or.inr ⟨l, rfl⟩
  · exact Or.inl rfl

theorem mapsCenterToHenselization_of_isTorusAction (hTS : TorusStability k Ω) (hStabilityCriteria : StabilityProperties k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : IsLargeHahnField k Ω) {L : IntermediateField k Ω} {m N M : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {c : Fin M → Ω}
    (hN : 0 < N) {F : IntermediateField k Ω} (hF : F = adjoinTuple L bv) (C : ValuationChart (normValuation Ω) F) (hCG : C.IsCenterOfFiniteType κg) (hGrS : IsSmallFiniteTypeOverGround κg L)
    (hGac : IsGaussTuple (normValuation Ω) F.val (Fin.append a c) 1)
    (htor : ∀ i, ∃ (g : Ω ≃ₐ[k] Ω) (l : Fin N), (∀ z, ‖g z‖ = ‖z‖) ∧
      (∀ i, g (Fin.append a c i) = Fin.append a c i) ∧ (∀ f ∈ L, g f = f) ∧
      (∀ i', g (bv i') = if i' = i then bv i' * (1 + a l) else bv i') ∧ IsStableAt κg C (Fin.append a c) g) :
    ∀ g, IsTorusAction (L : Set Ω) (Set.range bv) a g → MapsCenterToHenselization κg C a g := by
  subst hF
  have hGa := isGaussTuple_of_isGaussTuple_append _ hGac
  have hκL : ∀ c ∈ κg, c ∈ L := hGrS.mem_of_mem_ground
  have key : ∀ g, IsTorusAction (L : Set Ω) (Set.range bv) a g → (∀ i, g (Fin.append a c i) = Fin.append a c i) →
      IsStableAt κg C (Fin.append a c) g → IsStableAt κg C a g := by
    intro g hg hfac hst
    have hl := exists_norm_sub_le_lt_one_of_isTorusAction hg hκL
    have h3 := (hStabilityCriteria κg (adjoinTuple L bv) C hCG N a g hGa hg.1 hg.2.1 hl).2.2 M c g hN hGac fun f hf =>
      ⟨rfl, rfl, (mem_henselizationOver_of_isTorusAction hGa hg f hf).1, (mem_henselizationOver_of_isTorusAction hGa hg f hf).2⟩
    have h1 := (hStabilityCriteria κg (adjoinTuple L bv) C hCG (N + M) (Fin.append a c) g hGac hg.1 hfac hl).1
    exact (hStabilityCriteria κg (adjoinTuple L bv) C hCG N a g hGa hg.1 hg.2.1 hl).1.1 (h3.1 (h1.2 hst))
  intro g hg
  have hst : IsStableAt κg C a g := by
    refine hTS κg hB L m bv N a C hCG hGrS hN hGa (fun i => ?_) g hg (fun f hf => ?_)
    · obtain ⟨g', l, hiso, hfix, hL, hbv, hst'⟩ := htor i
      have hg' := isTorusAction_of_mul_one_add i l hiso hfix hL hbv
      exact ⟨torusFamily hGa g' hg' hκL, ⟨l, hL, hbv⟩, key g' hg' hfix hst'⟩
    · rw [← image_henselizationOver_eq_of_isTorusAction hGa hg hκL]; exact ⟨f, hf, rfl⟩
  exact (hStabilityCriteria κg (adjoinTuple L bv) C hCG N a g hGa hg.1 hg.2.1 (exists_norm_sub_le_lt_one_of_isTorusAction hg hκL)).1.2 hst

end TorusFamily
end Desingularization.LogResolution.PushedBall.PushedRefinement
