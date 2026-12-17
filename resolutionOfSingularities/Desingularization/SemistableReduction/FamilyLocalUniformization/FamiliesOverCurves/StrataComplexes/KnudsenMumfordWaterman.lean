import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.SimultaneousSemistableReductionDefs
import Desingularization.SemistableReduction.LevelModels.RationalCones.ConeComplexIndexing
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def IsCompatibleUnimodularTriangulationFamily {ι : Type*} (r : ι → ℕ) (Vc : (j : ι) → Finset (Fin (r j) → ℤ)) (ℓ : (j : ι) → (Fin (r j) → ℤ) →+ ℤ)
    (le : ι → ι → Prop) (gm : (j' j : ι) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)) (c : ℕ)
    (T : (j : ι) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : ι) → (Fin (r j) → ℤ) → ℤ) : Prop :=
  1 ≤ c ∧
  (∀ j, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsUnimodularTriangulation (Vc j) (ℓ j) c (T j)) ∧
  (∀ j, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlyConcaveOn (T j) (ω j)) ∧
  (∀ j i, le j i → ∀ s ∈ T j, s.image (gm j i) ∈ T i) ∧
  (∀ j i, le j i → ∀ t ∈ T i, (∀ v ∈ t, Desingularization.SemistableReduction.KnudsenMumfordWaterman.toRatVec v ∈ Desingularization.SemistableReduction.KnudsenMumfordWaterman.rationalCone ((Vc j).image (gm j i))) →
    ∃ s ∈ T j, s.image (gm j i) = t) ∧
  (∀ j i, le j i → ∀ s ∈ T j, ∀ v ∈ s, ω i (gm j i v) = ω j v) ∧
  (∀ j, ∀ s ∈ T j, (∀ t ∈ T j, s ⊆ t → t = s) → ∀ v ∈ Vc j, ∃ a : ℤ, a ≠ 0 ∧ a • v ∈ Submodule.span ℤ (s : Set (Fin (r j) → ℤ)))

theorem IsCompatibleUnimodularTriangulationFamily.of_comp_equiv {ι κ : Type*} (e : κ ≃ ι) {r : ι → ℕ} {Vc : (j : ι) → Finset (Fin (r j) → ℤ)}
    {ℓ : (j : ι) → (Fin (r j) → ℤ) →+ ℤ} {le : ι → ι → Prop} {gm : (j' j : ι) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)} {c : ℕ}
    {T' : (x : κ) → Finset (Finset (Fin (r (e x)) → ℤ))} {ω' : (x : κ) → (Fin (r (e x)) → ℤ) → ℤ}
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsCompatibleUnimodularTriangulationFamily (fun x => r (e x)) (fun x => Vc (e x)) (fun x => ℓ (e x)) (fun y x => le (e y) (e x))
      (fun y x => gm (e y) (e x)) c T' ω') :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsCompatibleUnimodularTriangulationFamily r Vc ℓ le gm c (Equiv.piCongrLeft (fun j => Finset (Finset (Fin (r j) → ℤ))) e T')
      (Equiv.piCongrLeft (fun j => (Fin (r j) → ℤ) → ℤ) e ω') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hT : ∀ x, Equiv.piCongrLeft (fun j => Finset (Finset (Fin (r j) → ℤ))) e T' (e x) = T' x :=
    fun x => Equiv.piCongrLeft_apply_apply (fun j => Finset (Finset (Fin (r j) → ℤ))) e T' x
  have hω : ∀ x, Equiv.piCongrLeft (fun j => (Fin (r j) → ℤ) → ℤ) e ω' (e x) = ω' x :=
    fun x => Equiv.piCongrLeft_apply_apply (fun j => (Fin (r j) → ℤ) → ℤ) e ω' x
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; obtain ⟨x, rfl⟩ := e.surjective j; rw [hT]; exact h2 x
  · intro j; obtain ⟨x, rfl⟩ := e.surjective j; rw [hT, hω]; exact h3 x
  · intro j i; obtain ⟨x, rfl⟩ := e.surjective j; obtain ⟨y, rfl⟩ := e.surjective i; rw [hT, hT]; exact h4 x y
  · intro j i; obtain ⟨x, rfl⟩ := e.surjective j; obtain ⟨y, rfl⟩ := e.surjective i; rw [hT, hT]; exact h5 x y
  · intro j i; obtain ⟨x, rfl⟩ := e.surjective j; obtain ⟨y, rfl⟩ := e.surjective i; rw [hT, hω, hω]; exact h6 x y
  · intro j; obtain ⟨x, rfl⟩ := e.surjective j; rw [hT]; exact h7 x

theorem IsCompatibleUnimodularTriangulationFamily.of_sigma {A : Type*} [DecidableEq A] {κ : A → Type*} {r : (a : A) → κ a → ℕ}
    {Vc : (a : A) → (j : κ a) → Finset (Fin (r a j) → ℤ)} {ℓ : (a : A) → (j : κ a) → (Fin (r a j) → ℤ) →+ ℤ}
    {le : (a : A) → κ a → κ a → Prop} {gm : (a : A) → (j' j : κ a) → (Fin (r a j') → ℤ) →+ (Fin (r a j) → ℤ)} {c : ℕ}
    {T : (b : Σ a, κ a) → Finset (Finset (Fin (Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r b) → ℤ))} {ω : (b : Σ a, κ a) → (Fin (Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r b) → ℤ) → ℤ}
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsCompatibleUnimodularTriangulationFamily (Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r) (fun b => Vc b.1 b.2) (fun b => ℓ b.1 b.2) (Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE le) (Desingularization.SemistableReduction.LevelSubrings.sigmaFaceMap gm) c T ω) (a : A) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsCompatibleUnimodularTriangulationFamily (r a) (Vc a) (ℓ a) (le a) (gm a) c (fun j => T ⟨a, j⟩) (fun j => ω ⟨a, j⟩) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, fun j => h2 ⟨a, j⟩, fun j => h3 ⟨a, j⟩, ?_, ?_, ?_, fun j => h7 ⟨a, j⟩⟩
  · intro j i hl
    have := h4 ⟨a, j⟩ ⟨a, i⟩ ((Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE_mk a j i).2 hl)
    rw [Desingularization.SemistableReduction.LevelSubrings.sigmaFaceMap_mk] at this; exact this
  · intro j i hl
    have := h5 ⟨a, j⟩ ⟨a, i⟩ ((Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE_mk a j i).2 hl)
    rw [Desingularization.SemistableReduction.LevelSubrings.sigmaFaceMap_mk] at this; exact this
  · intro j i hl
    have := h6 ⟨a, j⟩ ⟨a, i⟩ ((Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE_mk a j i).2 hl)
    rw [Desingularization.SemistableReduction.LevelSubrings.sigmaFaceMap_mk] at this; exact this

theorem knudsenMumfordWatermanFiniteFamily : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.KnudsenMumfordWatermanFiniteFamily.{u} := by
  intro hK A _ n r Vc ℓ le gm hCC
  classical
  have := Fintype.ofFinite A
  let E : (Σ a, Fin (n a)) ≃ Fin (Fintype.card (Σ a, Fin (n a))) := Fintype.equivFin _
  have hS := (Desingularization.SemistableReduction.LevelSubrings.IsConeComplexIndexed.sigma (r := r) (V := Vc) (ℓ := ℓ) (le := le) (g := gm) hCC).comap E.symm
  obtain ⟨c, T', ω', hO⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isUnimodularConcaveTriangulation hK _ _ _ _ _ _ hS
  have hU := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsCompatibleUnimodularTriangulationFamily.of_comp_equiv E.symm (r := Desingularization.SemistableReduction.LevelSubrings.sigmaHeight r) (Vc := fun b => Vc b.1 b.2) (ℓ := fun b => ℓ b.1 b.2) (le := Desingularization.SemistableReduction.LevelSubrings.sigmaFaceLE le) (gm := Desingularization.SemistableReduction.LevelSubrings.sigmaFaceMap gm) hO
  exact ⟨c, hO.1, fun a => ⟨_, _, hU.of_sigma a⟩⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
