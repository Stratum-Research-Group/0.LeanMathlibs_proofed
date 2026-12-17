import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RenamedCharacters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def baseTorusEmbedding (A B : LocalizedFrame vk) {ι : Type} (hA : A.c.tor.N = A.j) (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι) :
    Fin A.c.tor.N ↪ Fin B.c.tor.N :=
  ⟨fun a => Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA a))), by
    intro a b h
    simpa using h⟩

lemma baseTorusEmbedding_apply (A B : LocalizedFrame vk) {ι : Type} (hA : A.c.tor.N = A.j) (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι)
    (a : Fin A.c.tor.N) : baseTorusEmbedding A B hA hB σ a = Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA a))) := rfl

def cubeWeight {B : LocalizedFrame vk} {ι : Type} {jA : ℕ} (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin jA ⊕ ι) (l : Fin jA → ℤ) (e : ι → ℤ) :
    Fin B.c.tor.N → ℤ := fun b => Sum.elim l e (σ (Fin.cast hB b))

open Classical in
theorem exists_expansion_map_rename_of_isCube (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ)
    (hc : IsCube A B i v N) : ∃ (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι) (e : Fin A.c.tor.N ↪ Fin B.c.tor.N),
      (∀ f, B.c.tor.τ (i f) = map i.toRingHom (rename e (A.c.tor.τ f))) ∧
      (∀ a, v a ∈ B.F.G.pc (fun b => Sum.elim 0 (Pi.single a 1) (σ b))) ∧
      (∀ l, ∀ g ∈ B.F.G.pc l, B.c.tor.τ g = C g * character B.K (fun b => l (Fin.cast hB b))) := by
  classical
  obtain ⟨hA, τA⟩ := expansion_eq_C_mul_character_of_isTorusPresentation A.c.isTor
  obtain ⟨hB, τB⟩ := expansion_eq_C_mul_character_of_isTorusPresentation B.c.isTor
  obtain ⟨σ, hw⟩ := hc.wt
  refine ⟨hB, σ, baseTorusEmbedding A B hA hB σ, ?_, ?_, τB⟩
  · let ψ : A.K →ₐ[k] MvPowerSeries (Fin B.c.tor.N) B.K :=
      { toRingHom := (MvPowerSeries.map i.toRingHom).comp ((rename (baseTorusEmbedding A B hA hB σ)).toRingHom.comp
          A.c.tor.τ.toRingHom)
        commutes' := fun c => by
          simp [MvPowerSeries.algebraMap_apply] }
    have hφψ : (B.c.tor.τ.comp i) = ψ := by
      refine algHom_ext_torusGrading A.F.G _ ψ (fun l f hf => ?_)
      have hif : i f ∈ B.F.G.pc (fun b => Sum.elim l 0 (σ b)) := by
        have := hw l 0 f hf
        simpa using this
      change B.c.tor.τ (i f) = map i.toRingHom (rename (baseTorusEmbedding A B hA hB σ) (A.c.tor.τ f))
      rw [τB _ _ hif, τA _ _ hf, map_mul, map_mul, rename_C, map_C,
        map_rename_character i.toRingHom (baseTorusEmbedding A B hA hB σ) _ (cubeWeight hB σ l 0)]
      · rfl
      · intro a; simp [cubeWeight, baseTorusEmbedding_apply]
      · intro b hb
        simp only [cubeWeight]
        rcases h : σ (Fin.cast hB b) with a' | a'
        · exfalso; apply hb
          refine ⟨Fin.cast hA.symm a', ?_⟩
          rw [baseTorusEmbedding_apply, Fin.cast_cast, Fin.cast_eq_self, ← h, Equiv.symm_apply_apply, Fin.cast_cast,
            Fin.cast_eq_self]
        · simp
    intro f
    exact congrArg (fun φ : A.K →ₐ[k] MvPowerSeries (Fin B.c.tor.N) B.K => φ f) hφψ
  · intro a
    have := hw 0 (Pi.single a 1) 1 A.F.G.one
    rw [map_one, one_mul, Fintype.prod_eq_single a (fun b hb => by simp [hb])] at this
    simpa using this

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
