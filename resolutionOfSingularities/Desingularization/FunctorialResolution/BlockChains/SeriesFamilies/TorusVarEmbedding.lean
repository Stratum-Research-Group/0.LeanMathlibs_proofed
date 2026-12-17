import Desingularization.SemistableReduction.SeriesFamilies.TorusVarEmbedding
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations
universe u

variable {k : Type u} [Field k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ι : Type} (hA : A.c.tor.N = A.j) (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι) :
    Fin A.c.tor.N ↪ Fin B.c.tor.N :=
  ⟨fun a => Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA a))), by
    intro a b h
    simpa using h⟩

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding_apply (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ι : Type} (hA : A.c.tor.N = A.j) (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι)
    (a : Fin A.c.tor.N) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding A B hA hB σ a = Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA a))) := rfl

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.cubeWeight {B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} {jA : ℕ} (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin jA ⊕ ι) (l : Fin jA → ℤ) (e : ι → ℤ) :
    Fin B.c.tor.N → ℤ := fun b => Sum.elim l e (σ (Fin.cast hB b))

open Classical in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.exists_embedding_expand_map_rename (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ)
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) : ∃ (hB : B.c.tor.N = B.j) (σ : Fin B.j ≃ Fin A.j ⊕ ι) (e : Fin A.c.tor.N ↪ Fin B.c.tor.N),
      (∀ f, B.c.tor.τ (i f) = map i.toRingHom (rename e (A.c.tor.τ f))) ∧
      (∀ a, v a ∈ B.F.G.pc (fun b => Sum.elim 0 (Pi.single a 1) (σ b))) ∧
      (∀ l, ∀ g ∈ B.F.G.pc l, B.c.tor.τ g = C g * character B.K (fun b => l (Fin.cast hB b))) := by
  classical
  obtain ⟨hA, τA⟩ := exists_expand_eq_of_isTorusPresentation A.c.isTor
  obtain ⟨hB, τB⟩ := exists_expand_eq_of_isTorusPresentation B.c.isTor
  obtain ⟨σ, hw⟩ := hc.wt
  refine ⟨hB, σ, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding A B hA hB σ, ?_, ?_, τB⟩
  · let ψ : A.K →ₐ[k] MvPowerSeries (Fin B.c.tor.N) B.K :=
      { toRingHom := (MvPowerSeries.map i.toRingHom).comp ((rename (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding A B hA hB σ)).toRingHom.comp
          A.c.tor.τ.toRingHom)
        commutes' := fun c => by
          simp [MvPowerSeries.algebraMap_apply] }
    have hφψ : (B.c.tor.τ.comp i) = ψ := by
      refine algHom_ext_of_homogeneous A.F.G _ ψ (fun l f hf => ?_)
      have hif : i f ∈ B.F.G.pc (fun b => Sum.elim l 0 (σ b)) := by
        have := hw l 0 f hf
        simpa using this
      change B.c.tor.τ (i f) = map i.toRingHom (rename (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding A B hA hB σ) (A.c.tor.τ f))
      rw [τB _ _ hif, τA _ _ hf, map_mul, map_mul, rename_C, map_C,
        map_rename_character i.toRingHom (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding A B hA hB σ) _ (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.cubeWeight hB σ l 0)]
      · rfl
      · intro a; simp [_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.cubeWeight, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding_apply]
      · intro b hb
        simp only [_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.cubeWeight]
        rcases h : σ (Fin.cast hB b) with a' | a'
        · exfalso; apply hb
          refine ⟨Fin.cast hA.symm a', ?_⟩
          rw [_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.torusVarEmbedding_apply, Fin.cast_cast, Fin.cast_eq_self, ← h, Equiv.symm_apply_apply, Fin.cast_cast,
            Fin.cast_eq_self]
        · simp
    intro f
    exact congrArg (fun φ : A.K →ₐ[k] MvPowerSeries (Fin B.c.tor.N) B.K => φ f) hφψ
  · intro a
    have := hw 0 (Pi.single a 1) 1 A.F.G.one
    rw [map_one, one_mul, Fintype.prod_eq_single a (fun b hb => by simp [hb])] at this
    simpa using this

end Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
