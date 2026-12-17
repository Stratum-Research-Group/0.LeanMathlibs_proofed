import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isAdmissibleIdeal_pullbackIdeal_of_isCube (L : CommutativeAlgebraHypotheses k) (h1 : CubeProperties k) (hQ : BallFamilies.CubePullbackIdeals k) :
    ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
      ∀ J, A.F.IsAdmissibleIdeal A.space J → B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space J) := by
  intro A B i ι _ v N hc J hJ
  classical
  have hπA := (L.model.self A.F).2.1
  have hπB := (L.model.self B.F).2.1
  have cA : IsCosupportedIn A.space J A.F.π := fun R hR => by
    have h := hJ.2.2 R hR
    rwa [L.idls.pull_self A.F.var hπA hR] at h
  obtain ⟨-, -, -, -, h5, -⟩ := h1 A B i ι v N hc
  obtain ⟨hI, hC⟩ := h5 J hJ.1 cA
  refine ⟨hI, ?_, fun R hR => by rw [L.idls.pull_self B.F.var hπB hR]; exact hC R hR⟩
  obtain ⟨σ, hw⟩ := hc.wt
  have hv : BallFamilies.IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hi : ∀ f, BirationalSubalgebras.IsHomogeneous A.F.G f → BirationalSubalgebras.IsHomogeneous B.F.G (i f) := fun f ⟨l, hf⟩ =>
    ⟨fun b => Sum.elim l 0 (σ b), by have h := hw l 0 f hf; simpa using h⟩
  have hva : ∀ a, BirationalSubalgebras.IsHomogeneous B.F.G (v a) := fun a => by
    have h := hw 0 (Pi.single a 1) 1 A.F.G.one
    have e : ∏ b, v b ^ (Pi.single a (1 : ℤ) : ι → ℤ) b = v a := by
      rw [Fintype.prod_eq_single a (fun b hb => by rw [Pi.single_eq_of_ne hb, zpow_zero])]
      simp
    rw [map_one, one_mul, e] at h
    exact ⟨_, h⟩
  have hfin := (((hQ i ι v N A.F hv A.pp).2 J hJ.1).2.2 B.F.G hi hva).2 hJ.2.1
  show B.F.G.IsHomogeneousIdeal B.F.X (pullbackIdeal i A.F.X J)
  rw [hc.X_eq]
  exact hfin
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
