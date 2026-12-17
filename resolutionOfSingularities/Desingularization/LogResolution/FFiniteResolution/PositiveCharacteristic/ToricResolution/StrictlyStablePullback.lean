import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCover
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadiusUnit
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusPresentationRadical
universe u
namespace Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties MvPowerSeries
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStrictlyStable_pullbackIdeal_of_isCube {B C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {ι : Type} [Fintype ι] {v : ι → C.K} {N : ι → ℕ}
    (hc : IsCube B C i v N) {J : IdealSheaf k B.K} (hJ : IsStrictlyStable B.c B.space J) : IsStrictlyStable C.c C.space (pullbackIdeal i B.space J) := by
  classical
  have hStabilityProperties := @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stabilityProperties k _ _
  have hCh := @chainProperties k _ _
  have hK := @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.preservationProperties k _ _
  have hq : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨⟨hI, hG, -⟩, hS⟩ := (hStabilityProperties.sinv B.c B.F.var B.F.inv).1 hJ
  obtain ⟨-, hP⟩ := (@cubePullbackIdeals k _ _) i ι v N B.F hq B.pp
  obtain ⟨hI', -, hG'⟩ := hP J hI
  obtain ⟨σ, hσ⟩ := hc.wt
  have h1 : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G f → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous C.F.G (i f) := by
    rintro f ⟨l, hl⟩
    exact ⟨_, by simpa using hσ l 0 f hl⟩
  have h2 : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous C.F.G (v a) := fun a => by
    have := hσ 0 (Pi.single a 1) 1 B.F.G.one
    rw [map_one, one_mul, Finset.prod_eq_single a (fun c _ hc => by simp [hc]) (by simp)] at this
    exact ⟨_, by simpa using this⟩
  have hst : ∀ m ∈ C.c.M, m.StrictlyStabilizesIdeal C.space (pullbackIdeal i B.space J) := by
    intro m' hm' R' hR' p' hp'
    obtain ⟨m, hm, hr⟩ := exists_mem_left_of_forall₂ hc.lifts hm'
    obtain ⟨p, hp, hind⟩ := (hr R' hR').1 p' hp'
    obtain ⟨R, hR, hd, -, -, hloc, hd2, hpull, -⟩ :=
      (@cubePointCenter k _ _) i ι v N B.space B.F.π hq B.F.var B.F.idl B.pp R' (hc.X_eq ▸ hR')
    rw [hCh.at_dom m B.F.var hR hloc hd2] at hp
    rw [hpull J]
    refine hK.kspan p'.τ (hCh.mapsCoeffsInto_of_isMember C.c C.F.var C.F.inv hR' (Or.inr ⟨m', hm', hp'⟩)).1 ?_
    rintro _ ⟨f, hf, rfl⟩ d
    obtain ⟨⟨hN, -, -, hco⟩, -⟩ := hind
    obtain ⟨_, e⟩ := hco ⟨f, trivial⟩ d
    exact Submodule.subset_span ⟨_, hS m hm R hR p hp f hf _, e.symm⟩
  have hI'' : IsCoherentIdeal C.space (pullbackIdeal i B.space J) := by rw [show C.space = _ from hc.X_eq]; exact hI'
  refine (hStabilityProperties.sinv C.c C.F.var C.F.inv).2 ⟨⟨hI'', ?_, fun m hm R hR p hp f hf d => ?_⟩, hst⟩
  · have := (hG' C.F.G h1 h2).2 hG
    rwa [← hc.X_eq] at this
  · exact (@integralClosureProperties k _ _).span.2.2.1 (Submodule.subset_span (hst m hm R hR p hp f hf d))

theorem isStrictlyStable_pullback_of_isLocalization {C : LocalizedFrame k} {sl : IdealSheaf k C.K} {F' : TorusVarietyWithBoundary k C.K C.j} {c' : PresentationChain F' F'.X}
    (hl : IsLocalization C.F F' C.c c' sl) {J : IdealSheaf k C.K} (hJ : IsStrictlyStable C.c C.space J) : IsStrictlyStable c' F'.X (pullback C.space J) := by
  have hE := ((@chainProperties k _ _).isEquivariant_and_blowup_of_isStable C.c C.F.var C.F.inv ⟨hl.st.1.1, hl.st.1.2.1, hl.st.2⟩).2
  have hO : LiesOver F'.X C.space := fun R hR => by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hl.op.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have H := ((@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stabilityProperties k _ _).pullI C.c C.F.var C.F.inv F'.var (hl.G_eq ▸ F'.inv) hO
    (fun R hR => hE R (hl.op.1 hR))).2 hJ
  refine ⟨H.1, fun R hR p hp => H.2 R hR p ?_⟩
  rcases hp with rfl | ⟨m', hm', hp⟩
  · exact Or.inl (TorusPresentationLifting.eq_of_isTorusPresentation c'.isTor (by rw [hl.G_eq]; exact C.c.isTor))
  · obtain ⟨m, hm, hr⟩ := exists_mem_left_of_forall₂ hl.lifts hm'
    exact Or.inr ⟨m, hm, hr R hR ▸ hp⟩

theorem isStrictlyStable_pullback_jacobianIdeal_of_isLocalization (hJ : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStrictlyStable k) (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (B : LocalizedFrame k)
    (D N₁ : ℕ) (C : LocalizedFrame k) (i : B.K →ₐ[k] C.K) (lam : C.K) (sl : IdealSheaf k C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c' : PresentationChain F' F'.X)
    (hG : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.IsPBasisWithDualDerivations B.K s δ D) (hc : IsCubeOneVariable B C i lam N₁) (_ : C.IsStable sl) (hl : IsLocalization C.F F' C.c c' sl) :
    IsStrictlyStable c' F'.X (pullback C.space (pullbackIdeal i B.space (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.jacobianIdeal δ D))) :=
  isStrictlyStable_pullback_of_isLocalization hl (isStrictlyStable_pullbackIdeal_of_isCube hc (hJ B.K e s δ D hG B.F B.c))
end Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
