import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TiltFrameDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def SameReductionOn (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (A : Subalgebra kb K)
    (ζ ζ' : TiltPoint Vp kb K) : Prop :=
  ∃ (h : ∀ f ∈ A, f ∈ ζ.R) (h' : ∀ f ∈ A, f ∈ ζ'.R), ∀ f (hf : f ∈ A),
    ζ.seminorm f ≤ 1 ∧ ζ'.seminorm f ≤ 1 ∧ (fractionFieldNorm Vp (ζ.η ⟨f, h f hf⟩ - ζ'.η ⟨f, h' f hf⟩) : ℝ) < 1

structure PointCorrespondence (PV PY : Type u) where
  lies : PY → PV → Prop
  tball : PV → PV → Prop
  om : PV → PV → Prop
  omY : PY → PY → Prop
  torY : PY → PY → Prop
  fwd : ∀ z z' P P', lies z P → omY z z' → lies z' P' →
    Relation.ReflTransGen (fun Q Q' => tball Q Q' ∨ om Q Q') P P'
  conv_ball : ∀ P P', tball P P' → ∃ z z', lies z P ∧ lies z' P' ∧ omY z z'
  conv_om : ∀ P P', om P P' → ∃ z z', lies z P ∧ lies z' P' ∧
    Relation.ReflTransGen (fun y y' => omY y y' ∨ torY y y') z z'
  same_under : ∀ z P P', lies z P → lies z P' → tball P P'
  ex_under : ∀ z, ∃ P, lies z P
  ex_over : ∀ P, ∃ z, lies z P

def LinearTiltPointOverTube (Vp : PerfectCompleteValuation p O) {kb : Type u} [Field kb] [Algebra kb O] (A : Desingularization.LogResolution.FrameTowers.LocalizedFrame kb) : Type u :=
  {ζ : TiltPoint Vp kb A.K // ζ.IsLinearOverBase ∧
    ∃ w ∈ A.F.tube {R | R ∈ A.F.X ∧ (1 : A.K) ∉ Desingularization.LogRegularModels.pullback A.F.X A.F.π R}, LiesOverSeminorm ζ w}

structure TiltFrameProductStructure {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    (TD : TiltWithProductCharts Vp Λ kb red KV j FV) (A : Desingularization.LogResolution.FrameTowers.LocalizedFrame kb) (D : MixedChartAtlas A.F) (ib : TD.Kb →ₐ[kb] A.K) where
  N1 : ℕ
  β : Fin N1 → A.K
  indep : AlgebraicIndependent ib.fieldRange β
  gen : IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤
  doubleChart : D.ι → FormallyEtaleDoubleChart (p := p) Λ TD.Kh kb TD.Kb
  doubleChart_mem : ∀ i, doubleChart i ∈ TD.T.ch
  hh : D.ι → A.K
  A_eq : ∀ i, D.A i = prodChart ib β (doubleChart i).Rb (hh i)
  hh_pol : ∀ i, ∃ P : MvPolynomial (Fin N1) TD.Kb, (∀ d, P.coeff d ∈ (doubleChart i).Rb) ∧
    MvPolynomial.aeval β (MvPolynomial.map ib.toRingHom P) = hh i ∧
    ∃ c ∈ (doubleChart i).Rb, MvPolynomial.constantCoeff P = 1 + ((doubleChart i).πRb : TD.Kb) * c
  cover : ∀ R ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback TD.T.Fb.X TD.T.Fb.π R → ∃ i, R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (doubleChart i).Rb
  graded : ∀ i, A.F.G.IsInvariant (D.A i) ∧ IsGradedDoubleChart TD.T.toTiltPairWithChartBasis (doubleChart i)
  r_eq : D.r = TD.r
  X_eq : ∀ a, D.X a = ib (TD.Xb (Fin.cast r_eq a))
  T_eq : ∃ γ : Fin TD.r → ℕ, (∀ a, TD.α a = D.r₀ * γ a) ∧ D.T = ib (∏ a, TD.Xb a ^ γ a)
  π_eq : ∀ R' ∈ A.F.X, A.F.π R' = Desingularization.LogRegularModels.spanIn R' (ib '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback TD.T.Fb.X TD.T.Fb.π (R'.comap ib))
  j_eq : A.j = j + TD.r
  G_eq : ∀ (l : Fin (j + TD.r) → ℤ) (f : TD.Kb), f ∈ TD.T.Fb.G.pc l →
    ib f ∈ A.F.G.pc (fun b => l (Fin.cast j_eq b))
  β_wt : ∀ b, ∃ l, β b ∈ A.F.G.pc l
  ω_eq : ∀ i (e : Fin D.E), (D.CB i).ω (Fin.cast ((D.dimN i).2.2.2).symm e) =
    (D.CA i).ω (Fin.cast ((D.dimN i).2.2.1).symm e)
  coord : ∀ i, ∃ (eφ : ℕ) (hE : D.E = eφ + N1) (σ : Fin D.r ⊕ Fin D.M ⊕ Fin eφ ≃ Fin (doubleChart i).n)
    (xb : Fin (doubleChart i).n → (doubleChart i).Rb) (G : Matrix (Fin N1) (Fin N1) (doubleChart i).Rb),
    (∀ l, (doubleChart i).ιb (xb l) = Ideal.Quotient.mk _ ((doubleChart i).C.coord l)) ∧
    (∀ a, ib (xb (σ (Sum.inl a)) : TD.Kb) = D.X a) ∧
    (∀ m, ib (xb (σ (Sum.inr (Sum.inl m))) : TD.Kb) = (D.CA i).θ (Fin.cast ((D.dimN i).1).symm m)) ∧
    (∀ e, ib (xb (σ (Sum.inr (Sum.inr e))) : TD.Kb) =
      (D.CA i).ω (Fin.cast ((D.dimN i).2.2.1).symm (Fin.cast hE.symm (Fin.castAdd N1 e)))) ∧
    IsUnit G.det ∧
    ∀ b, (D.CA i).ω (Fin.cast ((D.dimN i).2.2.1).symm (Fin.cast hE.symm (Fin.natAdd eφ b))) =
      ∑ b', ib (G b b' : TD.Kb) * β b'

structure TiltFrameWithDictionary (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (red : Λ →+* kb) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
    (V : PointSpace Λ KV) (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : MoveRelation Vp Λ KV) where
  FV : EquivariantBoundaryVariety Λ KV j
  FV_X : FV.X = V
  FV_G : FV.G = F.G
  FV_π : FV.π = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π
  FV_p : FV.p = F.p
  tiltData : TiltWithProductCharts Vp Λ kb red KV j FV
  A : Desingularization.LogResolution.FrameTowers.LocalizedFrame kb
  D : MixedChartAtlas A.F
  tor_eq : A.c.tor = D.tor
  r₀_eq : D.r₀ = r₀
  chain : ∃ mA mB : Desingularization.LogResolution.BallPresentations.PresentationFamily A.F.X, A.c.M = [mA, mB] ∧
    (∀ R, ∀ q ∈ mA.presentationsAt R, ∃ i, (∃ R₀ ∈ Desingularization.LogRegularModels.spec (D.A i), Desingularization.LogRegularModels.Dominates R R₀) ∧ IsMixedPresentation (D.CA i) D.T q) ∧
    (∀ R, ∀ q ∈ mB.presentationsAt R, ∃ i, (∃ R₀ ∈ Desingularization.LogRegularModels.spec (D.A i), Desingularization.LogRegularModels.Dominates R R₀) ∧ IsMixedPresentation (D.CB i) D.T q)
  ib : tiltData.Kb →ₐ[kb] A.K
  prod : TiltFrameProductStructure tiltData A D ib
  dict : PointCorrespondence {P : UntiltPoint Vp Λ KV // P ∈ boundaryUntiltPoints F V} (LinearTiltPointOverTube Vp A)
  lies_eq : ∀ ζ P, dict.lies ζ P ↔ LiesOver tiltData.T.toTiltPairWithGenerators tiltData.ι ib ζ.1 P.1
  tball_eq : ∀ P P', dict.tball P P' ↔ InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) (U := V) (AlgHom.id Λ KV) P.1 P'.1
    (Real.toNNReal (untiltIdealNorm V Tv P.1)) true
  om_eq : ∀ P P', dict.om P P' ↔ om P.1 P'.1
  omY_eq : ∀ ζ ζ', dict.omY ζ ζ' ↔ ∃ i q, (IsMixedPresentation (D.CA i) D.T q ∨ IsMixedPresentation (D.CB i) D.T q) ∧
    IsOpenMove Vp (D.A i) q ζ.1 ζ'.1
  torY_eq : ∀ ζ ζ', dict.torY ζ ζ' ↔ ∃ i, IsOpenMove Vp (D.A i) D.tor ζ.1 ζ'.1
  fibre : ∀ ζ ζ' P i, dict.lies ζ P → dict.lies ζ' P → SameReductionOn Vp (D.A i) ζ.1 ζ'.1 →
    Relation.ReflTransGen (fun y y' => dict.omY y y' ∨ dict.torY y y') ζ ζ'

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
