import Desingularization.SemistableReduction.SeriesFamilies.IntegralClosurePowIdeal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.ExpandEmbedding
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.NormalizedBlowupValuationDomination
namespace Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes MvPowerSeries
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.isIdeal_and_isStrictlyStable_integralClosure_pow (hN : NormalizedBlowupChartDescription k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k)
    {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) (hΞ : B.IsStable Ξ) :
    Desingularization.LogRegularModels.IsCoherentIdeal B.space (mulIdeal (pullAlong i A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) (wallIdeal i A.space μ M a b)) ∧
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable B.c (Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) (wallIdeal i A.space μ M a b)))
      (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback B.space (powIdeal Ξ M))) := by
  have hXB : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  obtain ⟨-, -, -, hpull, -, hprI, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have inv : ∀ {J}, B.IsStable J → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable B.c B.space J := fun h => ⟨h.1.1, h.1.2.1, h.2⟩
  have hEqvX : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant B.c B.space := (hChF.eqv_of_inv_blowup B.c hXB B.F.inv (inv hΞ)).1
  have ops := fun {I J : Desingularization.LogRegularModels.IdealSheaf k B.K} => (hSt.ops B.c hXB B.F.inv hEqvX (I := I) (J := J)).1
  have iμ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable B.c B.space (principalIdeal (μ ^ M)) := by
    rw [principalIdeal_pow]; exact (ops (inv (hprI ()).1) (inv (hprI ()).1)).2.2 M
  have iw : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable B.c B.space (wallIdeal i A.space μ M a b) :=
    (ops (ops iμ (inv (hpull b hb))).2.1 (inv (hpull a ha))).1
  have iJ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable B.c B.space (mulIdeal (pullAlong i A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) (wallIdeal i A.space μ M a b)) :=
    (ops (inv (hpull _ hs)) iw).2.1
  have hNv := hN.var hXB iJ.1
  have hWv := hNv.1
  have hWi := hNv.2.2.2 B.F.G B.F.inv iJ.2.1
  have hEqvW := (hChF.eqv_of_inv_blowup B.c hXB B.F.inv iJ).2
  have iP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable B.c B.space (powIdeal Ξ M) := (ops (inv hΞ) (inv hΞ)).2.2 M
  have iPW := (hSt.pullI B.c hXB B.F.inv hWv hWi hNv.2.1.1 hEqvW).1 iP
  exact ⟨iJ.1, (hSt.icl_rad B.c hWv hWi hEqvW iPW).1⟩

end Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
