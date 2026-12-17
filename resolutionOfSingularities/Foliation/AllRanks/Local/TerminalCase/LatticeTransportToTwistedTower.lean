import Foliation.AllRanks.Local.TerminalCase.ZBlockDerivativeFormula
import Foliation.Curves.Local.BoundedCase.ChartsOfExtendedTower
import Foliation.Curves.Local.Uniformization.EnlargeResidueField
import Foliation.AllRanks.Local.TerminalCase.TowerRescaling

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem chart_ext {T : BlockTower Ω} {c1 c2 : TowerChart F T} (hk : c1.residueField = c2.residueField) (hg : c1.exponent = c2.exponent)
    (ha : c1.center = c2.center) (hr : c1.radius = c2.radius) : c1 = c2 := by
  obtain ⟨⟨k1, g1⟩, a1, r1⟩ := c1
  obtain ⟨⟨k2, g2⟩, a2, r2⟩ := c2
  simp only at hk hg ha hr
  subst hk hg ha hr; rfl

theorem mem_lam_rescaledChart_of_mem_lam (hstd : IsStandardFramedSetup K F) {T : BlockTower Ω} (c : TowerChart F T) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K)
    (hrho : ∀ p, c.radius p ∈ divisibleValueGroup K) {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hθ : θ ∈ c.logDerivations)
    (θ' : Derivation k ((rescaledTower F T g).stageField F (rescaledTower F T g).numBlocks) ((rescaledTower F T g).stageField F (rescaledTower F T g).numBlocks))
    (hθ' : ∀ a, derivationToFun θ' a = derivationToFun θ a) : θ' ∈ (rescaledChart c g).logDerivations := by
  have hL : (rescaledTower F T g).stageField F (rescaledTower F T g).numBlocks = T.stageField F T.numBlocks := rescaledTower_L hstd T g hg T.numBlocks
  have hR : ∀ j, (rescaledChart c g).stageRing j = c.stageRing j := rescaledChart_R hstd T c g hg hrho
  have hval : ∀ s : (rescaledTower F T g).stageField F (rescaledTower F T g).numBlocks, ∃ hs : (s : Ω) ∈ T.stageField F T.numBlocks,
      ((θ' s : (rescaledTower F T g).stageField F (rescaledTower F T g).numBlocks) : Ω) = ((θ ⟨s, hs⟩ : T.stageField F T.numBlocks) : Ω) := by
    intro s
    have hs : (s : Ω) ∈ T.stageField F T.numBlocks := hL ▸ s.2
    refine ⟨hs, ?_⟩
    have := hθ' s
    rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem θ' s.2, Curves.Local.BoundedCase.derivationToFun_apply_of_mem θ hs] at this
    exact this
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · obtain ⟨hs', e⟩ := hval s
    rw [e]
    have h1 : (s : Ω) ∈ c.stageRing T.numBlocks := (hR T.numBlocks) ▸ hs
    exact (hR T.numBlocks) ▸ hθ.1 ⟨s, hs'⟩ h1
  · obtain ⟨hs', e⟩ := hval s
    obtain ⟨r, hr, e2⟩ := hθ.2 i ⟨s, hs'⟩ hs
    exact ⟨r, (hR T.numBlocks) ▸ hr, e.trans e2⟩

theorem mem_lam_of_thickDataCond_transfer (hstd : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) {T : BlockTower Ω} (g : T.Index → ℝ)
    (hg : ∀ p, g p ∈ divisibleValueGroup K) (hTw : (rescaledTower F T g).IsBlockTower F) (Ry : TowerChart F T) (hRy : Ry.IsTowerChart)
    (hgl : ∀ p, g p ∈ Ry.lattice) (cyc : TowerChart F (rescaledTower F T g)) (hgam : cyc.exponent = Ry.exponent) (hkap : Ry.residueField ≤ cyc.residueField)
    (hk0 : cyc.residueField ≤ residueCoordAlgClosure F) (hkf : ∃ S : Finset Ω, cyc.residueField = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (S : Set Ω)))
    (ha : ∀ p, cyc.center p = F.valuePow (-(g p)) * Ry.center p) (hr : ∀ p, cyc.radius p = Ry.radius p - g p)
    {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hθ : θ ∈ Ry.logDerivations)
    (θ' : Derivation k ((rescaledTower F T g).stageField F (rescaledTower F T g).numBlocks) ((rescaledTower F T g).stageField F (rescaledTower F T g).numBlocks))
    (hθ' : ∀ a, derivationToFun θ' a = derivationToFun θ a) :
    θ' ∈ cyc.logDerivations ∧ (∀ j, Ry.stageRing j ≤ cyc.stageRing j) ∧ (∀ p, cyc.normalizedCoord p = Ry.normalizedCoord p) := by
  have hrho : ∀ p, Ry.radius p ∈ divisibleValueGroup K := fun p => ((hRy.isBlockData p.1) p.2).2.1
  have hcK : (rescaledChart Ry g).IsTowerChart := (rescaledChart_isChart hstd T Ry g hg hgl).2 hRy
  have h1 := mem_lam_rescaledChart_of_mem_lam hstd Ry g hg hrho hθ θ' hθ'
  have hke : Curves.Local.Uniformization.IsResidueFieldEnlargement (rescaledChart Ry g) cyc.residueField := ⟨hkap, hk0, hkf⟩
  have h2 := Curves.Local.Uniformization.lam_subset_chartWithResidueField h10 hTw hcK hke h1
  have e : Curves.Local.Uniformization.chartWithResidueField (rescaledChart Ry g) cyc.residueField = cyc :=
    chart_ext rfl hgam.symm (funext fun p => (ha p).symm) (funext fun p => (hr p).symm)
  rw [e] at h2
  refine ⟨h2, fun j => ?_, fun p => ?_⟩
  · have := Curves.Local.Uniformization.ring_le_chartWithResidueField_of_kap_le (c := rescaledChart Ry g) (kap2 := cyc.residueField) hkap j
    rw [e, rescaledChart_R hstd T Ry g hg hrho j] at this
    exact this
  · have : cyc.normalizedCoord p = (rescaledChart Ry g).normalizedCoord p := by rw [← e]; rfl
    rw [this, rescaledChart_u hstd T Ry g hg hrho p]

end Foliation.AllRanks.Local.TerminalCase
