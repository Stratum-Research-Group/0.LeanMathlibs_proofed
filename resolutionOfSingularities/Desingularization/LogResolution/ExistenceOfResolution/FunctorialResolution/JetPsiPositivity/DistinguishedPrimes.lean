import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.NonvanishingMinors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.DistinguishedPrimes
open AlgebraicGeometry

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.span_isPrime_of_distinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : (Ideal.span {ξ}).IsPrime := by
  obtain ⟨-, hmul, -, -, hzero, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : WittVector p O) ∈ Ideal.span {ξ} := htop ▸ Submodule.mem_top
    have h2 := (hzero 1).mpr h1
    rw [hunit 1 isUnit_one] at h2
    exact one_ne_zero h2
  · intro x y hxy
    have h2 := (hzero _).mpr hxy
    rw [hmul] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · exact Or.inl ((hzero x).mp h)
    · exact Or.inr ((hzero y).mp h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.jetPsi_pos_of_independent {V : Scheme.{u}} (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (I : V.IdealSheafData) (T : Γ(V, ⊤)) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)))
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (hJg : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg)
    (Tl : χ.S) (hTl : χ.IsLiftOfSection T Tl) (hTa : ∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v)
    (c m : ℕ) (hc : m + 1 = c) (g : Fin c → χ.S)
    (hg : ∀ a, Ideal.Quotient.mk _ (g a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c))
    (ss : Fin c → WittVector p O) (hss : ∀ a, j (g a) = ss a * j (χ.C.equation p))
    (hind : ∀ μ : Fin c → WittVector p O,
      (∀ i, ∑ a, μ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss a i ∈ Ideal.span {j (χ.C.equation p)}) →
      ∀ a, μ a ∈ Ideal.span {j (χ.C.equation p)}) :
    0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j I T m := by
  subst hc
  have hprime := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.span_isPrime_of_distinguished Vp hd
  obtain ⟨f, hf, hdet⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.exists_minor_not_mem_of_independent _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss) hind
  obtain ⟨-, -, -, -, hzero, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix id f).det := by
    rw [pos_iff_ne_zero]
    intro h
    exact hdet ((hzero _).mp h)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm
  refine lt_of_lt_of_le hpos (le_csSup ⟨1, ?_⟩ ⟨Jg, Tl, g, ss, f, ⟨hJg, hTl, hTa, hg, ?_⟩, hf, rfl⟩)
  · rintro _ ⟨_, _, _, _, _, _, _, rfl⟩
    exact hle1 _
  · intro a
    simp [hss a]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jet_psi_pos {p : ℕ} [Fact p.Prime] (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.JetMatrixIndependent.{u} p) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.ExistsIndependentGenerators.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LinearJetMinorNormPos.{u} p := by
  intro E O _ _ _ Vp hAC hF1 χ j hCh hTA hFF
  obtain ⟨g, hgI, hgInd⟩ := h2 E O Vp hAC hF1 χ j hCh hTA hFF
  obtain ⟨-, -, -, -, hzero, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hCh.2
  have key : ∀ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (E.I.comap χ.c) →
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : NNReal) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j E.I := by
    intro s hs
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
    refine le_csSup ⟨1, ?_⟩ ⟨s, hs, rfl⟩
    rintro _ ⟨s', -, rfl⟩
    exact_mod_cast hle1 _
  have hgξ : ∀ a, j (g a) ∈ Ideal.span {j (χ.C.equation p)} := by
    intro a
    apply (hzero _).mp
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j E.I = 0 := hFF
    have hk := key (g a) (hgI a)
    rw [h0] at hk
    have h3 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (g a)) : NNReal) : ℝ) = 0 :=
      le_antisymm hk (NNReal.coe_nonneg _)
    exact_mod_cast h3
  choose ss hss using fun a => Ideal.mem_span_singleton'.mp (hgξ a)
  obtain ⟨Jg, hJg⟩ := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) χ.n χ.S) χ.C j).1
  obtain ⟨Tl, hTl, hTa⟩ := hTA
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.jetPsi_pos_of_independent Vp χ j E.I E.boundaryFunction hCh.2 Jg hJg Tl hTl hTa E.c (E.c - 1) (Nat.sub_add_cancel E.c_pos) g hgI
    ss (fun a => (hss a).symm) (h1 E.EE O Vp χ j hCh Jg hJg E.c g ss (fun a => (hss a).symm) hgInd)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.DistinguishedPrimes
