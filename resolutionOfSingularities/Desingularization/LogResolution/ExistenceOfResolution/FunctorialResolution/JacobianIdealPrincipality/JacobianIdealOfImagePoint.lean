import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.SupremaOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.JetNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.JetGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealOfImagePoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_mem_jacobianIdeal_of_image_point {p : ℕ} [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (N h : ℕ) (hN : 2 ≤ N) (hh : h + 3 ≤ N)
    (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent Er h) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Er.EE) (x1 : X.V) (U0 : X.V.affineOpens)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(X.V, U0.1)) (gv : Fin M → Γ(X.V, U0.1))
    (τ : Γ(X.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators Er N X ρ x1 U0 χ M AA gv τ Tl g)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j' : χ'.S →+* WittVector p O) (hc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j')
    (hex : ∃ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (j₁ : χ₁.S →+* WittVector p O), χ₁.IsStrictForRootedSetup Er ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ₁ j₁)
    (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base z ∈ U0.1)
    (hkill : ∀ a ∈ (Er.I.comap ρ).ideal U0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU a = 0)
    (hτ0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ) (hτ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ < 1) :
    ∃ δ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) h AA τ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ ^ (h + 1) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU δ := by
  obtain ⟨-, hst, hTl, had, hg, hgen, hP⟩ := hD
  obtain ⟨j, Jg, rr, ss, hc, hI, hUU, hGG, hdec, hAAv, hgv, hτ⟩ := hP O Vp hA hS χ' j' hc' hex hU
  have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.jet_generation Er.EE Er.I Er.boundaryFunction N h (Er.c - 1) hN hh O Vp hA hS χ j M Jg Tl g rr ss hc hUU hGG
    hTl had hg hdec
    (fun z hz => by
      obtain ⟨b, e, he⟩ := hgen z hz
      exact ⟨b, 1, e, by rw [map_one]; exact isUnit_one, by rw [one_mul]; exact he⟩)
  have hs : Ideal.span {j' (χ'.C.equation p)} = Ideal.span {j (χ.C.equation p)} := hI.1
  obtain ⟨hadd, hmul, h0, h1, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_ultrametric Vp U0 χ' j' hU hc'.2
  have hτk : ∀ k : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU (τ ^ k) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction : ℝ)) ^ k := by
    intro k
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U0 χ' j' hU (w := j Tl ^ k) (by rw [map_pow, hτ, map_pow]) hs,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hc.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ j Er.boundaryFunction hTl]
    push_cast
    rfl
  have hmin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (Er.c - 1 + 1) AA = (fun r : NNReal => (r : ℝ)) ''
      {r | ∃ (f : Fin (Er.c - 1 + 1) → Fin M) (k : Fin (Er.c - 1 + 1) → Fin χ.n), StrictMono f ∧ StrictMono k ∧
        r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix f k).det} := by
    have hd : ∀ (f : Fin (Er.c - 1 + 1) → Fin M) (k : Fin (Er.c - 1 + 1) → Fin χ.n),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU (AA.submatrix f k).det =
          Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix f k).det := by
      intro f k
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext a b
      simp [hAAv]
    ext r
    constructor
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U0 χ' j' hU (hd f k) hs).symm⟩
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U0 χ' j' hU (hd f k) hs⟩
  have hG1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j Er.I Er.boundaryFunction N h (Er.c - 1) : ℝ) =
      sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) h AA τ : Set Γ(X.V, U0.1))) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal
    rw [hJ.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_span _ hadd hmul h0 h1 hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_insert _ h0 h1, hmin, ← NNReal.coe_sSup, hτk]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm
    push_cast
    exact max_comm _ _
  have hfn : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction : NNReal) : ℝ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ := by
    have := hτk 1
    rw [pow_one, pow_one] at this
    exact this.symm
  have hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j Er.I := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.onFiber_of_image_point ρ Er.I Vp U0 χ' j' hc' hU χ j hc hI hkill
  have hfn1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction < 1 := by
    have : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction : NNReal) : ℝ) < 1 := by rw [hfn]; exact hτ1
    exact_mod_cast this
  have hψ := hE O Vp hA hS χ j hst hc ⟨Tl, hTl, had⟩ hOn hfn1
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.residualJetNorm_le_firstJetNorm Vp χ j Er.I Er.boundaryFunction N h (Er.c - 1)
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ ^ (h + 1) <
      sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) h AA τ : Set Γ(X.V, U0.1))) := by
    rw [← hG1]
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ ^ (h + 1) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU τ ^ h :=
          pow_lt_pow_right_of_lt_one₀ hτ0 hτ1 (Nat.lt_succ_self h)
      _ = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction ^ h : NNReal) : ℝ) := by rw [NNReal.coe_pow, hfn]
      _ < ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetMinorNorm Vp χ j Er.I Er.boundaryFunction (Er.c - 1) : NNReal) : ℝ) := by exact_mod_cast hψ
      _ ≤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j Er.I Er.boundaryFunction N h (Er.c - 1) : NNReal) : ℝ) := by exact_mod_cast hle
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hδlt⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨0, Submodule.zero_mem _⟩) hlt
  exact ⟨δ, hδ, hδlt⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealOfImagePoint
