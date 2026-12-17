import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CellDecompositionConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem sumFinsuppEquivProdFinsupp_zero {a b : Type} :
    Finsupp.sumFinsuppEquivProdFinsupp (0 : (a ⊕ b) →₀ ℕ) = (0, 0) := by
  ext x <;> rfl

theorem constantCoeff_wordExpansion (l : List (LocalPresentation k K)) (f : K) : constantCoeff ((wordExpansion l).τ f) = f := by
  induction l generalizing f with
  | nil => exact MvPowerSeries.constantCoeff_C _
  | cons p l ih =>
    show constantCoeff (compExpansion p.τ (wordExpansion l).τ f) = f
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (wordExpansion l).σ) →₀ ℕ)).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (wordExpansion l).σ) →₀ ℕ)).2
        ((wordExpansion l).τ f))) = f
    rw [sumFinsuppEquivProdFinsupp_zero]
    simp only [coeff_zero_eq_constantCoeff_apply, p.id0, ih]

theorem hasCoeffsIn_wordExpansion {R : Subalgebra k K} (l : List (LocalPresentation k K)) (hl : ∀ p ∈ l, Preserves p.τ R) :
    ∀ f ∈ R, HasCoeffsIn R ((wordExpansion l).τ f) := by
  induction l with
  | nil =>
    intro f hf d
    have key : ∀ d : Empty →₀ ℕ, coeff d (C f : MvPowerSeries Empty K) ∈ R := by
      intro d
      rw [MvPowerSeries.coeff_C]
      split_ifs
      · exact hf
      · exact R.zero_mem
    exact key d
  | cons p l ih =>
    intro f hf d
    have h1 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) f hf
    exact hl p (List.mem_cons_self) _ (h1 _) _

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem torus_fixes_of_isGaussPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGaussBoundRules : GaussBoundRules k) (hCh : ChainProperties k) (A : LocalizedFrame k) (ζ : A.Point)
    (hG : A.c.IsGaussPoint ζ ζ) : IsInvariantUnderUnitPolydisc ζ A.c.tor.τ := by
  obtain ⟨R, hRX, hcen, hRle, hζX, l, hw, hval⟩ := hG
  obtain ⟨l', rfl, hl'⟩ := hw
  have hkeep : ∀ p ∈ A.c.tor :: l', Preserves p.τ R := fun p hp =>
    (hCh.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hRX ((hCh.word_ok A.c hRX ⟨l', rfl, hl'⟩).1 p hp)).1
  have hbd : ∀ f ∈ R, IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) (A.c.tor.τ f) (ζ.v f) := by
    intro f hf
    have hcoef := hasCoeffsIn_wordExpansion _ hkeep f hf
    have hB1 : IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) ((wordExpansion (A.c.tor :: l')).τ f) 1 :=
      hGaussBoundRules.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) hcoef
    have hB2 : IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) ((wordExpansion (A.c.tor :: l')).τ f) (ζ.v f) :=
      (hGaussBoundRules.gauss_iff hB1).1 (hval f hf).symm.le
    have hfun : (fun _ : Fin A.c.tor.N ⊕ (wordExpansion l').σ => (1 : ℝ)) =
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
      funext x; cases x <;> rfl
    have hB3 : IsBoundedOnPolydisc ζ (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)))
        (compExpansion A.c.tor.τ (wordExpansion l').τ f) (ζ.v f) := by
      rw [← hfun]; exact hB2
    have h4 := (hGaussBoundRules.dbl_iff A.c.tor.τ (wordExpansion l').τ).1 hB3
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have := (h4 d 0).1
      rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_wordExpansion] at this
    · have := (h4 d 0).2
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_wordExpansion, hGaussBoundRules.rp_const, hGaussBoundRules.rp_const] at this
      rw [hGaussBoundRules.rp_const]
      simpa using this
  have hloc : IsLocalizationOf R ζ.R := (hB.spec_iff.1 ((hV.gen A.F.var hRX).2 ⟨hζX, hRle⟩)).2
  exact hGaussBoundRules.frac A.c.tor.τ (fun _ => zero_le_one) A.c.tor.id0 hloc hbd

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells
