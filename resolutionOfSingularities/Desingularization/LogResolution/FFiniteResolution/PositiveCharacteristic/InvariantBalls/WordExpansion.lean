import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d₁ : σ₁ →₀ ℕ) (d₂ : σ₂ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂)) (compExpansion τ₁ τ₂ f) = coeff d₁ (τ₁ (coeff d₂ (τ₂ f))) := by
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂))).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂))).2 (τ₂ f))) = _
  rw [Equiv.apply_symm_apply]

theorem isConstantCoeffSection_wordExpansion (l : List (LocalPresentation k K)) : IsConstantCoeffSection (wordExpansion l).τ := by
  induction l with
  | nil => intro f; show constantCoeff (C f) = f; simp
  | cons p l ih =>
    intro f
    show constantCoeff (compExpansion p.τ (wordExpansion l).τ f) = f
    have h : (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (wordExpansion l).σ) →₀ ℕ)) = (0, 0) := by
      ext a <;> simp
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff _ (p.τ (coeff _ ((wordExpansion l).τ f))) = _
    rw [h]
    simp only [coeff_zero_eq_constantCoeff_apply, p.id0, ih f]

theorem exists_coeff_wordExpansion_eq_of_sublist {l₁ l₂ : List (LocalPresentation k K)} (h : l₁.Sublist l₂) (f : K) :
    ∀ d, ∃ e, coeff d ((wordExpansion l₁).τ f) = coeff e ((wordExpansion l₂).τ f) := by
  induction h generalizing f with
  | slnil => intro d; exact ⟨d, rfl⟩
  | cons a _ ih =>
    intro d
    obtain ⟨e, he⟩ := ih f d
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (0, e), ?_⟩
    show _ = coeff _ (compExpansion a.τ _ f)
    rw [coeff_compExpansion, coeff_zero_eq_constantCoeff_apply, a.id0, he]
  | cons_cons a _ ih =>
    intro d
    obtain ⟨e, he⟩ := ih f (Finsupp.sumFinsuppEquivProdFinsupp d).2
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm ((Finsupp.sumFinsuppEquivProdFinsupp d).1, e), ?_⟩
    show coeff d (compExpansion a.τ _ f) = coeff _ (compExpansion a.τ _ f)
    rw [coeff_compExpansion, ← he]
    rfl

theorem exists_coeff_wordExpansion_eq_of_mem {l : List (LocalPresentation k K)} {p : LocalPresentation k K} (hp : p ∈ l) (f : K) :
    ∀ d, ∃ e, coeff d (p.τ f) = coeff e ((wordExpansion l).τ f) := by
  intro d
  obtain ⟨e, he⟩ := exists_coeff_wordExpansion_eq_of_sublist (List.singleton_sublist.2 hp) f (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, 0))
  refine ⟨e, ?_⟩
  rw [← he]
  show _ = coeff _ (compExpansion p.τ (wordExpansion []).τ f)
  rw [coeff_compExpansion]
  show _ = coeff d (p.τ (coeff 0 (C f)))
  rw [coeff_zero_C]

theorem gaussNorm_le {σ : Type} (w : SeminormPoint k K) (F : MvPowerSeries σ K) {t : ℝ} (h : ∀ d, w.v (coeff d F) ≤ t) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F ≤ t := ciSup_le h

theorem le_gaussNorm (hG : GaussNormProperties k) {σ : Type} {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R)
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) (d) : w.v (coeff d F) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F :=
  (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hF).1 d

theorem gaussNorm_expansion_eq_of_mem (hG : GaussNormProperties k) {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R) {l : List (LocalPresentation k K)}
    {p : LocalPresentation k K} (hp : p ∈ l) (f : K) (hF : HasCoeffsIn R ((wordExpansion l).τ f)) (hpF : HasCoeffsIn R (p.τ f))
    (hfix : w.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (p.τ f) = w.v f := by
  apply le_antisymm
  · apply gaussNorm_le
    intro d
    obtain ⟨e, he⟩ := exists_coeff_wordExpansion_eq_of_mem hp f d
    rw [he, hfix]; exact le_gaussNorm hG hw hF e
  · have := le_gaussNorm hG hw hpF 0
    rwa [coeff_zero_eq_constantCoeff_apply, p.id0] at this

theorem gaussNorm_subst_le (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {σ σ' : Type} [Finite σ] {w : SeminormPoint k K} {R : Subalgebra k K}
    (hw : w.HasCenterOn R) {g : σ → MvPowerSeries σ' K} (hg : HasZeroConstantCoeffIn R g) {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (subst g F) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F := by
  set t := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F
  have ht0 : 0 ≤ t := (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hF).2.2
  let S : Set K := {x | x ∈ R ∧ w.v x ≤ t}
  have hS : HasCoeffsIn (spanIn R S) F := fun d => Submodule.subset_span ⟨hF d, le_gaussNorm hG hw hF d⟩
  have h2 := hA.coefIn_subst hg hS
  apply gaussNorm_le
  intro d
  exact (hG.span_le (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) (fun x (hx : x ∈ S) => hx.1) ht0 (fun x (hx : x ∈ S) => hx.2)).1 _ (h2 d)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
