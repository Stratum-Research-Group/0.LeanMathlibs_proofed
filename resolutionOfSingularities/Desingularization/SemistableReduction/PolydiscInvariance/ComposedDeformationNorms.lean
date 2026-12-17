import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_compExpand {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d₁ : σ₁ →₀ ℕ) (d₂ : σ₂ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂)) (compExpand τ₁ τ₂ f) = coeff d₁ (τ₁ (coeff d₂ (τ₂ f))) := by
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂))).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂))).2 (τ₂ f))) = _
  rw [Equiv.apply_symm_apply]

theorem isDeformation_composeList (l : List (LocalPresentation k K)) : IsDeformation (composeList l).τ := by
  induction l with
  | nil => intro f; show constantCoeff (C f) = f; simp
  | cons p l ih =>
    intro f
    show constantCoeff (compExpand p.τ (composeList l).τ f) = f
    have h : (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (composeList l).σ) →₀ ℕ)) = (0, 0) := by
      ext a <;> simp
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff _ (p.τ (coeff _ ((composeList l).τ f))) = _
    rw [h]
    simp only [coeff_zero_eq_constantCoeff_apply, p.id0, ih f]

theorem exists_coeff_composeList_eq_of_sublist {l₁ l₂ : List (LocalPresentation k K)} (h : l₁.Sublist l₂) (f : K) :
    ∀ d, ∃ e, coeff d ((composeList l₁).τ f) = coeff e ((composeList l₂).τ f) := by
  induction h generalizing f with
  | slnil => intro d; exact ⟨d, rfl⟩
  | cons a _ ih =>
    intro d
    obtain ⟨e, he⟩ := ih f d
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (0, e), ?_⟩
    show _ = coeff _ (compExpand a.τ _ f)
    rw [coeff_compExpand, coeff_zero_eq_constantCoeff_apply, a.id0, he]
  | cons_cons a _ ih =>
    intro d
    obtain ⟨e, he⟩ := ih f (Finsupp.sumFinsuppEquivProdFinsupp d).2
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm ((Finsupp.sumFinsuppEquivProdFinsupp d).1, e), ?_⟩
    show coeff d (compExpand a.τ _ f) = coeff _ (compExpand a.τ _ f)
    rw [coeff_compExpand, ← he]
    rfl

theorem exists_coeff_composeList_eq_of_mem {l : List (LocalPresentation k K)} {p : LocalPresentation k K} (hp : p ∈ l) (f : K) :
    ∀ d, ∃ e, coeff d (p.τ f) = coeff e ((composeList l).τ f) := by
  intro d
  obtain ⟨e, he⟩ := exists_coeff_composeList_eq_of_sublist (List.singleton_sublist.2 hp) f (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, 0))
  refine ⟨e, ?_⟩
  rw [← he]
  show _ = coeff _ (compExpand p.τ (composeList []).τ f)
  rw [coeff_compExpand]
  show _ = coeff d (p.τ (coeff 0 (C f)))
  rw [coeff_zero_C]

theorem gaussNorm_le {σ : Type} (w : Desingularization.LogRegularModels.SeminormPoint k K) (F : MvPowerSeries σ K) {t : ℝ} (h : ∀ d, w.v (coeff d F) ≤ t) :
    Desingularization.SemistableReduction.BallPresentations.gaussNorm w F ≤ t := ciSup_le h

theorem le_gaussNorm (hG : GaussNormProperties k) {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenter R)
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) (d) : w.v (coeff d F) ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm w F :=
  (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hF).1 d

theorem gaussNorm_eq_of_mem_of_composeList_eq (hG : GaussNormProperties k) {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenter R) {l : List (LocalPresentation k K)}
    {p : LocalPresentation k K} (hp : p ∈ l) (f : K) (hF : HasCoeffsIn R ((composeList l).τ f)) (hpF : HasCoeffsIn R (p.τ f))
    (hfix : w.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((composeList l).τ f)) : Desingularization.SemistableReduction.BallPresentations.gaussNorm w (p.τ f) = w.v f := by
  apply le_antisymm
  · apply gaussNorm_le
    intro d
    obtain ⟨e, he⟩ := exists_coeff_composeList_eq_of_mem hp f d
    rw [he, hfix]; exact le_gaussNorm hG hw hF e
  · have := le_gaussNorm hG hw hpF 0
    rwa [coeff_zero_eq_constantCoeff_apply, p.id0] at this

theorem gaussNorm_subst_le (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) {σ σ' : Type} [Finite σ] {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K}
    (hw : w.HasCenter R) {g : σ → MvPowerSeries σ' K} (hg : HasZeroConstantCoeffIn R g) {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) :
    Desingularization.SemistableReduction.BallPresentations.gaussNorm w (subst g F) ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm w F := by
  set t := Desingularization.SemistableReduction.BallPresentations.gaussNorm w F
  have ht0 : 0 ≤ t := (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hF).2.2
  let S : Set K := {x | x ∈ R ∧ w.v x ≤ t}
  have hS : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) F := fun d => Submodule.subset_span ⟨hF d, le_gaussNorm hG hw hF d⟩
  have h2 := hA.coefIn_subst hg hS
  apply gaussNorm_le
  intro d
  exact (hG.span_le (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) (fun x (hx : x ∈ S) => hx.1) ht0 (fun x (hx : x ∈ S) => hx.2)).1 _ (h2 d)

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
