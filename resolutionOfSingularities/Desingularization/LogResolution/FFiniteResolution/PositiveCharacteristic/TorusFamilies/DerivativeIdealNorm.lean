import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DerivativeIdealCoherence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} (h : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hx

theorem idealNorm_derivativeIdeal_eq_sSup (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hGa : GaussNormProperties k) {π J : IdealSheaf k K} {W V : BirationalSpace k K} {n : ℕ}
    (w : SeminormPoint k K) (R : Subalgebra k K) (hRV : R ∈ V) (hVW : V ⊆ W) (hcen : w.HasCenterOn R)
    (huniq : ∀ R' ∈ W, w.HasCenterOn R' → R' = R) (hpt : ∀ R' ∈ V, IsPoint R') (hJ : ∀ R' ∈ V, J R' ⊆ R') :
    idealNorm V (taylorCoeffIdeal π J n) w = sSup {t | ∃ R', (R' ∈ W ∧ w.HasCenterOn R') ∧ HasTaylorFamily π R' fun _ τ =>
      ∃ f ∈ J R', ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} := by
  set s1 := {t | ∃ R', (R' ∈ W ∧ w.HasCenterOn R') ∧ HasTaylorFamily π R' fun _ τ =>
      ∃ f ∈ J R', ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} with hs1
  have hgT : taylorCoeffs π R (J R) n ⊆ R := taylorCoeffs_subset_of_subset hTP (hpt R hRV) (hJ R hRV)
  have hDR : ∀ R' ∈ V, taylorCoeffIdeal π J n R' ⊆ R' :=
    fun R' h => spanIn_subset_of_subset (taylorCoeffs_subset_of_subset hTP (hpt R' h) (hJ R' h))
  have hb1 : BddAbove s1 := by
    refine ⟨1, ?_⟩
    rintro t ⟨R', ⟨hR'W, hc'⟩, c, τ, hm, ht, f, hf, d, hd, rfl⟩
    obtain rfl := huniq R' hR'W hc'
    exact (hcen.2 _ (hasCoeffsIn_of_isLogTaylorTranslation hTP (hpt _ hRV) c τ hm ht f (hJ _ hRV hf) d)).1
  have hb2 : BddAbove {t | ∃ R' ∈ V, w.HasCenterOn R' ∧ ∃ f ∈ taylorCoeffIdeal π J n R', t = w.v f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R', hR'V, hc', f, hf, rfl⟩
    exact (hc'.2 f (hDR R' hR'V hf)).1
  unfold idealNorm
  apply le_antisymm
  · refine Real.sSup_le (fun t ht => ?_) (Real.sSup_nonneg (fun t ht => ?_))
    · obtain ⟨R', hR'V, hc', f, hf, rfl⟩ := ht
      obtain rfl := huniq R' (hVW hR'V) hc'
      refine (hGa.span_le (hGa.isNonarchimedeanMulSeminorm_of_hasCenter hcen) hgT (Real.sSup_nonneg ?_) ?_).1 f hf
      · rintro t ⟨R'', -, c, τ, hm, ht, f, hf, d, hd, rfl⟩
        exact w.nonneg _
      · rintro g ⟨c, τ, hm, ht, f', hf', d, hd, rfl⟩
        exact le_csSup hb1 ⟨R', ⟨hVW hR'V, hc'⟩, c, τ, hm, ht, f', hf', d, hd, rfl⟩
    · obtain ⟨R', -, c, τ, hm, ht, f, hf, d, hd, rfl⟩ := ht
      exact w.nonneg _
  · refine Real.sSup_le (fun t ht => ?_) (Real.sSup_nonneg (fun t ht => ?_))
    · obtain ⟨R', ⟨hR'W, hc'⟩, c, τ, hm, ht, f, hf, d, hd, rfl⟩ := ht
      obtain rfl := huniq R' hR'W hc'
      exact le_csSup hb2 ⟨R', hRV, hcen, _, subset_spanIn ⟨c, τ, hm, ht, f, hf, d, hd, rfl⟩, rfl⟩
    · obtain ⟨R', -, -, f, -, rfl⟩ := ht
      exact w.nonneg _

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
