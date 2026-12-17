import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.TowerCartierComaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.TowerSupports
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.tower_boundaryDivisor_eq_comap {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) : ∀ j, j ≤ L → (T.level j).2.Tm = X0.Tm.comap (T.toBase j) := by
  intro j
  induction j with
  | zero => intro _; exact (Scheme.IdealSheafData.comap_id _).symm
  | succ j ih =>
    intro hj
    rw [(hT j (by omega)).2.2.2.2.2.2.2.1, ih (by omega)]
    show _ = X0.Tm.comap (T.ν j ≫ T.toBase j)
    rw [Scheme.IdealSheafData.comap_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.tower_centre_support_subset {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) (j : ℕ) (hj : j < L) :
    ((K j).support : Set (T.level j).2.V) ⊆ (T.level j).2.Tm.support :=
  ((hT j hj).2.2.2.1.2.1).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.boundary_support_subset _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.support_comap_subset_zeroLocus {Y S B : Scheme.{u}} (g : Y ⟶ S) (h : S ⟶ B) (t : Γ(B, ⊤)) (A Tm : S.IdealSheafData)
    (hTm : Tm = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap h)
    (hA : (A.support : Set S) ⊆ Tm.support) :
    ((A.comap g).support : Set Y) ⊆ Y.zeroLocus (U := ⊤) {(g ≫ h).appTop t} := by
  intro y hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  have h1 := hA hy
  rw [hTm, SetLike.mem_coe, Scheme.IdealSheafData.support_comap] at h1
  change h.base (g.base y) ∈ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).support : Set B) at h1
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at h1
  rw [Scheme.mem_zeroLocus_iff]
  rintro f rfl hf
  rw [← Scheme.preimage_basicOpen_top] at hf
  exact h1 t rfl hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.isEffectiveCartier_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData)
    (h : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (F i)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (∏ i ∈ s, F i) :=
  Finset.prod_induction F _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (fun _ _ ha hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_mul ha hb)
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_top (fun i _ => h i)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealInvertibility.TowerSupports
