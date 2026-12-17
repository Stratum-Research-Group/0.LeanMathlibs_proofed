import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSupportRadical.PowerMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NonDivisibleConstants
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.exists_pow_mem_comap {R : Type u} [CommRing R] {Y Z : Scheme.{u}} (l : Spec (CommRingCat.of R) ⟶ Y) (f : Y ⟶ Z)
    (g : Γ(Z, ⊤)) (π K : Y.IdealSheafData)
    (hπ : π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap f)
    (hs : (K.support : Set Y) ⊆ π.support) :
    ∃ k : ℕ, ((l ≫ f).appTop g) ^ k ∈ (K.comap l).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R) := by
  have hs' : ((K.comap l).support : Set (Spec (CommRingCat.of R))) ⊆ (π.comap l).support := by
    intro x hx
    rw [Scheme.IdealSheafData.support_comap] at hx ⊢
    exact hs hx
  have hπl : π.comap l = Scheme.IdealSheafData.ofIdealTop (Ideal.span {(l ≫ f).appTop g}) := by
    rw [hπ, ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map, Ideal.map_span, Set.image_singleton]
  have ha : (l ≫ f).appTop g ∈ (π.comap l).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R) := by
    rw [hπl, Scheme.IdealSheafData.ofIdealTop_ideal]
    have hm := Ideal.mem_map_of_mem ((Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top :
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R).1 ⟶ ⊤).op).hom (Ideal.mem_span_singleton_self ((l ≫ f).appTop g))
    have hx : ((Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R).1 ⟶ ⊤).op).hom
        ((l ≫ f).appTop g) = (l ≫ f).appTop g :=
      congrArg (fun φ => (CommRingCat.Hom.hom φ) ((l ≫ f).appTop g))
        ((Spec (CommRingCat.of R)).presheaf.map_id (Opposite.op ⊤))
    rw [hx] at hm
    exact hm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSupportRadical.pow_mem_of_support_subset (π.comap l) (K.comap l) hs' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R) _ ha

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.movedPoint_app_top {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (ρ : WittVector p O) (g : Γ(V, ⊤)) (Tl : χ.S)
    (hT : χ.IsLiftOfSection g Tl) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg ρ).appTop g = (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p)))).inv
      (Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ Tl)) := by
  have h1 : χ.c.appTop g = (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv
      (Ideal.Quotient.mk _ Tl) := by
    rw [← hT, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h1, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.norm_monomial_ne_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ₀) {ξ : WittVector p O} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j (∏ i, C.coord i ^ C.α i)) ≠ 0 := by
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) ξ hD
  have hi : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j (C.coord i ^ C.α i)) = Vp.v (τ₀ i ^ C.α i) := by
    intro i
    by_cases hx : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hx
      rw [map_pow, he, mul_pow, hN.2.1, ← map_pow, hN.1, hN.2.2.2.2.2.2.2.2.2.1 _ (hw.pow _), mul_one]
    · rw [C.α_zero i hx, pow_zero, pow_zero, map_one, map_one, hN.2.2.2.2.2.2.2.2.2.1 _ isUnit_one]
  have hprod : ∀ s : Finset (Fin n), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j (∏ i ∈ s, C.coord i ^ C.α i)) = Vp.v (∏ i ∈ s, τ₀ i ^ C.α i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, map_one, map_one, hN.2.2.2.2.2.2.2.2.2.1 _ isUnit_one]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, hN.2.1, ih, hi, map_mul]
  rw [hprod]
  intro h0
  exact hL.2.1 (Vp.eq_zero _ h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.lift_not_mem_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (j : χ.S →+* WittVector p O) (Tl : χ.S)
    (hS : χ.IsStrictForRootedSetup Er) (hT : χ.IsLiftOfSection Er.boundaryFunction Tl) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    j Tl ∉ Ideal.span {j (χ.C.equation p)} := by
  obtain ⟨τ₀, hL⟩ := hj.1
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hj.2
  have hmem : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Er.boundaryIdeal.comap χ.c) := by
    rw [hS.1]; exact Ideal.subset_span rfl
  obtain ⟨y, hy, hyx⟩ := hmem
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span,
    Ideal.map_span, Set.image_singleton, Set.image_singleton, SetLike.mem_coe, Ideal.mem_span_singleton'] at hy
  dsimp only at hyx
  obtain ⟨r, rfl⟩ := hy
  have hc : ((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.map
      (homOfLE le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p})).1 ⟶ ⊤).op).hom (χ.c.appTop Er.boundaryFunction) =
      χ.c.appTop Er.boundaryFunction :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) (χ.c.appTop Er.boundaryFunction))
      ((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.map_id (Opposite.op ⊤))
  rw [hc] at hyx
  have hyx2 : (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom
      (r : Γ(Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})), ⊤)) * Ideal.Quotient.mk _ Tl =
      Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i) := by
    rw [← hT]; exact (map_mul _ _ _).symm.trans hyx
  obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom r)
  rw [← hr', ← map_mul, eq_comm, Ideal.Quotient.eq] at hyx2
  have hj' := Ideal.mem_map_of_mem j hyx2
  rw [Ideal.map_span, Set.image_singleton, map_sub, map_mul] at hj'
  intro hTl
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.norm_monomial_ne_zero Vp χ.C j τ₀ hL hj.2
  rw [(hN.2.2.2.2.1 _)]
  have h2 : j r' * j Tl ∈ Ideal.span {j (χ.C.equation p)} := Ideal.mul_mem_left _ _ hTl
  have h3 := Ideal.add_mem _ hj' h2
  rwa [sub_add_cancel] at h3

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.hasNonDivisibleConstantCoeff_at_stage {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O))
    (ρ : WittVector p O) (Tl : χ.S) (hS : χ.IsStrictForRootedSetup Er) (hT : χ.IsLiftOfSection Er.boundaryFunction Tl) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg) {Y : Scheme.{u}} (l : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p))) ⟶ Y) (f : Y ⟶ Er.EE)
    (hl : l ≫ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg ρ) (π K : Y.IdealSheafData)
    (hπ : π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap f)
    (hs : (K.support : Set Y) ⊆ π.support) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.HasNonDivisibleConstantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p)) (j (χ.C.equation p)) l K := by
  obtain ⟨k, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.exists_pow_mem_comap l f Er.boundaryFunction π K hπ hs
  rw [hl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.movedPoint_app_top χ Jg ρ Er.boundaryFunction Tl hT, ← map_pow, ← map_pow] at hk
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ Tl ^ k, hk, ?_⟩
  rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hj.2
  intro hm
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.lift_not_mem_span Vp Er χ j Tl hS hT hj
  rw [← hN.2.2.2.2.1] at hm ⊢
  have e : ∀ m : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl ^ m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, hN.2.2.2.2.2.2.2.2.2.1 _ isUnit_one]
    | succ m ih => rw [pow_succ, hN.2.1, ih, pow_succ]
  rw [e k] at hm
  exact (pow_eq_zero_iff'.1 hm).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.tower_boundary_eq_comap (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (I : X0.V.IdealSheafData) (L : ℕ)
    (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (J K : ∀ j, (T.level j).2.V.IdealSheafData) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ i, i ≤ L → (T.level i).2.π = X0.π.comap (T.toBase i) := by
  intro i
  induction i with
  | zero => intro _; exact (Scheme.IdealSheafData.comap_id _).symm
  | succ m ih =>
    intro hm
    rw [(hT m (by omega)).2.2.2.2.2.2.1, ih (by omega), ← Scheme.IdealSheafData.comap_comp]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.nonDivisible_on_tower (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NonDivisibleOnTower.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL
  obtain ⟨⟨-, -, -, -, hRun⟩, -, -, -, hAA, -, -, -, -, -, -, -, -, -, -, -, hj, -, hG, -⟩ := hL
  obtain ⟨-, hS, hT, -⟩ := hAA
  obtain ⟨-, -, hX0, -, -, -, hT1, -, hMor, -, -, -, hT2, -⟩ := hRun
  have hπ1 : ∀ i, i ≤ κ.L → (U.T1.level i).2.π =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap (U.T1.toBase i ≫ U.e0) := by
    intro i hi
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.tower_boundary_eq_comap Tr U.T1 _ _ _ _ _ _ hT1 i hi, hX0, Scheme.IdealSheafData.comap_comp]
  have hV1 : U.firstOpen.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.firstOpenToBase := by
    rw [hMor.1.2.1, hπ1 κ.L le_rfl, ← Scheme.IdealSheafData.comap_comp]
    rfl
  refine ⟨fun i hi l hl => ?_, fun i hi l hl => ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.hasNonDivisibleConstantCoeff_at_stage Vp Er χ j Jg _ Tl hS hT hj hG l (U.T1.toBase i ≫ U.e0) hl _ _ (hπ1 i hi.le)
      (hT1 i hi).2.2.2.1.2.1
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.hasNonDivisibleConstantCoeff_at_stage Vp Er χ j Jg _ Tl hS hT hj hG l (U.T2.toBase i ≫ U.firstOpenToBase) hl _ _ ?_ (hT2 i hi).2.2.2.1.2.1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.tower_boundary_eq_comap Tr U.T2 _ _ _ _ _ _ hT2 i hi.le, hV1, Scheme.IdealSheafData.comap_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NonDivisibleConstants
