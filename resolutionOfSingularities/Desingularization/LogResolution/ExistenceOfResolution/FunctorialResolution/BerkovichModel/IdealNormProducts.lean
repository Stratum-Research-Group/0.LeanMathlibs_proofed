import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.ClosedGraphModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormSums
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PrincipalIdealNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormProducts
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.idealSheaf_comap_mul {X Y : Scheme.{u}} (f : X ⟶ Y) (J J' : Y.IdealSheafData) :
    (J * J').comap f = J.comap f * J'.comap f := by
  let ι := {V : X.affineOpens // ∃ U : Y.affineOpens, V.1 ≤ f ⁻¹ᵁ U.1}
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := ι) (fun i => i.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hU, hxU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
      (show f.base x ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show x ∈ f ⁻¹ᵁ U from hxU)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, e⟩
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ f U V e, Scheme.IdealSheafData.ideal_mul,
      Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Pi.mul_apply,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J f U V e,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J' f U V e, Ideal.map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.mul_mem_globalIdealOfSpec_mul {R : Type u} [CommRing R] (I I' : (Spec (CommRingCat.of R)).IdealSheafData) {x y : R}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I) (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I') : x * y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I * I') := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a * b, ?_, map_mul _ _ _⟩
  rw [SetLike.mem_coe, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  exact Ideal.mul_mem_mul ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.sSup_mul_sSup_le {S₁ S₂ : Set ℝ} {X : ℝ} (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) (n1 : ∀ x ∈ S₁, 0 ≤ x)
    (n2 : ∀ y ∈ S₂, 0 ≤ y) (hX : 0 ≤ X) (h : ∀ x ∈ S₁, ∀ y ∈ S₂, x * y ≤ X) : sSup S₁ * sSup S₂ ≤ X := by
  have hs2 : 0 ≤ sSup S₂ := Real.sSup_nonneg n2
  rcases hs2.lt_or_eq with hp | hz
  · rw [← le_div_iff₀ hp]
    apply csSup_le h1
    intro x hx
    rw [le_div_iff₀ hp]
    rcases (n1 x hx).lt_or_eq with hxp | hxz
    · rw [mul_comm, ← le_div_iff₀ hxp]
      apply csSup_le h2
      intro y hy
      rw [le_div_iff₀ hxp, mul_comm]
      exact h x hx y hy
    · rw [← hxz, zero_mul]; exact hX
  · rw [← hz, mul_zero]; exact hX

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_mul (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormMultiplicative.{u} p := by
  intro V O _ _ _ Vp χ j hch J J'
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hch.2
  have cong : ∀ s t : χ.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s = Ideal.Quotient.mk _ t →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j t) := by
    intro s t h
    apply hN.2.2.2.2.2.2.1
    rw [← map_sub]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.map_mem_span_chart_equation χ j (Ideal.Quotient.eq.mp h)
  let R := χ.S ⧸ Ideal.span {χ.C.equation p}
  let φ : Γ(Spec (CommRingCat.of R), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1) →+* R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
  have ha0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg Vp χ j J
  have hb0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg Vp χ j J'
  apply le_antisymm
  · have key : ∀ y ∈ (J.comap χ.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) * (J'.comap χ.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R), ∀ s : χ.S,
        φ y = Ideal.Quotient.mk _ s → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J' := by
      intro y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro m hm n hn s hs
        obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (φ m)
        obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective (φ n)
        have e : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s = Ideal.Quotient.mk _ (s₁ * s₂) := by
          rw [← hs, map_mul, map_mul, hs₁, hs₂]
        rw [cong _ _ e, map_mul, hN.2.1, NNReal.coe_mul]
        exact mul_le_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNorm_le_untiltIdealNorm Vp χ j J ⟨m, hm, hs₁.symm⟩) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNorm_le_untiltIdealNorm Vp χ j J' ⟨n, hn, hs₂.symm⟩)
          (NNReal.coe_nonneg _) ha0
      · intro x y hx hy s hs
        obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (φ x)
        obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective (φ y)
        have e : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s = Ideal.Quotient.mk _ (s₁ + s₂) := by
          rw [← hs, map_add, map_add, hs₁, hs₂]
        rw [cong _ _ e, map_add]
        calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s₁ + j s₂) : ℝ)
            ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s₁) : ℝ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s₂)) := by
              exact_mod_cast hN.2.2.1 _ _
          _ ≤ _ := max_le (hx s₁ hs₁.symm) (hy s₂ hs₂.symm)
    apply csSup_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_nonempty Vp χ j _)
    rintro r ⟨s, hs, rfl⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.idealSheaf_comap_mul] at hs
    obtain ⟨y, hy, hys⟩ := hs
    rw [SetLike.mem_coe, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at hy
    exact key y hy s hys
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.sSup_mul_sSup_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_nonempty Vp χ j J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_nonempty Vp χ j J') ?_ ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg _ _ _ _) ?_
    · rintro x ⟨s, -, rfl⟩; exact NNReal.coe_nonneg _
    · rintro x ⟨s, -, rfl⟩; exact NNReal.coe_nonneg _
    · rintro x ⟨s₁, hs₁, rfl⟩ y ⟨s₂, hs₂, rfl⟩
      rw [← NNReal.coe_mul, ← hN.2.1, ← map_mul]
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNorm_le_untiltIdealNorm
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.idealSheaf_comap_mul, map_mul]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.mul_mem_globalIdealOfSpec_mul _ _ hs₁ hs₂

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormProducts
