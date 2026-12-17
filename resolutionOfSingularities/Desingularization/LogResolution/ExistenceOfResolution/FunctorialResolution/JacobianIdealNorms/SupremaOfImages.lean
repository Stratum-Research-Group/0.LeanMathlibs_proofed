import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.SupremaOfImages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {R : Type*} [CommRing R] (ν : R → ℝ) (hadd : ∀ a b, ν (a + b) ≤ max (ν a) (ν b))
  (hmul : ∀ a b, ν (a * b) = ν a * ν b) (h0 : ∀ a, 0 ≤ ν a) (h1 : ∀ a, ν a ≤ 1) (hz : ν 0 = 0)

include h1 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image (A : Set R) : BddAbove (ν '' A) := ⟨1, by rintro _ ⟨y, -, rfl⟩; exact h1 y⟩

include h0 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg (A : Set R) : 0 ≤ sSup (ν '' A) :=
  Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact h0 y)

include hadd hmul h0 h1 hz in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_span (G : Set R) : sSup (ν '' (Ideal.span G : Set R)) = sSup (ν '' G) := by
  apply le_antisymm
  · refine Real.sSup_le ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 G)
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ Ideal.span G := hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx => exact le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image ν h1 G) ⟨x, hx, rfl⟩
    | zero => rw [hz]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 G
    | add x z _ _ hx hz' => exact (hadd x z).trans (max_le hx hz')
    | smul a x _ hx =>
      rw [smul_eq_mul, hmul]
      exact (mul_le_of_le_one_left (h0 x) (h1 a)).trans hx
  · refine Real.sSup_le ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 _)
    rintro _ ⟨y, hy, rfl⟩
    exact le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image ν h1 _) ⟨y, Ideal.subset_span hy, rfl⟩

include h0 h1 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_union (A B : Set R) :
    sSup (ν '' (A ∪ B)) = max (sSup (ν '' A)) (sSup (ν '' B)) := by
  apply le_antisymm
  · refine Real.sSup_le ?_ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 A).trans (le_max_left _ _))
    rintro _ ⟨y, hy | hy, rfl⟩
    · exact (le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image ν h1 A) ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    · exact (le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image ν h1 B) ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  · refine max_le (Real.sSup_le ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 _))
      (Real.sSup_le ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 _))
    · rintro _ ⟨y, hy, rfl⟩; exact le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image ν h1 _) ⟨y, Or.inl hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩; exact le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image ν h1 _) ⟨y, Or.inr hy, rfl⟩

include h0 h1 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_insert (a : R) (A : Set R) :
    sSup (ν '' insert a A) = max (ν a) (sSup (ν '' A)) := by
  rw [Set.insert_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_union ν h0 h1, Set.image_singleton, csSup_singleton]

include hmul h0 h1 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_mul_left (t : R) (A : Set R) :
    sSup (ν '' ((fun r => t * r) '' A)) = ν t * sSup (ν '' A) := by
  apply le_antisymm
  · refine Real.sSup_le ?_ (mul_nonneg (h0 t) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 A))
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image ν h1 A) ⟨y, hy, rfl⟩) (h0 t)
  · rcases (h0 t).eq_or_lt with ht | ht
    · rw [← ht, zero_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 _
    · rw [← le_div_iff₀' ht]
      refine Real.sSup_le ?_ (div_nonneg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_nonneg ν h0 _) ht.le)
      rintro _ ⟨y, hy, rfl⟩
      rw [le_div_iff₀' ht, ← hmul]
      exact le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.bddAbove_image ν h1 _) ⟨t * y, ⟨y, hy, rfl⟩, rfl⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_ultrametric (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) :
    (∀ a b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU (a + b) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU b)) ∧
    (∀ a b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU (a * b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU b) ∧
    (∀ a, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU a) ∧ (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU a ≤ 1) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU 0 = 0 := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  refine ⟨fun a b => ?_, fun a b => ?_, fun a => NNReal.coe_nonneg _, fun a => ?_, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
    rw [map_add]
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_add_le Vp _ _ _
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU a)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU b)
    rw [map_mul, ← hx, ← hy, ← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hN.2.1]
    push_cast
    rfl
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp _ _
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
    rw [map_zero, ← map_zero (Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk,
      (hN.2.2.2.2.1 0).mpr (Ideal.zero_mem _)]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) {a : Γ(V, U.1)}
    {w : WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j hU a = Ideal.Quotient.mk _ w) {ξ : WittVector p O}
    (hs : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U χ j hU a = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm
  rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp hs]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.SupremaOfImages
