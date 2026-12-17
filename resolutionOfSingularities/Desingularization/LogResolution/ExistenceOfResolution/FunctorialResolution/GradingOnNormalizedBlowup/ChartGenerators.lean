import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.ChartGenerators
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {X W B : Scheme.{u}} {b : B ⟶ X} {ν : W ⟶ B} {I : X.IdealSheafData} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {U : X.affineOpens}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen (a : Γ(X, U.1)) : Γ(X, U.1) →+* Γ(X, X.basicOpen a) :=
  (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpenEquiv (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    Γ(X, X.basicOpen a) ≃+* Γ(W, (ν ≫ b) ⁻¹ᵁ X.basicOpen a) :=
  RingEquiv.ofBijective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_le_supportComplement ha))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    Γ(W, ν ⁻¹ᵁ DB.Bc a) →+* Γ(X, X.basicOpen a) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpenEquiv H ha).symm.toRingHom.comp (W.presheaf.map (homOfLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_basicOpen_le_chart DB ha)).op).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_chartRingHom (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U)
    (c : Γ(W, ν ⁻¹ᵁ DB.Bc a)) :
    (ν ≫ b).app (X.basicOpen a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c) = W.presheaf.map (homOfLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_basicOpen_le_chart DB ha)).op c := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpenEquiv H ha ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpenEquiv H ha).symm _) = _
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpenEquiv H ha).apply_symm_apply _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_injective (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h1 : W.presheaf.map (homOfLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_basicOpen_le_chart DB ha)).op c = 0 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_chartRingHom H DB ha, hc, map_zero]
  apply H.eq_zero_of_restrict_eq_zero
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_basicOpen_le_chart DB ha) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_chart_inf_le DB ha), h1, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_pullback (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U)
    (k : Γ(X, U.1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB a ((ν ≫ b).app U.1 k)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a k := by
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective H (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_le_supportComplement ha)).1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_chartRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_app (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U)
    (k : Γ(X, U.1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha (ν.app (DB.Bc a) (b.appLE U.1 (DB.Bc a) (DB.le a) k)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a k := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction_app, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_pullback]

end

section
variable {X W B : Scheme.{u}} {b : B ⟶ X} {ν : W ⟶ B} {I : X.IdealSheafData} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {U : X.affineOpens}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators (I : X.IdealSheafData) (a : Γ(X, U.1)) (v : Γ(X, X.basicOpen a)) : Set Γ(X, X.basicOpen a) :=
  Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a) ∪ {z | ∃ k ∈ I.ideal U, z = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a k * v}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pow_mul_mem_closure_chartGenerators {a : Γ(X, U.1)} {v : Γ(X, X.basicOpen a)} : ∀ n : ℕ, ∀ r ∈ I.ideal U ^ n,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a r * v ^ n ∈ Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v) := by
  intro n
  induction n with
  | zero =>
    intro r _
    rw [pow_zero, mul_one]
    exact Subring.subset_closure (Or.inl ⟨r, rfl⟩)
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr (fun r1 h1 r2 h2 => ?_) (fun x y hx hy => ?_)
    · have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a (r1 * r2) * v ^ (n + 1) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a r1 * v ^ n) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a r2 * v) := by
        rw [map_mul, pow_succ]; ring
      rw [e]
      exact Subring.mul_mem _ (ih r1 h1) (Subring.subset_closure (Or.inr ⟨r2, h2, rfl⟩))
    · rw [map_add, add_mul]; exact Subring.add_mem _ hx hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.closure_chartGenerators_le_range (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U)
    {v : Γ(X, X.basicOpen a)} (hv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a * v = 1) :
    Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha).range := by
  rw [Subring.closure_le]
  rintro z (⟨x, rfl⟩ | ⟨k, hk, rfl⟩)
  · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB a ((ν ≫ b).app U.1 x), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_pullback H DB ha x⟩
  · obtain ⟨t, ht⟩ := DB.dvd a ha k hk
    refine ⟨ν.app (DB.Bc a) t, ?_⟩
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha (ν.app (DB.Bc a) t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a k := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_app H DB ha a, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_app H DB ha k, ← map_mul, ← map_mul, ht]
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha (ν.app (DB.Bc a) t) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha (ν.app (DB.Bc a) t)) * v := by
          rw [mul_comm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a), mul_assoc, hv, mul_one]
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a k * v := by rw [e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_isIntegral (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U)
    [IsFinite ν] {v : Γ(X, X.basicOpen a)} (hv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a * v = 1) (c : Γ(W, ν ⁻¹ᵁ DB.Bc a)) :
    IsIntegral (Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c) := by
  have hfin := IsFinite.finite_app ν (DB.Bc a) (DB.aff a ha)
  letI := (ν.app (DB.Bc a)).hom.toAlgebra
  have : Module.Finite Γ(B, DB.Bc a) Γ(W, ν ⁻¹ᵁ DB.Bc a) := hfin
  have hci : (ν.app (DB.Bc a)).hom.IsIntegralElem c := Algebra.IsIntegral.isIntegral (R := Γ(B, DB.Bc a)) c
  set φ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha).comp (ν.app (DB.Bc a)).hom with hφdef
  have hφ : ∀ y, φ y ∈ Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v) := by
    intro y
    obtain ⟨n, r, hr, hy⟩ := DB.sub a ha y
    have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n * φ y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a r := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_app H DB ha a, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_app H DB ha r, ← hy, hφdef, RingHom.comp_apply, ← map_pow, ← map_mul,
        ← map_pow, ← map_mul]
    have e2 : φ y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a r * v ^ n := by
      calc φ y = φ y * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a * v) ^ n := by rw [hv, one_pow, mul_one]
        _ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n * φ y) * v ^ n := by ring
        _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a r * v ^ n := by rw [e1]
    rw [e2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pow_mul_mem_closure_chartGenerators n r hr
  have hz : φ.IsIntegralElem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c) := by
    obtain ⟨p, hp, hpc⟩ := hci
    exact ⟨p, hp, by rw [hφdef, ← Polynomial.hom_eval₂, hpc, map_zero]⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegral_of_range_le φ _ hφ _ hz

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.ChartGenerators
