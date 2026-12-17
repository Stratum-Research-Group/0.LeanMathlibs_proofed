import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentIntegralClosure.InjectiveTensorMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeFlat : Prop :=
  ∀ (k : Type u) [Field k] (s : ℕ) (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)]
    [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
    (∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (b.morphism.appTop.hom x)) →
    ∀ (a : Γ(Y.variety.X, ⊤)), a ≠ 0 → ∀ (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)),
    (∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ R) →
    ∃ ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
          {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R,
      (∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
          {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r).coeff)) ∧ ψ.Flat

section

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom {K K' : Type u} [Field K] [Field K'] (φ : K →+* K') {r : ℕ} (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ f :=
  AddMonoidAlgebra.coeff_injective (by
    ext n
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    rfl)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_flat_baseChange_laurentChart {k A A' : Type u} [Field k] [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
    [Algebra k (FractionRing A)] [Algebra k (FractionRing A')]
    (hk : ∀ c : k, ∃ y : A', algebraMap k (FractionRing A') c = algebraMap A' _ y)
    (f : A →+* A') (hf : f.Flat) (φ : FractionRing A →+* FractionRing A')
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap A' _ (f x)) (a : A') (ha : a ≠ 0) (r : ℕ)
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hR : ∀ x : A, AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) x) ∈ R) :
    ∃ ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) R,
      (∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪
          {(algebraMap A' (FractionRing A') a)⁻¹}) R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r).coeff)) ∧ ψ.Flat := by
  let A'' := Localization.Away a
  let _ : Algebra A A'' := ((algebraMap A' A'').comp f).toAlgebra
  have hloc : (algebraMap A' A'').Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hfl : Module.Flat A A'' := RingHom.Flat.comp hf hloc
  have hu : IsUnit (algebraMap A' (FractionRing A') a) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A' _)).mpr ha)
  let j : A'' →+* FractionRing A' := IsLocalization.Away.lift a hu
  have hjA : ∀ y : A', j (algebraMap A' A'' y) = algebraMap A' _ y := IsLocalization.Away.lift_eq a hu
  have hj : ∀ x : A, φ (algebraMap A _ x) = j (algebraMap A A'' x) :=
    fun x => (hφ x).trans (hjA (f x)).symm
  have hsurj : ∀ y : A'', ∃ (n : ℕ) (c : A'),
      j y = algebraMap A' _ c * ((algebraMap A' (FractionRing A') a)⁻¹) ^ n := by
    intro y
    refine (IsLocalization.Away.surj a y).elim fun n hn => hn.elim fun c hc => ⟨n, c, ?_⟩
    have h1 := congrArg j hc
    rw [map_mul, map_pow, hjA, hjA] at h1
    rw [← h1, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu.ne_zero), mul_one]
  have hji : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine (IsLocalization.Away.surj a y).elim fun n hn => hn.elim fun c hc => ?_
    have h1 := congrArg j hc
    rw [map_mul, hy, zero_mul, hjA] at h1
    have hc0 : c = 0 := (map_eq_zero_iff _ (IsFractionRing.injective A' _)).mp h1.symm
    rw [hc0, map_zero] at hc
    exact (IsUnit.mul_left_eq_zero (IsUnit.pow n (IsLocalization.Away.algebraMap_isUnit a))).mp hc
  have hinv : j (IsLocalization.Away.invSelf a) = (algebraMap A' (FractionRing A') a)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hjA, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  let B : Set (FractionRing A') :=
    Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
  let R' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := { R.toSubsemiring with algebraMap_mem' := hR }
  have hmem : ∀ x ∈ R, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := fun x hx =>
    Algebra.subset_adjoin (Or.inl ⟨x, hx, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x⟩)
  have hB : ∀ b ∈ B, AddMonoidAlgebra.single 0 b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := fun b hb =>
    Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hj3 : ∀ y : A'', AddMonoidAlgebra.single 0 (j y) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := by
    intro y
    refine (hsurj y).elim fun n hn => hn.elim fun c hc => ?_
    rw [hc]
    show AddMonoidAlgebra.singleZeroRingHom
      (algebraMap A' _ c * ((algebraMap A' (FractionRing A') a)⁻¹) ^ n) ∈ _
    rw [map_mul, map_pow]
    exact mul_mem (hB _ (Or.inl ⟨c, rfl⟩)) (pow_mem (hB _ (Or.inr rfl)) n)
  let ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R :=
    ((AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ).comp R.val.toRingHom).codRestrict (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
      (fun x => hmem x x.2)
  refine ⟨ψ, fun x => show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x.1 = _ from
    (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x.1).symm, ?_⟩
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.flat_of_tensor_description φ j hj hji r R' (ι₀ := R.val.toRingHom) Subtype.val_injective
    (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun h => h.elim fun y hy => hy ▸ y.2⟩)
    (σ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R).val.toRingHom) Subtype.val_injective ?_
    (fun x hx => ⟨⟨_, hmem x hx⟩, rfl⟩) (fun y => ⟨⟨_, hj3 y⟩, rfl⟩) ψ (fun _ => rfl)
  intro s
  have hs : (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R).toSubring := s.2
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart at hs
  rw [Algebra.adjoin_eq_ring_closure] at hs
  refine Subring.closure_le.mpr ?_ hs
  rintro g (⟨c, rfl⟩ | (⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩))
  · exact (hk c).elim fun y hy => Subring.subset_closure
      (Or.inr ⟨algebraMap A' A'' y, congrArg (AddMonoidAlgebra.single 0) ((hjA y).trans hy.symm)⟩)
  · exact Subring.subset_closure (Or.inl ⟨x, hx, (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x).symm⟩)
  · refine Subring.subset_closure (Or.inr ?_)
    rcases hb with ⟨y, rfl⟩ | hb
    · exact ⟨algebraMap A' A'' y, congrArg (AddMonoidAlgebra.single 0) (hjA y)⟩
    · rw [Set.mem_singleton_iff.mp hb]
      exact ⟨IsLocalization.Away.invSelf a, congrArg (AddMonoidAlgebra.single 0) hinv⟩

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_laurentChart_flat : _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeFlat.{u} := by
  intro k _ s W Y _ _ _ _ b φ hφ a ha r R hR
  have := b.smooth
  have hf : (b.morphism.appTop.hom).Flat :=
    HasRingHomProperty.appTop (P := @AlgebraicGeometry.Flat) b.morphism inferInstance
  have hk : ∀ c : k, ∃ y : Γ(Y.variety.X, ⊤), algebraMap k (FractionRing Γ(Y.variety.X, ⊤)) c =
      algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) y := fun c => ⟨_, rfl⟩
  exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_flat_baseChange_laurentChart (A := Γ(W.variety.X, ⊤)) (A' := Γ(Y.variety.X, ⊤)) hk b.morphism.appTop.hom hf φ hφ a ha r R hR

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
