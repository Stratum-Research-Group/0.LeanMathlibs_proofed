import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.LaurentIntegralClosure.IntegralElementsInRange
import Desingularization.FunctorialResolution.LaurentIntegralClosure.LaurentTensorHomomorphisms
import Desingularization.FunctorialResolution.LaurentIntegralClosure.SubalgebraTensorHomomorphisms
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeIntegralClosure : Prop :=
  ∀ (k : Type u) [Field k] (s : ℕ) (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)]
    [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
    (∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (b.morphism.appTop.hom x)) →
    ∀ (a : Γ(Y.variety.X, ⊤)), a ≠ 0 → ∀ (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)),
    (∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ R) →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹})
        ((integralClosure R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)).restrictScalars k) =
      (integralClosure (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)).restrictScalars k

section

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.isIntegral_of_algebraMap_range_le {L : Type u} [CommRing L] {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Algebra R₁ L] [Algebra R₂ L] (h : ∀ x : R₁, ∃ y : R₂, algebraMap R₂ L y = algebraMap R₁ L x)
    (hinj : Function.Injective (algebraMap R₂ L)) {z : L} (hz : IsIntegral R₁ z) : IsIntegral R₂ z := by
  choose g hg using h
  let g' : R₁ →+* R₂ :=
    { toFun := g
      map_one' := hinj (by rw [hg, map_one, map_one])
      map_mul' := fun x y => hinj (by rw [hg, map_mul, map_mul, hg, hg])
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun x y => hinj (by rw [hg, map_add, map_add, hg, hg]) }
  exact IsIntegral.map_of_comp_eq g' (RingHom.id L) (RingHom.ext fun x => hg x) hz

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChange_integralClosure_of_smooth {k A A' : Type u} [Field k] [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing A'] [IsDomain A']
    [Algebra k (FractionRing A)] [Algebra k (FractionRing A')]
    (hk : ∀ c : k, ∃ y : A', algebraMap k (FractionRing A') c = algebraMap A' _ y)
    (f : A →+* A') (hf : f.Smooth) (φ : FractionRing A →+* FractionRing A')
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap A' _ (f x)) (a : A') (ha : a ≠ 0) (r : ℕ)
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hR : ∀ x : A, AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) x) ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹})
        ((integralClosure R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)).restrictScalars k) =
      (integralClosure (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪
        {(algebraMap A' (FractionRing A') a)⁻¹}) R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)).restrictScalars k := by
  let A'' := Localization.Away a
  let _ : Algebra A A'' := ((algebraMap A' A'').comp f).toAlgebra
  have hsm : Algebra.Smooth A A'' := hf.comp (RingHom.Smooth.holdsForLocalizationAway (Localization.Away a) a)
  have hu : IsUnit (algebraMap A' (FractionRing A') a) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A' _)).mpr ha)
  let j : A'' →+* FractionRing A' := IsLocalization.Away.lift a hu
  have hjA : ∀ y : A', j (algebraMap A' A'' y) = algebraMap A' _ y := IsLocalization.Away.lift_eq a hu
  have hj : ∀ x : A, φ (algebraMap A _ x) = j (algebraMap A A'' x) := fun x => (hφ x).trans (hjA (f x)).symm
  have hsurj : ∀ y : A'', ∃ (n : ℕ) (c : A'), j y = algebraMap A' _ c * ((algebraMap A' (FractionRing A') a)⁻¹) ^ n := by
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
  have hloc : ∀ y : A'', ∃ m ∈ (algebraMap A' (FractionRing A')).range, m ≠ 0 ∧ m⁻¹ ∈ j.range ∧
      m * j y ∈ (algebraMap A' (FractionRing A')).range := by
    intro y
    obtain ⟨n, c, hc⟩ := hsurj y
    refine ⟨algebraMap A' (FractionRing A') (a ^ n), ⟨_, rfl⟩, ?_, ⟨IsLocalization.Away.invSelf a ^ n, ?_⟩, ⟨c, ?_⟩⟩
    · rw [map_pow]; exact pow_ne_zero _ hu.ne_zero
    · rw [map_pow, hinv, map_pow, inv_pow]
    · rw [hc, map_pow, inv_pow, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu.ne_zero), mul_one]
  have hA' : ∀ c : A', algebraMap A' (FractionRing A') c ∈ j.range := fun c => ⟨_, hjA c⟩
  have hnorm : ∀ c, (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).IsIntegralElem c → c ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).range := fun c hc =>
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_fractionTensorHom_of_isIntegral f hf φ hφ j hj hloc hA' hji hc
  let B : Set (FractionRing A') := Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
  have hB : ∀ (Rk : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)), ∀ b ∈ B, AddMonoidAlgebra.single 0 b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B Rk :=
    fun Rk b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hj3 : ∀ (Rk : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (y : A''),
      AddMonoidAlgebra.single 0 (j y) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B Rk := by
    intro Rk y
    refine (hsurj y).elim fun n hn => hn.elim fun c hc => ?_
    rw [hc]
    show AddMonoidAlgebra.singleZeroRingHom (algebraMap A' _ c * ((algebraMap A' (FractionRing A') a)⁻¹) ^ n) ∈ _
    rw [map_mul, map_pow]
    exact mul_mem (hB Rk _ (Or.inl ⟨c, rfl⟩)) (pow_mem (hB Rk _ (Or.inr rfl)) n)
  have hpsiR : ∀ (R₁ : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (Rk : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)),
      (∀ x, x ∈ R₁ → x ∈ Rk) → ∀ w, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r R₁ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B Rk := by
    intro R₁ Rk hsub w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add w₁ w₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | tmul x y =>
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul]
      exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨x, hsub _ x.2, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)⟩)) (hj3 Rk y)
  let R' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := { R.toSubsemiring with algebraMap_mem' := hR }
  have hle : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R, z ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r R').range := by
    intro z hz
    have hs : z ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R).toSubring := hz
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart at hs
    rw [Algebra.adjoin_eq_ring_closure] at hs
    refine Subring.closure_le.mpr ?_ hs
    have h1 : ∀ y : A'', _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r R' (1 ⊗ₜ y) = AddMonoidAlgebra.single 0 (j y) := fun y => by
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul, OneMemClass.coe_one, map_one, one_mul]
    rintro g (⟨c, rfl⟩ | (⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩))
    · obtain ⟨y, hy⟩ := hk c
      exact ⟨1 ⊗ₜ algebraMap A' A'' y, (h1 _).trans (congrArg (AddMonoidAlgebra.single 0) ((hjA y).trans hy.symm))⟩
    · refine ⟨⟨x, hx⟩ ⊗ₜ 1, ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul, map_one, ← AddMonoidAlgebra.one_def, mul_one]
      exact (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x).symm
    · rcases hb with ⟨y, rfl⟩ | hb
      · exact ⟨1 ⊗ₜ algebraMap A' A'' y, (h1 _).trans (congrArg (AddMonoidAlgebra.single 0) (hjA y))⟩
      · rw [Set.mem_singleton_iff.mp hb]
        exact ⟨1 ⊗ₜ IsLocalization.Away.invSelf a, (h1 _).trans (congrArg (AddMonoidAlgebra.single 0) hinv)⟩
  let ψR : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R :=
    ((AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ).comp R.val.toRingHom).codRestrict (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
      (fun x => Algebra.subset_adjoin (Or.inl ⟨x, x.2, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)⟩))
  refine le_antisymm ?_ ?_
  · refine Algebra.adjoin_le ?_
    rintro g (⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩)
    · change AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero x.coeff) ∈ _
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom]
      exact IsIntegral.map_of_comp_eq ψR (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ) rfl hx
    · exact isIntegral_algebraMap (x := (⟨_, hB R b hb⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R))
  · intro z hz
    have hz' : IsIntegral (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) z := hz
    obtain ⟨w, rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_of_isIntegral_tensor φ j hj r hji hnorm R' (X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (fun x => hle x x.2) _ hz'
    refine hpsiR _ _ (fun x hx => ?_) w
    exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.isIntegral_of_algebraMap_range_le (R₁ := R') (R₂ := R) (fun y => ⟨⟨y, y.2⟩, rfl⟩) Subtype.val_injective hx

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart : _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeIntegralClosure.{u} := by
  intro k _ s W Y _ _ _ _ b φ hφ a ha r R hR
  have := b.smooth
  have hf : (b.morphism.appTop.hom).Smooth := HasRingHomProperty.appTop (P := @AlgebraicGeometry.Smooth) b.morphism inferInstance
  have hk : ∀ c : k, ∃ y : Γ(Y.variety.X, ⊤), algebraMap k (FractionRing Γ(Y.variety.X, ⊤)) c =
      algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) y := fun c => ⟨_, rfl⟩
  have := W.variety.lft
  have := W.variety.qc
  have : IsLocallyNoetherian W.variety.X := LocallyOfFiniteType.isLocallyNoetherian W.variety.s
  have : IsNoetherianRing Γ(W.variety.X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W.variety.X⟩
  exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChange_integralClosure_of_smooth (A := Γ(W.variety.X, ⊤)) (A' := Γ(Y.variety.X, ⊤)) hk b.morphism.appTop.hom hf φ hφ a ha r R hR

end

end Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
