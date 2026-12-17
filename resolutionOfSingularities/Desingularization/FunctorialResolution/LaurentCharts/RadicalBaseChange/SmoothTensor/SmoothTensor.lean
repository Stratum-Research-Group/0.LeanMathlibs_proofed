import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.LaurentIntegralClosure.InjectiveTensorMaps
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
namespace Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.SmoothTensor
universe u

section

open TensorProduct AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.isReduced_quotient_tensor_smooth {A S A'' : Type u} [CommRing A] [CommRing S] [Algebra A S] [CommRing A''] [Algebra A A'']
    [Algebra.Smooth A A''] (N : Ideal S) (hN : N.IsRadical) :
    IsReduced ((S ⊗[A] A'') ⧸ N.map (algebraMap S (S ⊗[A] A''))) := by
  have : IsReduced (S ⧸ N) := (Ideal.isRadical_iff_quotient_reduced N).mp hN
  have : Algebra.Smooth (S ⧸ N) ((S ⧸ N) ⊗[S] (S ⊗[A] A'')) := inferInstance
  have : IsReduced ((S ⧸ N) ⊗[S] (S ⊗[A] A'')) :=
    _root_.Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.isReduced_of_smooth (A := S ⧸ N) (B := (S ⧸ N) ⊗[S] (S ⊗[A] A''))
  exact isReduced_of_injective
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (S ⊗[A] A'') N).toRingEquiv.trans
      (Algebra.TensorProduct.comm S (S ⊗[A] A'') (S ⧸ N)).toRingEquiv) (RingEquiv.injective _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.isReduced_quotient_of_ringEquiv {A S A'' U : Type u} [CommRing A] [CommRing S] [Algebra A S] [CommRing A''] [Algebra A A'']
    [Algebra.Smooth A A''] [CommRing U] (e : S ⊗[A] A'' ≃+* U) (N : Ideal S) (hN : N.IsRadical) :
    IsReduced (U ⧸ N.map ((e : S ⊗[A] A'' →+* U).comp (algebraMap S (S ⊗[A] A'')))) := by
  have := _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.isReduced_quotient_tensor_smooth (A := A) (A'' := A'') N hN
  refine isReduced_of_injective
    (Ideal.quotientEquiv (N.map (algebraMap S (S ⊗[A] A''))) _ e ?_).symm (RingEquiv.injective _)
  rw [Ideal.map_map]

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.radical_generators_of_flat {k A A' : Type u} [Field k] [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
    [Algebra k (FractionRing A)] [Algebra k (FractionRing A')]
    (hk : ∀ c : k, ∃ y : A', algebraMap k (FractionRing A') c = algebraMap A' _ y)
    (f : A →+* A') (hf : f.Flat) (hfs : f.Smooth) (φ : FractionRing A →+* FractionRing A')
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap A' _ (f x)) (a : A') (ha : a ≠ 0) (r : ℕ)
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hR : ∀ x : A, AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) x) ∈ R)
    (I : Ideal A) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hπ : π ∈ R)
    (hrad : ∀ x ∈ R, ∀ m : ℕ, x ^ m ∈ Submodule.span R
      ((fun c => AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) c)) '' (I : Set A)) →
      x ∈ Submodule.span R {π}) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) R,
      ∀ m : ℕ, x ^ m ∈ Submodule.span
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) R)
        ((fun c => AddMonoidAlgebra.single 0 (φ (algebraMap A (FractionRing A) c))) '' (I : Set A)) →
      x ∈ Submodule.span
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) R)
        {AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ π} := by
  intro x hx m hm
  let A'' := Localization.Away a
  let _ : Algebra A A'' := ((algebraMap A' A'').comp f).toAlgebra
  have hloc : (algebraMap A' A'').Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hfl : Module.Flat A A'' := RingHom.Flat.comp hf hloc
  have hsm : Algebra.Smooth A A'' := hfs.comp (RingHom.Smooth.holdsForLocalizationAway (Localization.Away a) a)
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
  let B : Set (FractionRing A') := Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
  let R' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := { R.toSubsemiring with algebraMap_mem' := hR }
  have hmem : ∀ x ∈ R, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := fun x hx =>
    Algebra.subset_adjoin (Or.inl ⟨x, hx, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x⟩)
  have hB : ∀ b ∈ B, AddMonoidAlgebra.single 0 b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := fun b hb =>
    Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hj3 : ∀ y : A'', AddMonoidAlgebra.single 0 (j y) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := by
    intro y
    refine (hsurj y).elim fun n hn => hn.elim fun c hc => ?_
    rw [hc]
    show AddMonoidAlgebra.singleZeroRingHom (algebraMap A' _ c * ((algebraMap A' (FractionRing A') a)⁻¹) ^ n) ∈ _
    rw [map_mul, map_pow]
    exact mul_mem (hB _ (Or.inl ⟨c, rfl⟩)) (pow_mem (hB _ (Or.inr rfl)) n)
  refine (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_injective_tensor_map φ j r hj hji R').elim fun Ψ hΨ => ?_
  have hone : ∀ x : R', Ψ (x ⊗ₜ 1) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x := fun x => by
    rw [hΨ.2, map_one, ← AddMonoidAlgebra.one_def, mul_one]
  have hone' : ∀ y, Ψ (1 ⊗ₜ y) = AddMonoidAlgebra.single 0 (j y) := fun y => by
    rw [hΨ.2, OneMemClass.coe_one, map_one, one_mul]
  have hfwd : ∀ z, Ψ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul x y => rw [hΨ.2]; exact mul_mem (hmem _ x.2) (hj3 y)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  have hback : ∀ s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R, s ∈ Ψ.range := by
    intro s hs
    have hs' : s ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R).toSubring := hs
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart at hs'
    rw [Algebra.adjoin_eq_ring_closure] at hs'
    refine Subring.closure_le.mpr ?_ hs'
    rintro g (⟨c, rfl⟩ | (⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩))
    · exact (hk c).elim fun y hy =>
        ⟨1 ⊗ₜ algebraMap A' A'' y, (hone' _).trans (congrArg (AddMonoidAlgebra.single 0) ((hjA y).trans hy.symm))⟩
    · exact ⟨(⟨x, hx⟩ : R') ⊗ₜ 1, (hone _).trans (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x).symm⟩
    · rcases hb with ⟨y, rfl⟩ | hb
      · exact ⟨1 ⊗ₜ algebraMap A' A'' y, (hone' _).trans (congrArg (AddMonoidAlgebra.single 0) (hjA y))⟩
      · rw [Set.mem_singleton_iff.mp hb]
        exact ⟨1 ⊗ₜ IsLocalization.Away.invSelf a, (hone' _).trans (congrArg (AddMonoidAlgebra.single 0) hinv)⟩
  let e : R' ⊗[A] A'' ≃+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R :=
    RingEquiv.ofBijective (Ψ.codRestrict (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) hfwd)
      ⟨fun z w h => hΨ.1 (congrArg Subtype.val h), fun s => (hback s.1 s.2).elim fun z hz => ⟨z, Subtype.ext hz⟩⟩
  let g : R' →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := (e : R' ⊗[A] A'' →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R).comp (algebraMap R' (R' ⊗[A] A''))
  have hg : ∀ y : R', (g y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) :=
    fun y => hone y
  let G : Set R' := {y | ∃ c ∈ I, (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = AddMonoidAlgebra.single 0 (algebraMap A _ c)}
  let N : Ideal R' := (Ideal.span G).radical
  have hred : IsReduced (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R ⧸ N.map g) := _root_.Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.isReduced_quotient_of_ringEquiv e N (Ideal.radical_isRadical _)
  have hspan : ∀ w ∈ Ideal.span G, (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span R
      ((fun c => AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) c)) '' (I : Set A)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact hw.elim fun c hc => Submodule.subset_span ⟨c, hc.1, hc.2.symm⟩
    | zero => exact zero_mem _
    | add w v _ _ hw hv => exact add_mem hw hv
    | smul c w _ hw => exact Submodule.smul_mem _ (⟨c.1, c.2⟩ : R) hw
  have hQ : ∀ q ∈ N.map g, (q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
      {AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ π} := by
    intro q hq
    have hq' : q ∈ Ideal.span (g '' (N : Set R')) := hq
    clear hq
    induction hq' using Submodule.span_induction with
    | mem q hq0 =>
      refine hq0.elim fun n hn => ?_
      refine hn.1.elim fun p hp => ?_
      have h1 : (n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ p ∈ Submodule.span R
          ((fun c => AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) c)) '' (I : Set A)) := hspan _ hp
      have h2 := Submodule.mem_span_singleton.mp (hrad (n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) n.2 p h1)
      refine h2.elim fun c hc => ?_
      have hc' : (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * π = n := hc
      refine Submodule.mem_span_singleton.mpr ⟨⟨_, hmem c c.2⟩, ?_⟩
      show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ c * AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ π = _
      rw [← hn.2, hg, ← hc', map_mul]
    | zero => exact zero_mem _
    | add q v _ _ hq hv => exact add_mem hq hv
    | smul c q _ hq => exact Submodule.smul_mem _ c hq
  have hgen : ∀ z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
      ((fun c => AddMonoidAlgebra.single 0 (φ (algebraMap A (FractionRing A) c))) '' (I : Set A)),
      ∃ q ∈ N.map g, (q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      refine hz.elim fun c hc => ⟨g ⟨_, hR c⟩, Ideal.mem_map_of_mem g
        (Ideal.le_radical (Ideal.subset_span ⟨c, hc.1, rfl⟩)), ?_⟩
      rw [hg, ← hc.2]
      exact AddMonoidAlgebra.mapRingHom_single _ _ _
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add z w _ _ hz hw =>
      exact hz.elim fun q hq => hw.elim fun v hv => ⟨q + v, add_mem hq.1 hv.1, by
        rw [Subalgebra.coe_add, hq.2, hv.2]⟩
    | smul c z _ hz =>
      exact hz.elim fun q hq => ⟨c * q, Ideal.mul_mem_left _ c hq.1, by
        rw [Subalgebra.coe_mul, hq.2]; rfl⟩
  refine (hgen _ hm).elim fun q hq => ?_
  have hxm : (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) ^ m ∈ N.map g := by
    have : (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) ^ m = q := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hq.2.symm)
    rw [this]; exact hq.1
  have h0 : Ideal.Quotient.mk (N.map g) ⟨x, hx⟩ = 0 :=
    IsNilpotent.eq_zero ⟨m, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hxm⟩
  exact hQ _ (Ideal.Quotient.eq_zero_iff_mem.mp h0)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.RadicalBaseChange.SmoothTensor.SmoothTensor
