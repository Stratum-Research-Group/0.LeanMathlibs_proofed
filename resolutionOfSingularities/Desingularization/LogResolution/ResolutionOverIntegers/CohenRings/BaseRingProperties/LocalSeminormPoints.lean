import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.BaseRingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.KunzRegularityLogCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.SeminormPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
variable {R : Subalgebra k K} (ev : R →+* UntiltRing V ξ)
include hξ

theorem ker_isPrime : (RingHom.ker ev).IsPrime := by
  have : IsDomain (UntiltRing V ξ) := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.1
  exact RingHom.ker_isPrime ev

theorem exists_mul_eq_of_mem_localizationAt {x : K} (hx : x ∈ localizationAt R (RingHom.ker ev)) : ∃ a b : R, ev b ≠ 0 ∧ x * b = a := by
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt (ker_isPrime V hξ ev)).1 hx
  exact ⟨a, b, hb, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem hb)⟩

theorem exists_localSeminorm_eq_untiltFieldNorm : ∃ (E : localizationAt R (RingHom.ker ev) →+* UntiltField V ξ) (w : LocalSeminorm k K),
    (∀ (a : R) h, E ⟨a, h⟩ = algebraMap _ _ (ev a)) ∧ w.R = localizationAt R (RingHom.ker ev) ∧
      ∀ x : localizationAt R (RingHom.ker ev), w.v x = untiltFieldNorm V ξ (E x) := by
  have hC := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have : IsDomain (UntiltRing V ξ) := (hC ξ hξ).2.1
  have hq := ker_isPrime V hξ ev
  have hle := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt R (RingHom.ker ev)
  let _ : Algebra R (localizationAt R (RingHom.ker ev)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt R (RingHom.ker ev)) (RingHom.ker ev) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hq hle
  have hinj := IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ)
  have hu : ∀ y : (RingHom.ker ev).primeCompl, IsUnit (((algebraMap _ (UntiltField V ξ)).comp ev) y) := fun y =>
    isUnit_iff_ne_zero.2 fun h => y.2 (hinj (h.trans (map_zero _).symm))
  let E : localizationAt R (RingHom.ker ev) →+* UntiltField V ξ := IsLocalization.lift (M := (RingHom.ker ev).primeCompl) hu
  have hE : ∀ (a : R) h, E ⟨a, h⟩ = algebraMap _ _ (ev a) := fun a h => IsLocalization.lift_eq hu a
  let P : UntiltPoint V k K (Fin.elim0 : Fin 0 → k) :=
    { ξ := ξ, dist := hξ, R := localizationAt R (RingHom.ker ev), η := E
      ker := fun x => by
        refine ⟨fun h hu => ?_, fun hn => ?_⟩
        · have e : x * ⟨_, hu.2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hu.2.1)
          have := congrArg E e
          rw [map_mul, h, zero_mul, map_one] at this
          exact zero_ne_one this
        · by_contra h0
          obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt V hξ ev x.2
          have e1 : x * ⟨b, hle b.2⟩ = ⟨a, hle a.2⟩ := Subtype.ext e
          have e2 := congrArg E e1
          rw [map_mul, hE, hE] at e2
          have ha : a ∉ RingHom.ker ev := fun h => by
            rw [show ev a = 0 from h, map_zero] at e2
            exact mul_ne_zero h0 (fun h => hb (hinj (h.trans (map_zero _).symm))) e2
          have hx0 : (x : K) ≠ 0 := fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem ha (by rw [← e, h, zero_mul])
          refine hn ⟨x.2, hx0, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt hq).2 ⟨b, a, ha, ?_⟩⟩
          rw [← e]; have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem (q := RingHom.ker ev) hb; field_simp
      adm := fun i => i.elim0
      bdd := fun c => by
        have : E (algebraMap k _ c) = algebraMap _ _ (ev (algebraMap k R c)) := hE (algebraMap k R c) _
        rw [this, (hC ξ hξ).2.2.2.2.2.1]; exact untiltRingNorm_le_one V hξ _ }
  exact ⟨E, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hC P, hE, rfl, fun x => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.seminorm_eq_untiltFieldNorm P x.2⟩

theorem exists_localSeminorm_point_eq_localizationAt : ∃ w : LocalSeminorm k K, w.R = localizationAt R (RingHom.ker ev) ∧ R ≤ w.R ∧ ∀ a : R, w.v a = untiltRingNorm V ξ (ev a) := by
  obtain ⟨E, w, hE, hw, hv⟩ := exists_localSeminorm_eq_untiltFieldNorm V hξ ev
  refine ⟨w, hw, hw ▸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt _ _, fun a => ?_⟩
  rw [hv ⟨a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt _ _ a.2⟩, hE, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.2.2.2.2.1]

variable {w : LocalSeminorm k K} (hR : R ≤ w.R) (hw : ∀ a : R, w.v a = untiltRingNorm V ξ (ev a))
include hR hw

theorem toFun_ne_zero_of_eval_ne_zero {b : R} (hb : ev b ≠ 0) : w.v b ≠ 0 := by
  rw [hw]; exact_mod_cast fun h => hb ((untiltRingNorm_eq_zero_iff V hξ _).1 h)

theorem localizationAt_le_point : localizationAt R (RingHom.ker ev) ≤ w.R := fun x hx => by
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt (ker_isPrime V hξ ev)).1 hx
  have hu : IsUnitIn w.R b := by
    by_contra h; exact toFun_ne_zero_of_eval_ne_zero V hξ ev hR hw hb ((w.supp _ (hR b.2)).2 h)
  rw [div_eq_mul_inv]; exact w.R.mul_mem (hR a.2) hu.2.2

theorem toFun_mul_untiltRingNorm_eq {x : K} (hx : x ∈ localizationAt R (RingHom.ker ev)) {a b : R} (e : x * b = a) :
    w.v x * untiltRingNorm V ξ (ev b) = untiltRingNorm V ξ (ev a) := by
  rw [← hw, ← hw, ← e, w.mul _ (localizationAt_le_point V hξ ev hR hw hx) _ (hR b.2)]

theorem toFun_eq_of_mem_localizationAt {w' : LocalSeminorm k K} (hR' : R ≤ w'.R) (hw' : ∀ a : R, w'.v a = untiltRingNorm V ξ (ev a)) {x : K}
    (hx : x ∈ localizationAt R (RingHom.ker ev)) : w.v x = w'.v x := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt V hξ ev hx
  have h0 : (untiltRingNorm V ξ (ev b) : ℝ) ≠ 0 := hw b ▸ toFun_ne_zero_of_eval_ne_zero V hξ ev hR hw hb
  exact mul_right_cancel₀ h0 ((toFun_mul_untiltRingNorm_eq V hξ ev hR hw hx e).trans (toFun_mul_untiltRingNorm_eq V hξ ev hR' hw' hx e).symm)

theorem toFun_eq_untiltRingNorm_extension {B : Subalgebra k K} (hB : R ≤ B) (η : B →+* UntiltRing V ξ) (hη : ∀ (a : R) h, η ⟨a, h⟩ = ev a) (x : B)
    (hx : (x : K) ∈ localizationAt R (RingHom.ker ev)) : w.v x = untiltRingNorm V ξ (η x) := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt V hξ ev hx
  have h0 : (untiltRingNorm V ξ (ev b) : ℝ) ≠ 0 := hw b ▸ toFun_ne_zero_of_eval_ne_zero V hξ ev hR hw hb
  refine mul_right_cancel₀ h0 ((toFun_mul_untiltRingNorm_eq V hξ ev hR hw hx e).trans ?_)
  rw [← NNReal.coe_mul, ← hη b (hB b.2), ← hη a (hB a.2), ← untiltRingNorm_mul V hξ, ← map_mul]
  congr 3; exact Subtype.ext e.symm

theorem isUnitIn_of_toFun_ne_zero {x : K} (hx : x ∈ localizationAt R (RingHom.ker ev)) (h : w.v x ≠ 0) : IsUnitIn (localizationAt R (RingHom.ker ev)) x := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt V hξ ev hx
  have ha : a ∉ RingHom.ker ev := fun h0 => by
    have := toFun_mul_untiltRingNorm_eq V hξ ev hR hw hx e
    rw [show ev a = 0 from h0, (untiltRingNorm_eq_zero_iff V hξ 0).2 rfl, ← hw] at this
    exact mul_ne_zero h (toFun_ne_zero_of_eval_ne_zero V hξ ev hR hw hb) this
  have hx0 : x ≠ 0 := fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem ha (by rw [← e, h, zero_mul])
  refine ⟨hx, hx0, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt (ker_isPrime V hξ ev)).2 ⟨b, a, ha, ?_⟩⟩
  rw [← e]; have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem (q := RingHom.ker ev) hb; field_simp

theorem exists_ringHom_untiltRing_of_le_localizationAt {B : Subalgebra k K} (hBq : B ≤ localizationAt R (RingHom.ker ev)) (h1 : ∀ x ∈ B, w.v x ≤ 1) :
    ∃ η : B →+* UntiltRing V ξ, ∀ (a : R) h, η ⟨a, h⟩ = ev a := by
  obtain ⟨E, w₀, hE, hw₀, hv⟩ := exists_localSeminorm_eq_untiltFieldNorm V hξ ev
  have hC := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  have hinj := IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ)
  let f : B →+* UntiltField V ξ := E.comp (Subalgebra.inclusion hBq).toRingHom
  have hf : ∀ x, f x ∈ (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).range := fun x => hC.2.2.2.2.2.2 _ |>.1 (by
    have e := toFun_eq_of_mem_localizationAt V hξ ev hR hw (w' := w₀) (hw₀ ▸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt _ _) (fun a => by
      rw [hv ⟨a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt _ _ a.2⟩, hE, hC.2.2.2.2.2.1]) (hBq x.2)
    have := h1 x x.2
    rw [e, hv ⟨x, hBq x.2⟩] at this
    exact_mod_cast this)
  let e := RingEquiv.ofBijective (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  refine ⟨e.symm.toRingHom.comp (f.codRestrict _ hf), fun a h => e.injective ?_⟩
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  exact Subtype.ext (hE a _)

omit hR hw in
theorem extension_eq_of_mem_localizationAt {B B' : Subalgebra k K} (hB : R ≤ B) (hB' : R ≤ B') (η : B →+* UntiltRing V ξ) (η' : B' →+* UntiltRing V ξ)
    (hη : ∀ (a : R) h, η ⟨a, h⟩ = ev a) (hη' : ∀ (a : R) h, η' ⟨a, h⟩ = ev a) {x : K} (h : x ∈ B) (h' : x ∈ B')
    (hx : x ∈ localizationAt R (RingHom.ker ev)) : η ⟨x, h⟩ = η' ⟨x, h'⟩ := by
  have : IsDomain (UntiltRing V ξ) := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.1
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt V hξ ev hx
  refine mul_right_cancel₀ hb ?_
  have e1 : η ⟨x, h⟩ * ev b = ev a := by
    rw [← hη b (hB b.2), ← hη a (hB a.2), ← map_mul]; congr 1; exact Subtype.ext e
  have e2 : η' ⟨x, h'⟩ * ev b = ev a := by
    rw [← hη' b (hB' b.2), ← hη' a (hB' a.2), ← map_mul]; congr 1; exact Subtype.ext e
  rw [e1, e2]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.SeminormPoints
