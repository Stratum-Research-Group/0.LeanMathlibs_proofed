import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.GradedTwist
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.TwistedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.TwistedPointSupplement
section

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.isLocalization_atPrime_localizationAt {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) :
    @IsLocalization.AtPrime A _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) _
      (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.le_localizationAt A P)).toRingHom.toAlgebra P hp := by
  let _ : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) := (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.le_localizationAt A P)).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.isUnitIn_localizationAt_of_not_mem y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {j : ℕ} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K j) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (χ : (Fin j → ℤ) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)
variable [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ)] (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R)
  (hχ : ∀ l m, χ (l + m) = χ l * χ m) (hχ0 : χ 0 = 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twist_ne_zero_of_not_mem_twistKernel {b : B} (hb : b ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twist G P χ b ≠ 0 := fun h => hb h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ :=
  letI : Algebra B (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0)) :=
    (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.le_localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0))).toRingHom.toAlgebra
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.isLocalization_atPrime_localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.instIsPrimeTwistKernel G P χ B hB hBP hχ hχ0)
  IsLocalization.lift (M := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0).primeCompl)
    (g := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistAlgHom G P χ B hB hBP hχ hχ0).toRingHom) (fun y => (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twist_ne_zero_of_not_mem_twistKernel G P χ B hB hBP hχ hχ0 y.2).isUnit)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom_apply_of_mem (b : B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom G P χ B hB hBP hχ hχ0 ⟨b, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.le_localizationAt B _ b.2⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twist G P χ b := by
  let _ : Algebra B (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0)) :=
    (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.le_localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0))).toRingHom.toAlgebra
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.isLocalization_atPrime_localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.instIsPrimeTwistKernel G P χ B hB hBP hχ hχ0)
  exact IsLocalization.lift_eq (M := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0).primeCompl) _ b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom_mul_twist_of_mul_eq (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0)) (a b : B)
    (e : (x : K) * b = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom G P χ B hB hBP hχ hχ0 x * _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twist G P χ b = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twist G P χ a := by
  have e' : x * ⟨b, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.le_localizationAt B _ b.2⟩ = ⟨a, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.le_localizationAt B _ a.2⟩ := Subtype.ext e
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom_apply_of_mem G P χ B hB hBP hχ hχ0 b, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom_apply_of_mem G P χ B hB hBP hχ hχ0 a, ← map_mul, e']

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {j : ℕ} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K j) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (χ : (Fin j → ℤ) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)
variable [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ)] (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R)
  (hχ : ∀ l m, χ (l + m) = χ l * χ m) (hχ0 : χ 0 = 1)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistAlgHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0) →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ :=
  { _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom G P χ B hB hBP hχ hχ0 with
    commutes' := fun c => by
      have e : (algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0)) c) =
          ⟨((algebraMap k B c : B) : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.le_localizationAt B _ (algebraMap k B c).2⟩ := Subtype.ext rfl
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom G P χ B hB hBP hχ hχ0 _ = _
      rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom_apply_of_mem, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistAlgHom_apply G P χ B hB hBP hχ hχ0]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistAlgHom G P χ B hB hBP hχ hχ0).commutes c }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom_eq_zero_iff (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom G P χ B hB hBP hχ hχ0 x = 0 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0)) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.mem_localizationAt_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.instIsPrimeTwistKernel G P χ B hB hBP hχ hχ0)).1 x.2
  have hxb : (x : K) * b = a := by rw [e, div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.coe_ne_zero_of_not_mem hb)]
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom_mul_twist_of_mul_eq G P χ B hB hBP hχ hχ0 x a b hxb
  have htb := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twist_ne_zero_of_not_mem_twistKernel G P χ B hB hBP hχ hχ0 hb
  constructor
  · intro h0 hU
    have e1 : x * ⟨(x : K)⁻¹, hU.2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hU.2.1)
    have e2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom G P χ B hB hBP hχ hχ0) e1
    rw [map_mul, map_one, h0, zero_mul] at e2
    exact zero_ne_one e2
  · intro hnU
    by_contra h0
    have ha : a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0 := by
      intro ha
      apply h0
      have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twist G P χ a = 0 := (RingHom.mem_ker).1 ha
      rw [e3] at key
      exact (mul_eq_zero.1 key).resolve_right htb
    apply hnU
    refine ⟨x.2, ?_, ?_⟩
    · rw [e]; exact div_ne_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.coe_ne_zero_of_not_mem ha) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.coe_ne_zero_of_not_mem hb)
    · rw [e, inv_div]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.mem_localizationAt_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.instIsPrimeTwistKernel G P χ B hB hBP hχ hχ0)).2 ⟨b, a, ha, rfl⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistedPoint : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K where
  ξ := P.ξ
  dist := P.dist
  R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.twistKernel G P χ B hB hBP hχ hχ0)
  η := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistAlgHom G P χ B hB hBP hχ hχ0
  ker := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.LocalizedTwist.localizedTwistRingHom_eq_zero_iff G P χ B hB hBP hχ hχ0

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.TwistedPointSupplement
