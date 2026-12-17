import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvalAtUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHomSupplement
open scoped BigOperators
section
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

variable (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)] {A : Subalgebra k K'} (f : A →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_eq_div {x : K'} (hx : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f).R) (a b : A) (hb : f b ≠ 0) (hab : x = a / b) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f).η ⟨x, hx⟩ = f a / f b :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.exists_algHom_localizationAt_ker f).choose_spec.1 ⟨x, hx⟩ a b hb hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_seminorm_eq_untiltFieldNorm_div {x : K'} (hx : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f).R) (a b : A) (hb : f b ≠ 0) (hab : x = a / b) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f).seminorm x = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f a / f b) : ℝ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hx]
  exact congrArg (fun z => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ z : ℝ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_eq_div ξ hξ f hx a b hb hab)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_eq_of_le {A' : Subalgebra k K'} (hAA : A ≤ A') (e : A' →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)
    (hf : ∀ a : A, f a = e ⟨a, hAA a.2⟩) {x : K'} (hx : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f).R) (hx' : x ∈ A') :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f).η ⟨x, hx⟩ = e ⟨x, hx'⟩ := by
  have hqp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨a, b, hb, hab⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hqp).1 hx
  have hfb : f b ≠ 0 := fun h => hb (RingHom.mem_ker.2 h)
  have hb0 : (b : K') ≠ 0 := fun h => hfb (by rw [show b = 0 from Subtype.ext h, map_zero])
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_eq_div ξ hξ f hx a b hfb hab]
  show f a / f b = e ⟨x, hx'⟩
  rw [div_eq_iff hfb, hf, hf, ← map_mul]
  congr 1
  apply Subtype.ext
  show (a : K') = x * b
  rw [hab, div_mul_cancel₀ _ hb0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.untiltFieldNorm_one (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ 1 = 1 := by
  obtain ⟨-, -, hmul, -, hz, -⟩ := hCy ξ hξ'
  have h1 := hmul 1 1
  rw [mul_one] at h1
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ 1 ≠ 0 := fun h => one_ne_zero ((hz 1).1 h)
  exact (mul_eq_left₀ h0).1 h1.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.exists_prime_isCenterOf_ofAlgHom (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hle : ∀ a : A, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f a) ≤ 1) :
    ∃ m : Ideal A, m.IsPrime ∧ RingHom.ker f ≤ m ∧ (∀ a, a ∈ m ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f a) < 1) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A m) := by
  obtain ⟨-, -, hmul, hadd, hz, -⟩ := hCy ξ hξ
  have hn1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.untiltFieldNorm_one ξ hξ hCy
  let m : Ideal A :=
    { carrier := {a | _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f a) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact lt_of_le_of_lt (hadd _ _) (max_lt ha hb)
      zero_mem' := by
        simp only [Set.mem_setOf_eq, map_zero]
        rw [(hz 0).2 rfl]; exact zero_lt_one
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        rw [hmul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left bot_le (hle c)) ha }
  have hmem : ∀ a, a ∈ m ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f a) < 1 := fun _ => Iff.rfl
  have hmp : m.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 ?_, fun {a b} hab => ?_⟩
    · rw [hmem, map_one, hn1]; exact lt_irrefl _
    · rw [hmem, map_mul, hmul] at hab
      by_contra h
      rw [not_or, hmem, hmem, not_lt, not_lt] at h
      have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f a) = 1 := le_antisymm (hle a) h.1
      have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f b) = 1 := le_antisymm (hle b) h.2
      rw [h1, h2, one_mul] at hab
      exact lt_irrefl _ hab
  have hqm : RingHom.ker f ≤ m := fun a ha => by
    rw [hmem, RingHom.mem_ker.1 ha, (hz 0).2 rfl]; exact zero_lt_one
  have hnm : ∀ b, b ∉ m → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f b) = 1 := fun b hb =>
    le_antisymm (hle b) (not_lt.1 ((hmem b).not.1 hb))
  refine ⟨m, hmp, hqm, hmem, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.localizationAt_le_localizationAt_of_le hqm, fun x hx => ?_⟩
  obtain ⟨a, b, hb, hx'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hmp).1 hx
  have hxQ : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f).R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.localizationAt_le_localizationAt_of_le hqm hx
  have hfb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f b) = 1 := hnm b hb
  have hfb0 : f b ≠ 0 := fun h => by rw [h, (hz 0).2 rfl] at hfb; exact zero_ne_one hfb
  have hv : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ f).seminorm x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f a) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_seminorm_eq_untiltFieldNorm_div ξ hξ f hxQ a b hfb0 hx']
    congr 1
    have h := hmul (f a / f b) (f b)
    rw [div_mul_cancel₀ _ hfb0, hfb, mul_one] at h
    exact h.symm
  rw [hv, NNReal.coe_le_one, NNReal.coe_lt_one, hx', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isUnitIn_div_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hb), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hmp,
    not_not]
  exact ⟨hle a, (hmem a).symm⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHomSupplement
