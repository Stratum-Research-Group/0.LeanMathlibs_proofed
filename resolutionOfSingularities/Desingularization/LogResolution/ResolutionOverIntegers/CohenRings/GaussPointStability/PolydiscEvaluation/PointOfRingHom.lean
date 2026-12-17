import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.EvalAtUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints (isUnitIn_div_iff localizationAt_le_localizationAt_of_le)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_ringHom_localizationAt_ker_extends {A : Subalgebra k K} {L : Type u} [Field L] (f : A →+* L) :
    ∃ η : localizationAt A (RingHom.ker f) →+* L,
      (∀ (x : localizationAt A (RingHom.ker f)) (a b : A), f b ≠ 0 → (x : K) = a / b → η x = f a / f b) ∧
      (∀ x, η x = 0 ↔ ¬ IsUnitIn (localizationAt A (RingHom.ker f)) (x : K)) := by
  set p := RingHom.ker f with hpdef
  have hp : p.IsPrime := RingHom.ker_isPrime f
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have hL : IsLocalization p.primeCompl (localizationAt A p) := NormalAffineChart.isLocalization_atPrime_localizationAt hp (le_localizationAt A p)
  have hu : ∀ y : p.primeCompl, IsUnit (f y) := fun y => by
    have : f y ≠ 0 := fun h => y.2 (RingHom.mem_ker.2 h)
    exact isUnit_iff_ne_zero.2 this
  let g : localizationAt A p →+* L := IsLocalization.lift (M := p.primeCompl) (S := localizationAt A p) hu
  have hg : ∀ a : A, g (algebraMap A (localizationAt A p) a) = f a := fun a =>
    IsLocalization.lift_eq (M := p.primeCompl) (S := localizationAt A p) hu a
  have hval : ∀ (x : localizationAt A p) (a b : A), f b ≠ 0 → (x : K) = a / b → g x = f a / f b := by
    intro x a b hb hx
    have hb0 : (b : K) ≠ 0 := by
      intro h; apply hb
      have : b = 0 := Subtype.ext h
      rw [this, map_zero]
    have hm : x * algebraMap A (localizationAt A p) b = algebraMap A (localizationAt A p) a := Subtype.ext (by
      show (x : K) * b = a
      rw [hx, div_mul_cancel₀ _ hb0])
    rw [eq_div_iff hb, ← hg b, ← map_mul, hm, hg]
  refine ⟨g, hval, fun x => ?_⟩
  obtain ⟨a, b, hb, hx⟩ := (mem_localizationAt hp).1 x.2
  have hfb : f b ≠ 0 := fun h => hb (RingHom.mem_ker.2 h)
  rw [hval x a b hfb hx, hx, isUnitIn_div_iff (isUnitIn_localizationAt hb), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hp, div_eq_zero_iff,
    or_iff_left hfb, hpdef, RingHom.mem_ker, not_not]
end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ}

theorem exists_ringHom_localizationAt_ker_choose_algebraMap {A : Subalgebra k K'} {L : Type u} [Field L] (f : A →+* L) (c : k) :
    (exists_ringHom_localizationAt_ker_extends f).choose (algebraMap k (localizationAt A (RingHom.ker f)) c) = f (algebraMap k A c) := by
  rw [(exists_ringHom_localizationAt_ker_extends f).choose_spec.1 _ (algebraMap k A c) 1 (by rw [map_one]; exact one_ne_zero) (by simp), map_one, div_one]

noncomputable def pointOfRingHom (ξ : WittVector p O) (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)] {A : Subalgebra k K'}
    (f : A →+* UntiltField V ξ) (t : Fin m → k) (hadm : ∀ i, untiltFieldNorm V ξ (f (algebraMap k A (t i))) < 1)
    (hbdd : ∀ c : k, untiltFieldNorm V ξ (f (algebraMap k A c)) ≤ 1) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t :=
  ⟨ξ, hξ, localizationAt A (RingHom.ker f), (exists_ringHom_localizationAt_ker_extends f).choose, (exists_ringHom_localizationAt_ker_extends f).choose_spec.2,
    fun i => by rw [exists_ringHom_localizationAt_ker_choose_algebraMap]; exact hadm i, fun c => by rw [exists_ringHom_localizationAt_ker_choose_algebraMap]; exact hbdd c⟩

variable (ξ : WittVector p O) (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)] {A : Subalgebra k K'} (f : A →+* UntiltField V ξ)
  (t : Fin m → k) (hadm : ∀ i, untiltFieldNorm V ξ (f (algebraMap k A (t i))) < 1)
  (hbdd : ∀ c : k, untiltFieldNorm V ξ (f (algebraMap k A c)) ≤ 1)

theorem pointOfRingHom_support : (pointOfRingHom ξ hξ f t hadm hbdd).R = localizationAt A (RingHom.ker f) := rfl

theorem pointOfRingHom_eval_eq_div {x : K'} (hx : x ∈ (pointOfRingHom ξ hξ f t hadm hbdd).R) (a b : A) (hb : f b ≠ 0) (hab : x = a / b) :
    (pointOfRingHom ξ hξ f t hadm hbdd).η ⟨x, hx⟩ = f a / f b :=
  (exists_ringHom_localizationAt_ker_extends f).choose_spec.1 ⟨x, hx⟩ a b hb hab

theorem pointOfRingHom_seminorm_eq_div {x : K'} (hx : x ∈ (pointOfRingHom ξ hξ f t hadm hbdd).R) (a b : A) (hb : f b ≠ 0) (hab : x = a / b) :
    (pointOfRingHom ξ hξ f t hadm hbdd).seminorm x = (untiltFieldNorm V ξ (f a / f b) : ℝ) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  rw [dif_pos hx]
  exact congrArg (fun z => (untiltFieldNorm V ξ z : ℝ)) (pointOfRingHom_eval_eq_div ξ hξ f t hadm hbdd hx a b hb hab)

theorem pointOfRingHom_eval_eq_of_extension {A' : Subalgebra k K'} (hAA : A ≤ A') (e : A' →+* UntiltField V ξ)
    (hf : ∀ a : A, f a = e ⟨a, hAA a.2⟩) {x : K'} (hx : x ∈ (pointOfRingHom ξ hξ f t hadm hbdd).R) (hx' : x ∈ A') :
    (pointOfRingHom ξ hξ f t hadm hbdd).η ⟨x, hx⟩ = e ⟨x, hx'⟩ := by
  have hqp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt hqp).1 hx
  have hfb : f b ≠ 0 := fun h => hb (RingHom.mem_ker.2 h)
  have hb0 : (b : K') ≠ 0 := fun h => hfb (by rw [show b = 0 from Subtype.ext h, map_zero])
  rw [pointOfRingHom_eval_eq_div ξ hξ f t hadm hbdd hx a b hfb hab]
  show f a / f b = e ⟨x, hx'⟩
  rw [div_eq_iff hfb, hf, hf, ← map_mul]
  congr 1
  apply Subtype.ext
  show (a : K') = x * b
  rw [hab, div_mul_cancel₀ _ hb0]

theorem untiltFieldNorm_one (hξ' : IsDistinguished V ξ) (hCy : UntiltFieldIsValued V) : untiltFieldNorm V ξ 1 = 1 := by
  obtain ⟨-, -, hmul, -, hz, -⟩ := hCy ξ hξ'
  have h1 := hmul 1 1
  rw [mul_one] at h1
  have h0 : untiltFieldNorm V ξ 1 ≠ 0 := fun h => one_ne_zero ((hz 1).1 h)
  exact (mul_eq_left₀ h0).1 h1.symm

theorem exists_isPrime_ker_le_center_pointOfRingHom (hCy : UntiltFieldIsValued V) (hle : ∀ a : A, untiltFieldNorm V ξ (f a) ≤ 1) :
    ∃ m : Ideal A, m.IsPrime ∧ RingHom.ker f ≤ m ∧ (∀ a, a ∈ m ↔ untiltFieldNorm V ξ (f a) < 1) ∧
      IsCenter (pointOfRingHom ξ hξ f t hadm hbdd) (localizationAt A m) := by
  obtain ⟨-, -, hmul, hadd, hz, -⟩ := hCy ξ hξ
  have hn1 := untiltFieldNorm_one ξ hξ hCy
  let m : Ideal A :=
    { carrier := {a | untiltFieldNorm V ξ (f a) < 1}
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
  have hmem : ∀ a, a ∈ m ↔ untiltFieldNorm V ξ (f a) < 1 := fun _ => Iff.rfl
  have hmp : m.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 ?_, fun {a b} hab => ?_⟩
    · rw [hmem, map_one, hn1]; exact lt_irrefl _
    · rw [hmem, map_mul, hmul] at hab
      by_contra h
      rw [not_or, hmem, hmem, not_lt, not_lt] at h
      have h1 : untiltFieldNorm V ξ (f a) = 1 := le_antisymm (hle a) h.1
      have h2 : untiltFieldNorm V ξ (f b) = 1 := le_antisymm (hle b) h.2
      rw [h1, h2, one_mul] at hab
      exact lt_irrefl _ hab
  have hqm : RingHom.ker f ≤ m := fun a ha => by
    rw [hmem, RingHom.mem_ker.1 ha, (hz 0).2 rfl]; exact zero_lt_one
  have hnm : ∀ b, b ∉ m → untiltFieldNorm V ξ (f b) = 1 := fun b hb =>
    le_antisymm (hle b) (not_lt.1 ((hmem b).not.1 hb))
  refine ⟨m, hmp, hqm, hmem, localizationAt_le_localizationAt_of_le hqm, fun x hx => ?_⟩
  obtain ⟨a, b, hb, hx'⟩ := (mem_localizationAt hmp).1 hx
  have hxQ : x ∈ (pointOfRingHom ξ hξ f t hadm hbdd).R := localizationAt_le_localizationAt_of_le hqm hx
  have hfb : untiltFieldNorm V ξ (f b) = 1 := hnm b hb
  have hfb0 : f b ≠ 0 := fun h => by rw [h, (hz 0).2 rfl] at hfb; exact zero_ne_one hfb
  have hv : (pointOfRingHom ξ hξ f t hadm hbdd).seminorm x = untiltFieldNorm V ξ (f a) := by
    rw [pointOfRingHom_seminorm_eq_div ξ hξ f t hadm hbdd hxQ a b hfb0 hx']
    congr 1
    have h := hmul (f a / f b) (f b)
    rw [div_mul_cancel₀ _ hfb0, hfb, mul_one] at h
    exact h.symm
  rw [hv, NNReal.coe_le_one, NNReal.coe_lt_one, hx', isUnitIn_div_iff (isUnitIn_localizationAt hb), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hmp,
    not_not]
  exact ⟨hle a, (hmem a).symm⟩

theorem comp_inclusion_apply {A₁ A₂ : Subalgebra k K'} (hRL : A₁ ≤ A₂) {L : Type u} [Semiring L] (e : A₂ →+* L) (a : A₁) :
    (e.comp (Subalgebra.inclusion hRL).toRingHom) a = e ⟨a, hRL a.2⟩ := rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
