import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogBlowupCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationLocalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra vk.integer K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra vk.integer K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap vk.integer A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem mem_localizationAt_of_isIntegral {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (localizationAt A p) x) : x ∈ localizationAt A p := by
  letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_not_mem m.2)]

theorem mem_normalization {A : Subalgebra vk.integer K} {x : K} : x ∈ GlobalPrincipalization.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap vk.integer A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
  mem_normalization.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem isNormal_normalization (hb : SpecLocalizationProperties vk) (A : Subalgebra vk.integer K) : IsNormal (GlobalPrincipalization.normalization A) := by
  intro x hx
  refine mem_normalization.2 (hb.normal_val.2 fun O hO hAO => ?_)
  refine hb.normal_val.1 hx O hO fun y hy => ?_
  exact hb.normal_val.1 (mem_normalization.1 hy) O hO hAO

theorem normalization_le_of_le_of_isNormal (hb : SpecLocalizationProperties vk) {A B : Subalgebra vk.integer K} (h : A ≤ B) (hB : IsNormal B) :
    GlobalPrincipalization.normalization A ≤ B := fun y hy =>
  hB y (hb.normal_val.2 fun O hO hBO => hb.normal_val.1 (mem_normalization.1 hy) O hO (h.trans hBO))

theorem normalization_mono (hb : SpecLocalizationProperties vk) {A B : Subalgebra vk.integer K} (h : A ≤ B) :
    GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization B :=
  normalization_le_of_le_of_isNormal hb (h.trans (le_normalization B)) (isNormal_normalization hb B)

theorem le_of_mem_spec {B R : Subalgebra vk.integer K} (h : R ∈ spec B) : B ≤ R := by
  obtain ⟨p, -, rfl⟩ := h; exact le_localizationAt B p

theorem isNormal_of_mem_spec {B R : Subalgebra vk.integer K} (hB : IsNormal B) (h : R ∈ spec B) : IsNormal R := by
  obtain ⟨p, hp, rfl⟩ := h; exact mem_localizationAt_of_isIntegral hp hB

theorem isNormal_of_mem_spec_normalization (hb : SpecLocalizationProperties vk) {B R : Subalgebra vk.integer K} (h : R ∈ spec (GlobalPrincipalization.normalization B)) :
    IsNormal R := isNormal_of_mem_spec (isNormal_normalization hb B) h

theorem isUnitIn_of_dominates {R'' R' : Subalgebra vk.integer K} (hd : Dominates R' R'') {x : K} (hx : x ∈ R'')
    (hu : IsUnitIn R' x) : IsUnitIn R'' x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hu

theorem isUnitIn_iff_valuation_eq_one {w : SeminormPoint vk K} {X : Subalgebra vk.integer K} (c : w.HasCenter X) {x : K} (hx : x ∈ X) :
    IsUnitIn X x ↔ w.v x = 1 := by
  have h1 := (c.2 x hx).1
  have h2 := (c.2 x hx).2
  constructor
  · intro hu; by_contra hne; exact (h2.1 (lt_of_le_of_ne h1 hne)) hu
  · intro he; by_contra hn; have := h2.2 hn; rw [he] at this; exact lt_irrefl _ this

theorem isLocalRing_of_hasCenter {w : SeminormPoint vk K} {X : Subalgebra vk.integer K} (c : w.HasCenter X) : IsLocalSubalgebra X := by
  intro x hx
  by_cases hu : IsUnitIn X x
  · exact Or.inl hu
  · right
    have hlt : w.v x < 1 := (c.2 x hx).2.2 hu
    have h1x : (1 : K) - x ∈ X := sub_mem (one_mem _) hx
    have hadd := w.add x (c.1 hx) (1 - x) (c.1 h1x)
    rw [add_sub_cancel, w.one] at hadd
    have : ¬ w.v (1 - x) < 1 := fun h => by
      have := max_lt hlt h; linarith
    exact by_contra fun hn => this ((c.2 _ h1x).2.2 hn)

theorem dominates_of_hasCenter {w : SeminormPoint vk K} {U X Y : Subalgebra vk.integer K} (hX : X ∈ spec U) (hU : U ≤ Y)
    (cX : w.HasCenter X) (cY : w.HasCenter Y) : Dominates Y X := by
  obtain ⟨p, hp, rfl⟩ := hX
  have hle : localizationAt U p ≤ Y := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hp).1 hx
    have hbX := isUnitIn_localizationAt hb
    have hv : w.v (b : K) = 1 := (isUnitIn_iff_valuation_eq_one cX hbX.1).1 hbX
    have hbY : IsUnitIn Y (b : K) := (isUnitIn_iff_valuation_eq_one cY (hU b.2)).2 hv
    rw [div_eq_mul_inv]; exact mul_mem (hU a.2) hbY.2.2
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => hf.2 ?_⟩⟩
  exact (isUnitIn_iff_valuation_eq_one cX hf.1).2 ((isUnitIn_iff_valuation_eq_one cY (hle hf.1)).1 hu)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationLocalization
