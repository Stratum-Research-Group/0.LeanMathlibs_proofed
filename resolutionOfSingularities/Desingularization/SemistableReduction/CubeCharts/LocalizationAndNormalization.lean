import Desingularization.SemistableReduction.CubeCharts.ProductCubeProperties
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
namespace Desingularization.SemistableReduction.CubeTranslations.NormalizationOfCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ Desingularization.LogRegularModels.localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem mem_localizationAt_of_isIntegral {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (Desingularization.LogRegularModels.localizationAt A p) x) : x ∈ Desingularization.LogRegularModels.localizationAt A p := by
  letI : Algebra A (Desingularization.LogRegularModels.localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  haveI : IsScalarTower A (Desingularization.LogRegularModels.localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization p.primeCompl (Desingularization.LogRegularModels.localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt_iff hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_not_mem m.2)]

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem isNormal_normalization (hb : SubalgebraSpectrumProperties k) (A : Subalgebra k K) : IsNormal (Desingularization.LogRegularModels.normalization A) := by
  intro x hx
  refine mem_normalization_iff.2 (hb.normal_val.2 fun O hO hAO => ?_)
  refine hb.normal_val.1 hx O hO fun y hy => ?_
  exact hb.normal_val.1 (mem_normalization_iff.1 hy) O hO hAO

theorem normalization_le (hb : SubalgebraSpectrumProperties k) {A B : Subalgebra k K} (h : A ≤ B) (hB : IsNormal B) :
    Desingularization.LogRegularModels.normalization A ≤ B := fun y hy =>
  hB y (hb.normal_val.2 fun O hO hBO => hb.normal_val.1 (mem_normalization_iff.1 hy) O hO (h.trans hBO))

theorem normalization_mono (hb : SubalgebraSpectrumProperties k) {A B : Subalgebra k K} (h : A ≤ B) :
    Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization B :=
  normalization_le hb (h.trans (le_normalization B)) (isNormal_normalization hb B)

theorem le_of_mem_spec {B R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec B) : B ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt B p

theorem isNormal_of_mem_spec {B R : Subalgebra k K} (hB : IsNormal B) (h : R ∈ Desingularization.LogRegularModels.spec B) : IsNormal R := by
  obtain ⟨p, hp, rfl⟩ := h
  exact mem_localizationAt_of_isIntegral hp hB

theorem isNormal_of_mem_spec_normalization (hb : SubalgebraSpectrumProperties k) {B R : Subalgebra k K}
    (h : R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization B)) :
    IsNormal R := isNormal_of_mem_spec (isNormal_normalization hb B) h

theorem isUnitIn_of_dominates {R'' R' : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates R' R'') {x : K} (hx : x ∈ R'')
    (hu : Desingularization.LogRegularModels.IsUnitIn R' x) : Desingularization.LogRegularModels.IsUnitIn R'' x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hu

theorem isUnitIn_iff_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} {X : Subalgebra k K} (c : w.HasCenter X) {x : K} (hx : x ∈ X) :
    Desingularization.LogRegularModels.IsUnitIn X x ↔ w.v x = 1 := by
  have h1 := (c.2 x hx).1
  have h2 := (c.2 x hx).2
  constructor
  · intro hu
    by_contra hne
    exact (h2.1 (lt_of_le_of_ne h1 hne)) hu
  · intro he
    by_contra hn
    have := h2.2 hn
    rw [he] at this
    exact lt_irrefl _ this

theorem isLocalSubalgebra_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} {X : Subalgebra k K} (c : w.HasCenter X) : IsLocalSubalgebra X := by
  intro x hx
  by_cases hu : Desingularization.LogRegularModels.IsUnitIn X x
  · exact Or.inl hu
  · right
    have hlt : w.v x < 1 := (c.2 x hx).2.2 hu
    have h1x : (1 : K) - x ∈ X := sub_mem (one_mem _) hx
    have hadd := w.add x (c.1 hx) (1 - x) (c.1 h1x)
    rw [add_sub_cancel, w.one] at hadd
    have : ¬ w.v (1 - x) < 1 := fun h => by
      have := max_lt hlt h
      linarith
    exact by_contra fun hn => this ((c.2 _ h1x).2.2 hn)

theorem dominates_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} {U X Y : Subalgebra k K} (hX : X ∈ Desingularization.LogRegularModels.spec U) (hU : U ≤ Y)
    (cX : w.HasCenter X) (cY : w.HasCenter Y) : Desingularization.LogRegularModels.Dominates Y X := by
  obtain ⟨p, hp, rfl⟩ := hX
  have hle : Desingularization.LogRegularModels.localizationAt U p ≤ Y := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    have hbX := isUnitIn_localizationAt hb
    have hv : w.v (b : K) = 1 := (isUnitIn_iff_of_hasCenter cX hbX.1).1 hbX
    have hbY : Desingularization.LogRegularModels.IsUnitIn Y (b : K) := (isUnitIn_iff_of_hasCenter cY (hU b.2)).2 hv
    rw [div_eq_mul_inv]
    exact mul_mem (hU a.2) hbY.2.2
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => hf.2 ?_⟩⟩
  exact (isUnitIn_iff_of_hasCenter cX hf.1).2 ((isUnitIn_iff_of_hasCenter cY (hle hf.1)).1 hu)

end
end Desingularization.SemistableReduction.CubeTranslations.NormalizationOfCharts
