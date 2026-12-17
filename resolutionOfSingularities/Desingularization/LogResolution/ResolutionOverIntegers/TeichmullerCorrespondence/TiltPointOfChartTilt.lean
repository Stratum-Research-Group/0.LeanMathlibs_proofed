import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'
  refine @NoZeroDivisors.to_isDomain O _ _ ⟨fun {a b} h => ?_⟩
  have := congrArg V.v h
  rw [map_mul, map_zero, mul_eq_zero] at this
  exact this.imp (V.eq_zero a) (V.eq_zero b)
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : (b : K)⁻¹ ∈ localizationAt A q :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem mem_localizationAt_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x : K} :
    x ∈ localizationAt A q ↔ ∃ a b : A, b ∉ q ∧ x = a / b := by
  have h1 : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).1 hq.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hq.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hq.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A q a.2) (inv_mem_localizationAt hb)

variable (A : Subalgebra k K) (q : Ideal A)

noncomputable def toLocalization : A →+* localizationAt A q := (Subalgebra.inclusion (le_localizationAt A q)).toRingHom

theorem coe_toLocalization (a : A) : ((toLocalization A q a : localizationAt A q) : K) = a := rfl

theorem isLocalization_localizationAt [hq : q.IsPrime] : @IsLocalization A _ q.primeCompl (localizationAt A q) _ (toLocalization A q).toAlgebra := by
  letI := (toLocalization A q).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨(b : K)⁻¹, inv_mem_localizationAt hb⟩, Subtype.ext ?_⟩
    change (b : K) * (b : K)⁻¹ = 1
    exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem hb)
  · rintro ⟨z, hz⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hq).1 hz
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    change (a : K) / b * b = a
    exact div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)
  · intro x y h
    refine ⟨1, ?_⟩
    have : (x : K) = y := by have h' := congrArg Subtype.val h; exact h'
    rw [Subtype.ext this]

variable {B : Type u} [CommRing B]

noncomputable def liftLocalization [q.IsPrime] (g : A →+* B) (hg : ∀ y : q.primeCompl, IsUnit (g y)) : localizationAt A q →+* B :=
  letI := (toLocalization A q).toAlgebra
  haveI := isLocalization_localizationAt A q
  IsLocalization.lift (M := q.primeCompl) (S := localizationAt A q) hg

theorem liftLocalization_toLocalization [q.IsPrime] (g : A →+* B) (hg : ∀ y : q.primeCompl, IsUnit (g y)) (a : A) :
    liftLocalization A q g hg (toLocalization A q a) = g a := by
  letI := (toLocalization A q).toAlgebra
  haveI := isLocalization_localizationAt A q
  exact IsLocalization.lift_eq (M := q.primeCompl) (S := localizationAt A q) hg a

theorem liftLocalization_eq_zero_iff [hq : q.IsPrime] (g : A →+* B) (hg : ∀ y : q.primeCompl, IsUnit (g y))
    (hker : ∀ a, g a = 0 ↔ a ∈ q) (x : localizationAt A q) : liftLocalization A q g hg x = 0 ↔ ¬ IsUnitIn (localizationAt A q) (x : K) := by
  obtain ⟨a, b, hb, hx⟩ := (mem_localizationAt_iff hq).1 x.2
  have e1 : x * toLocalization A q b = toLocalization A q a := Subtype.ext (by
    change (x : K) * b = a
    rw [hx]; exact div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb))
  have e2 : liftLocalization A q g hg x * g b = g a := by
    rw [← liftLocalization_toLocalization A q g hg b, ← liftLocalization_toLocalization A q g hg a, ← map_mul, e1]
  have hu : IsUnit (g b) := hg ⟨b, hb⟩
  have e3 : liftLocalization A q g hg x = 0 ↔ a ∈ q := by
    rw [← hker, ← e2]
    exact ⟨fun h => by rw [h, zero_mul], fun h => (hu.mul_left_eq_zero).1 h⟩
  rw [e3]
  constructor
  · rintro ha ⟨-, hne, hinv⟩
    obtain ⟨c, d, hd, hcd⟩ := (mem_localizationAt_iff hq).1 hinv
    have h1 : (a : K) / b * (c / d) = 1 := by rw [← hx, ← hcd, mul_inv_cancel₀ hne]
    have h2 : ((a * c : A) : K) = ((b * d : A) : K) := by
      push_cast
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hd))] at h1
      exact h1
    have h3 : a * c = b * d := Subtype.ext h2
    have : b * d ∈ q := h3 ▸ q.mul_mem_right c ha
    exact (hq.mem_or_mem this).elim hb hd
  · intro hn
    by_contra ha
    apply hn
    have hane := coe_ne_zero_of_not_mem ha
    refine ⟨x.2, by rw [hx]; exact div_ne_zero hane (coe_ne_zero_of_not_mem hb), ?_⟩
    rw [hx, inv_div]
    exact (mem_localizationAt_iff hq).2 ⟨b, a, ha, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt
