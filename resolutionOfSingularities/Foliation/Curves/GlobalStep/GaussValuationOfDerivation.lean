import Mathlib
import Foliation.Curves.GlobalStep.IteratedLeibnizRule

namespace Foliation.Curves.GlobalStep
open Finset GlobalStep

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
variable (δ : Derivation k A A) (μ : AddValuation A (WithTop ℤ)) (ρ : ℕ)

noncomputable def gaussTerm (f : A) (j : ℕ) : WithTop ℤ := μ ((⇑δ)^[j] f) + ((j * ρ : ℕ) : WithTop ℤ)

theorem derivation_iterate_zero (j : ℕ) : (⇑δ)^[j] (0 : A) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, _root_.map_zero]

theorem derivation_iterate_add (j : ℕ) (x y : A) : (⇑δ)^[j] (x + y) = (⇑δ)^[j] x + (⇑δ)^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem gaussTerm_zero_left (j : ℕ) : gaussTerm δ μ ρ 0 j = ⊤ := by simp [gaussTerm]

theorem gaussTerm_zero_right (f : A) : gaussTerm δ μ ρ f 0 = μ f := by simp [gaussTerm]

theorem mul_le_gaussTerm (hpos : ∀ a : A, 0 ≤ μ a) (f : A) (j : ℕ) :
    (((j * ρ : ℕ) : ℤ) : WithTop ℤ) ≤ gaussTerm δ μ ρ f j := by
  unfold gaussTerm; rw [withTopInt_natCast_eq_intCast]; exact le_add_of_nonneg_left (hpos _)

theorem gaussTerm_nonneg (hpos : ∀ a : A, 0 ≤ μ a) (f : A) (j : ℕ) : 0 ≤ gaussTerm δ μ ρ f j :=
  le_trans (WithTop.coe_nonneg.mpr (by positivity)) (mul_le_gaussTerm δ μ ρ hpos f j)

open Classical in

noncomputable def gaussMinIndex (f : A) : ℕ :=
  if h : ∃ i, ∀ j, gaussTerm δ μ ρ f i ≤ gaussTerm δ μ ρ f j then Nat.find h else 0

noncomputable def gaussValue (f : A) : WithTop ℤ := gaussTerm δ μ ρ f (gaussMinIndex δ μ ρ f)

section
variable (hpos : ∀ a : A, 0 ≤ μ a) (hfin : ∀ a : A, a ≠ 0 → μ a ≠ ⊤)
include hpos hfin

theorem exists_gaussTerm_min (f : A) : ∃ i, ∀ j, gaussTerm δ μ ρ f i ≤ gaussTerm δ μ ρ f j := by
  by_cases hf : f = 0
  · subst hf; exact ⟨0, fun j => by simp [gaussTerm_zero_left]⟩
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hfin f hf)
    have hP : ∃ n : ℕ, ∃ j, gaussTerm δ μ ρ f j ≤ ((n : ℤ) : WithTop ℤ) :=
      ⟨m.toNat, 0, by rw [gaussTerm_zero_right, ← hm, WithTop.coe_le_coe]; exact Int.self_le_toNat m⟩
    classical
    obtain ⟨i, hi⟩ := Nat.find_spec hP
    refine ⟨i, fun j => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hj0 := gaussTerm_nonneg δ μ ρ hpos f j
    have hjt : gaussTerm δ μ ρ f j ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hjt
    rw [← hc] at hlt hj0
    have hc0 : 0 ≤ c := by exact_mod_cast hj0
    have hle : gaussTerm δ μ ρ f i ≤ ((Nat.find hP : ℤ) : WithTop ℤ) := hi
    have hci : c < (Nat.find hP : ℤ) := by
      have := lt_of_lt_of_le hlt hle
      exact_mod_cast this
    have hmin := Nat.find_min hP (m := c.toNat) (by omega)
    exact hmin ⟨j, by rw [← hc, WithTop.coe_le_coe]; omega⟩

open Classical in
theorem gaussValue_le_gaussTerm (f : A) (j : ℕ) : gaussValue δ μ ρ f ≤ gaussTerm δ μ ρ f j := by
  have h := exists_gaussTerm_min δ μ ρ hpos hfin f
  unfold gaussValue gaussMinIndex; rw [dif_pos h]; exact Nat.find_spec h j

open Classical in
theorem gaussValue_lt_gaussTerm_of_lt_gaussMinIndex (f : A) (j : ℕ) (hj : j < gaussMinIndex δ μ ρ f) : gaussValue δ μ ρ f < gaussTerm δ μ ρ f j := by
  have h := exists_gaussTerm_min δ μ ρ hpos hfin f
  have hj' : j < Nat.find h := by unfold gaussMinIndex at hj; rwa [dif_pos h] at hj
  have := Nat.find_min h hj'
  push Not at this
  obtain ⟨j', hj'⟩ := this
  exact (gaussValue_le_gaussTerm δ μ ρ hpos hfin f j').trans_lt hj'

theorem gaussValue_le_valuation (f : A) : gaussValue δ μ ρ f ≤ μ f :=
  (gaussValue_le_gaussTerm δ μ ρ hpos hfin f 0).trans_eq (gaussTerm_zero_right δ μ ρ f)

theorem gaussValue_ne_top (f : A) (hf : f ≠ 0) : gaussValue δ μ ρ f ≠ ⊤ :=
  ne_top_of_le_ne_top (hfin f hf) (gaussValue_le_valuation δ μ ρ hpos hfin f)

theorem gaussValue_zero : gaussValue δ μ ρ (0 : A) = ⊤ := gaussTerm_zero_left δ μ ρ _

theorem gaussValue_one : gaussValue δ μ ρ (1 : A) = 0 :=
  le_antisymm ((gaussValue_le_valuation δ μ ρ hpos hfin 1).trans_eq (AddValuation.map_one μ)) (gaussTerm_nonneg δ μ ρ hpos _ _)

theorem min_le_gaussValue_add (x y : A) : Min.min (gaussValue δ μ ρ x) (gaussValue δ μ ρ y) ≤ gaussValue δ μ ρ (x + y) := by
  set i := gaussMinIndex δ μ ρ (x + y)
  calc Min.min (gaussValue δ μ ρ x) (gaussValue δ μ ρ y) ≤ Min.min (gaussTerm δ μ ρ x i) (gaussTerm δ μ ρ y i) :=
        min_le_min (gaussValue_le_gaussTerm δ μ ρ hpos hfin x i) (gaussValue_le_gaussTerm δ μ ρ hpos hfin y i)
    _ = Min.min (μ ((⇑δ)^[i] x)) (μ ((⇑δ)^[i] y)) + ((i * ρ : ℕ) : WithTop ℤ) := by
        simp only [gaussTerm]; exact min_add_add_right _ _ _
    _ ≤ μ ((⇑δ)^[i] x + (⇑δ)^[i] y) + ((i * ρ : ℕ) : WithTop ℤ) := by
        gcongr; exact AddValuation.map_add μ _ _
    _ = gaussValue δ μ ρ (x + y) := by simp only [gaussValue, gaussTerm, derivation_iterate_add]; rfl

theorem gaussValue_mul (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k A c) = 0) (x y : A) :
    gaussValue δ μ ρ (x * y) = gaussValue δ μ ρ x + gaussValue δ μ ρ y := by
  by_cases hx : x = 0
  · subst hx; simp [gaussValue_zero δ μ ρ hpos hfin]
  by_cases hy : y = 0
  · subst hy; simp [gaussValue_zero δ μ ρ hpos hfin]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (gaussValue_ne_top δ μ ρ hpos hfin x hx)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (gaussValue_ne_top δ μ ρ hpos hfin y hy)

  have term : ∀ n : ℕ, ∀ ij ∈ HasAntidiagonal.antidiagonal n,
      μ (n.choose ij.1 • ((⇑δ)^[ij.1] x * (⇑δ)^[ij.2] y)) + ((n * ρ : ℕ) : WithTop ℤ)
        = gaussTerm δ μ ρ x ij.1 + gaussTerm δ μ ρ y ij.2 := by
    intro n ij hij
    have hn : ij.1 + ij.2 = n := HasAntidiagonal.mem_antidiagonal.mp hij
    have hc : μ ((n.choose ij.1 : ℕ) : A) = 0 := by
      rw [← map_natCast (algebraMap k A)]
      exact hk _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    rw [nsmul_eq_mul, AddValuation.map_mul, hc, zero_add, AddValuation.map_mul, ← hn]
    simp only [gaussTerm, add_mul, Nat.cast_add]
    abel

  have low : ∀ n, ((a + b : ℤ) : WithTop ℤ) ≤ gaussTerm δ μ ρ (x * y) n := by
    intro n
    unfold gaussTerm
    rw [← withTopInt_sub_natCast_le_iff, derivation_iterate_mul_eq_sum_antidiagonal]
    refine AddValuation.map_le_sum μ fun ij hij => ?_
    rw [withTopInt_sub_natCast_le_iff, term n ij hij]
    exact withTopInt_coe_add_le_add a b _ _ (ha ▸ gaussValue_le_gaussTerm δ μ ρ hpos hfin x _) (hb ▸ gaussValue_le_gaussTerm δ μ ρ hpos hfin y _)

  set i0 := gaussMinIndex δ μ ρ x
  set j0 := gaussMinIndex δ μ ρ y
  set n0 := i0 + j0
  have hmem : (i0, j0) ∈ HasAntidiagonal.antidiagonal n0 := HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hmain : μ (n0.choose i0 • ((⇑δ)^[i0] x * (⇑δ)^[j0] y))
      = (((a + b : ℤ) - ((n0 * ρ : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    symm; rw [withTopInt_sub_natCast_eq_iff, term n0 (i0, j0) hmem]
    rw [WithTop.coe_add, ha, hb]; rfl
  have hother : ∀ ij ∈ (HasAntidiagonal.antidiagonal n0).erase (i0, j0),
      μ (n0.choose i0 • ((⇑δ)^[i0] x * (⇑δ)^[j0] y))
        < μ (n0.choose ij.1 • ((⇑δ)^[ij.1] x * (⇑δ)^[ij.2] y)) := by
    intro ij hij
    obtain ⟨hne, hij⟩ := mem_erase.mp hij
    rw [hmain, withTopInt_sub_natCast_lt_iff, term n0 ij hij]
    have hs : ij.1 + ij.2 = i0 + j0 := HasAntidiagonal.mem_antidiagonal.mp hij
    rcases lt_trichotomy ij.1 i0 with h | h | h
    · exact withTopInt_coe_add_lt_add a b _ _ (ha ▸ gaussValue_lt_gaussTerm_of_lt_gaussMinIndex δ μ ρ hpos hfin x _ h)
        (hb ▸ gaussValue_le_gaussTerm δ μ ρ hpos hfin y _)
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [add_comm a b, add_comm (gaussTerm δ μ ρ x ij.1)]
      exact withTopInt_coe_add_lt_add b a _ _ (hb ▸ gaussValue_lt_gaussTerm_of_lt_gaussMinIndex δ μ ρ hpos hfin y _ (by omega))
        (ha ▸ gaussValue_le_gaussTerm δ μ ρ hpos hfin x _)
  have hsum : μ ((⇑δ)^[n0] (x * y)) = (((a + b : ℤ) - ((n0 * ρ : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [derivation_iterate_mul_eq_sum_antidiagonal, ← add_sum_erase _ _ hmem, AddValuation.map_add_eq_of_lt_left, hmain]
    exact AddValuation.map_lt_sum μ (by rw [hmain]; exact WithTop.coe_ne_top) hother
  have heq : gaussTerm δ μ ρ (x * y) n0 = ((a + b : ℤ) : WithTop ℤ) := by
    unfold gaussTerm; exact ((withTopInt_sub_natCast_eq_iff _ _ _).mp hsum.symm).symm
  rw [← ha, ← hb, ← WithTop.coe_add]
  exact le_antisymm ((gaussValue_le_gaussTerm δ μ ρ hpos hfin _ n0).trans_eq heq) (low _)

end

theorem gaussTerm_mono_of_strict (hstep : ∀ f : A, f ≠ 0 → μ f < μ (δ f) + (ρ : WithTop ℤ)) (f : A) (j : ℕ) :
    gaussTerm δ μ ρ f j ≤ gaussTerm δ μ ρ f (j + 1) := by
  by_cases h0 : (⇑δ)^[j] f = 0
  · have : (⇑δ)^[j + 1] f = 0 := by rw [Function.iterate_succ_apply', h0, _root_.map_zero]
    simp [gaussTerm, this]
  · calc gaussTerm δ μ ρ f j = μ ((⇑δ)^[j] f) + ((j * ρ : ℕ) : WithTop ℤ) := rfl
      _ ≤ (μ (δ ((⇑δ)^[j] f)) + (ρ : WithTop ℤ)) + ((j * ρ : ℕ) : WithTop ℤ) := by
          gcongr; exact (hstep _ h0).le
      _ = gaussTerm δ μ ρ f (j + 1) := by
          simp only [gaussTerm, Function.iterate_succ_apply', Nat.succ_mul, Nat.cast_add]; abel

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open GlobalStep

theorem exists_gaussValuation {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
    (δ : Derivation k A A) (μ : AddValuation A (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k A c) = 0)
    (hpos : ∀ a : A, 0 ≤ μ a) (hfin : ∀ a : A, a ≠ 0 → μ a ≠ ⊤) (ρ : ℕ) :
    ∃ μQ : AddValuation A (WithTop ℤ),
      (∀ f : A, (∀ j : ℕ, μQ f ≤ μ ((⇑δ)^[j] f) + ((j * ρ : ℕ) : WithTop ℤ)) ∧
        ∃ j : ℕ, μQ f = μ ((⇑δ)^[j] f) + ((j * ρ : ℕ) : WithTop ℤ)) ∧
      (∀ f : A, μQ f ≤ μ f) ∧ (∀ f : A, 0 ≤ μQ f) ∧
      (∀ f : A, (∀ j : ℕ, ∃ c : A, (⇑δ)^[j] f = f * c) → μQ f = μ f) := by
  refine ⟨AddValuation.of (gaussValue δ μ ρ) (gaussValue_zero δ μ ρ hpos hfin) (gaussValue_one δ μ ρ hpos hfin)
    (min_le_gaussValue_add δ μ ρ hpos hfin) (gaussValue_mul δ μ ρ hpos hfin hk), ?_, ?_, ?_, ?_⟩ <;>
    simp only [AddValuation.of_apply]
  · exact fun f => ⟨gaussValue_le_gaussTerm δ μ ρ hpos hfin f, ⟨gaussMinIndex δ μ ρ f, rfl⟩⟩
  · exact gaussValue_le_valuation δ μ ρ hpos hfin
  · exact fun f => gaussTerm_nonneg δ μ ρ hpos _ _
  · intro f hf
    refine le_antisymm (gaussValue_le_valuation δ μ ρ hpos hfin f) ?_
    show μ f ≤ gaussTerm δ μ ρ f (gaussMinIndex δ μ ρ f)
    obtain ⟨c, hc⟩ := hf (gaussMinIndex δ μ ρ f)
    unfold gaussTerm
    rw [hc, AddValuation.map_mul, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (hpos c) (by rw [withTopInt_natCast_eq_intCast]; exact WithTop.coe_nonneg.mpr (by positivity)))

theorem exists_valuation_extension_to_fractionField {k L : Type*} [Field k] [Field L] [Algebra k L] (B : Subalgebra k L)
    (hfrac : ∀ x : L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) (v : AddValuation B (WithTop ℤ))
    (hv : ∀ b : B, b ≠ 0 → v b ≠ ⊤) : ∃ w : AddValuation L (WithTop ℤ), ∀ b : B, w (b : L) = v b := by
  haveI : IsFractionRing B L :=
    { map_units := fun s => by
        obtain ⟨s, hs⟩ := s
        have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
        exact IsUnit.mk0 _ (by
          show ((s : B) : L) ≠ 0
          exact fun h => hs0 (Subtype.ext h))
      surj := fun x => by
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
        have hb' : (⟨b, hb⟩ : B) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
        refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero hb'⟩), ?_⟩
        show a / b * b = a
        field_simp
      exists_of_eq := fun {x y} h => ⟨1, by
        have : x = y := Subtype.ext h
        rw [this]⟩ }
  let v' : Valuation B (Multiplicative (WithTop ℤ)ᵒᵈ) := v
  have hpr : v'.supp.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, Valuation.mem_supp_iff, Valuation.map_one]; exact one_ne_zero
    · intro x y hxy
      rw [Valuation.mem_supp_iff, Valuation.map_mul] at hxy
      rw [Valuation.mem_supp_iff, Valuation.mem_supp_iff]
      by_contra hc; push Not at hc
      exact (mul_ne_zero hc.1 hc.2) hxy
  have hS : nonZeroDivisors B ≤ v'.supp.primeCompl := by
    intro s hs
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    show s ∉ v'.supp
    rw [Valuation.mem_supp_iff]
    exact hv s hs0
  refine ⟨v'.extendToLocalization hS L, fun b => ?_⟩
  exact Valuation.extendToLocalization_apply_map_apply v' hS L b

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep

noncomputable def restrictDerivation {k L : Type*} [Field k] [Field L] [Algebra k L] (A' : Subalgebra k L)
    (δ : Derivation k L L) (hδ : ∀ s ∈ A', δ s ∈ A') : Derivation k A' A' :=
  Derivation.mk'
    { toFun := fun x => ⟨δ x, hδ x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))

theorem restrictDerivation_iterate {k L : Type*} [Field k] [Field L] [Algebra k L] (A' : Subalgebra k L)
    (δ : Derivation k L L) (hδ : ∀ s ∈ A', δ s ∈ A') (n : ℕ) (x : A') :
    (((⇑(restrictDerivation A' δ hδ))^[n] x : A') : L) = (⇑δ)^[n] (x : L) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem exists_gaussValuation_on_fractionField {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L] (A' : Subalgebra k L)
    (hfrac : ∀ x : L, ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ x = a / b) (δ : Derivation k L L) (hδ : ∀ s ∈ A', δ s ∈ A')
    (μ : AddValuation L (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0) (hμA : ∀ x ∈ A', 0 ≤ μ x)
    (ρ : ℕ) :
    ∃ μQ : AddValuation L (WithTop ℤ),
      (∀ x ∈ A', ∀ j : ℕ, μQ x ≤ μ ((⇑δ)^[j] x) + ((j * ρ : ℕ) : WithTop ℤ)) ∧
      (∀ x ∈ A', ∃ j : ℕ, μQ x = μ ((⇑δ)^[j] x) + ((j * ρ : ℕ) : WithTop ℤ)) ∧
      (∀ x ∈ A', 0 ≤ μQ x) ∧
      (∀ x ∈ A', (∀ j : ℕ, ∃ c ∈ A', (⇑δ)^[j] x = x * c) → μQ x = μ x) ∧
      (∀ c : k, c ≠ 0 → μQ (algebraMap k L c) = 0) := by
  set μA : AddValuation A' (WithTop ℤ) := μ.comap (A'.val : A' →+* L) with hμAdef
  have hμAv : ∀ x : A', μA x = μ (x : L) := fun x => rfl
  have hkA : ∀ c : k, c ≠ 0 → μA (algebraMap k A' c) = 0 := fun c hc => by
    rw [hμAv]; exact hk c hc
  have hposA : ∀ a : A', 0 ≤ μA a := fun a => by rw [hμAv]; exact hμA a a.2
  have hfinA : ∀ a : A', a ≠ 0 → μA a ≠ ⊤ := fun a ha => by
    rw [hμAv, Ne, AddValuation.top_iff]
    exact fun h => ha (Subtype.ext h)
  obtain ⟨μQA, h1, h2, h3, h4⟩ := exists_gaussValuation (restrictDerivation A' δ hδ) μA hkA hposA hfinA ρ
  have hfinQ : ∀ b : A', b ≠ 0 → μQA b ≠ ⊤ := fun b hb h => hfinA b hb (top_le_iff.1 (h ▸ h2 b))
  obtain ⟨μQ, hμQ⟩ := exists_valuation_extension_to_fractionField A' hfrac μQA hfinQ
  refine ⟨μQ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx j
    have := (h1 ⟨x, hx⟩).1 j
    rw [hμQ ⟨x, hx⟩]
    rw [hμAv, restrictDerivation_iterate] at this
    exact this
  · intro x hx
    obtain ⟨j, hj⟩ := (h1 ⟨x, hx⟩).2
    refine ⟨j, ?_⟩
    rw [hμQ ⟨x, hx⟩, hj, hμAv, restrictDerivation_iterate]
  · intro x hx
    rw [hμQ ⟨x, hx⟩]; exact h3 _
  · intro x hx hc
    rw [hμQ ⟨x, hx⟩, h4 ⟨x, hx⟩ (fun j => ?_)]
    · rfl
    · obtain ⟨c, hcA, hc'⟩ := hc j
      refine ⟨⟨c, hcA⟩, Subtype.ext ?_⟩
      rw [restrictDerivation_iterate]; exact hc'
  · intro c hc
    have e : algebraMap k L c = ((algebraMap k A' c : A') : L) := rfl
    rw [e, hμQ]
    have h0 : algebraMap k A' c ≠ 0 := fun h => hc ((map_eq_zero_iff _ (algebraMap k A').injective).1 h)
    refine le_antisymm ?_ (h3 _)
    calc μQA (algebraMap k A' c) ≤ μA (algebraMap k A' c) := h2 _
      _ = 0 := hkA c hc

end Foliation.Curves.GlobalStep
