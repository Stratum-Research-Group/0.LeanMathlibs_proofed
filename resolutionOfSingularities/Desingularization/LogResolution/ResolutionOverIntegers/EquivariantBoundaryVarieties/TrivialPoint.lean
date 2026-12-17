import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePointCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointLocalization
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

open Classical in
noncomputable def trivialPoint (w : LocalSeminorm k K) : LocalSeminorm k K where
  R := w.R
  v x := if w.v x = 0 then 0 else 1
  junk x hx := if_pos (w.junk x hx)
  nonneg x := by split_ifs <;> norm_num
  one := by simp [w.one]
  mul x hx y hy := by rw [w.mul x hx y hy]; by_cases a : w.v x = 0 <;> by_cases b : w.v y = 0 <;> simp [a, b]
  add x hx y hy := by
    have := w.add x hx y hy
    by_cases a : w.v x = 0 <;> by_cases b : w.v y = 0 <;> by_cases c : w.v (x + y) = 0 <;> simp [a, b, c]
    rw [a, b, max_self] at this
    exact (c (le_antisymm this (w.nonneg _))).elim
  triv c := by split_ifs <;> norm_num
  supp x hx := by rw [← w.supp x hx]; by_cases a : w.v x = 0 <;> simp [a]

theorem trivialPoint_isCentredAt_point (w : LocalSeminorm k K) : (trivialPoint w).IsCentredAt w.R := by
  refine ⟨le_rfl, fun f hf => ?_⟩
  by_cases a : w.v f = 0
  · simp only [trivialPoint, a, if_true]; exact ⟨zero_le_one, by rw [← w.supp f hf, a]; simp⟩
  · simp only [trivialPoint, a, if_false]; exact ⟨le_rfl, by rw [← w.supp f hf]; simp [a]⟩

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem isUnitIn_of_toFun_ne_zero {w : LocalSeminorm k K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hn; exact h ((w.supp x hx).2 hn)

theorem exists_isNormalAffineChart_localization_of_isCentredAt {W : PointSpace k K} (hW : IsNormalVariety W) (w : LocalSeminorm k K) (hwW : w.R ∈ W) {Rc : Subalgebra k K}
    (hRc : Rc ∈ W) (c : w.IsCentredAt Rc) : ∃ A : Subalgebra k K, IsNormalAffineChart A ∧ A ≤ w.R ∧ (∀ a ∈ A, w.v a ≤ 1) ∧
      ∀ x ∈ w.R, ∃ a ∈ A, ∃ b ∈ A, w.v b ≠ 0 ∧ x = a / b := by
  obtain ⟨⟨s, -, -, hs, hX⟩, hsep⟩ := hW
  rw [hX] at hRc
  obtain ⟨A, hAs, hRcA⟩ := Set.mem_iUnion₂.1 hRc
  obtain ⟨q0, -, rfl⟩ := hRcA
  have AR : A ≤ w.R := (le_localizationAt A q0).trans c.1
  have A1 : ∀ a ∈ A, w.v a ≤ 1 := fun a ha => (c.2 a (le_localizationAt A q0 ha)).1
  let q : Ideal A :=
    { carrier := {x | w.v (x : K) = 0}
      add_mem' := fun {x y} hx hy => le_antisymm
        (by have := w.add _ (AR x.2) _ (AR y.2); simp only [Set.mem_ofPred_eq] at hx hy;
            push_cast; rw [hx, hy, max_self] at this; exact this) (w.nonneg _)
      zero_mem' := by show w.v ((0 : A) : K) = 0; simp [toFun_zero]
      smul_mem' := fun a x hx => by
        show w.v ((a * x : A) : K) = 0
        simp only [Set.mem_ofPred_eq] at hx
        push_cast; rw [w.mul _ (AR a.2) _ (AR x.2), hx, mul_zero] }
  have hq : q.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have : (1 : A) ∈ q := h ▸ Submodule.mem_top
      have e : w.v ((1 : A) : K) = 0 := this
      simp [w.one] at e
    · have e : w.v ((x * y : A) : K) = 0 := hxy
      push_cast at e; rw [w.mul _ (AR x.2) _ (AR y.2)] at e
      rcases mul_eq_zero.1 e with h | h
      · exact Or.inl h
      · exact Or.inr h
  have RqX : localizationAt A q ∈ W := by rw [hX]; exact Set.mem_iUnion₂.2 ⟨A, hAs, q, hq, rfl⟩
  have le1 : localizationAt A q ≤ w.R := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact AR hx
    · exact (isUnitIn_of_toFun_ne_zero (AR b.2) hb).2.2
  have nu : nonUnitsIn (localizationAt A q) ⊆ nonUnitsIn w.R := by
    rintro f ⟨hf, hn⟩
    refine ⟨le1 hf, fun hu => hn ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hq).1 hf
    have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_not_mem hb
    have ha : a ∉ q := by
      intro ha
      have e : w.v ((a : K) / b) = 0 := by
        have := w.mul _ (AR a.2) _ (isUnitIn_of_toFun_ne_zero (AR b.2) hb).2.2
        rw [div_eq_mul_inv, this]; change w.v (a : K) = 0 at ha
        rw [ha, zero_mul]
      exact (w.supp _ hu.1).1 e hu
    refine ⟨hf, div_ne_zero (coe_ne_zero_of_not_mem ha) hb0, ?_⟩
    rw [inv_div]; exact (mem_localizationAt_iff hq).2 ⟨b, a, ha, rfl⟩
  obtain ⟨O, hO, hd⟩ := ValuativePointProperties.exists_isValuationSubalgebra_dominates (trivialPoint w)
  have d1 : Dominates O w.R := hd w.R (trivialPoint_isCentredAt_point w)
  have d2 : Dominates O (localizationAt A q) := ⟨le1.trans d1.1, nu.trans d1.2⟩
  have e := hsep w.R hwW (localizationAt A q) RqX O hO d1 d2
  refine ⟨A, hs A hAs, AR, A1, fun x hx => ?_⟩
  rw [e] at hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hq).1 hx
  exact ⟨a, a.2, b, b.2, hb, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter
