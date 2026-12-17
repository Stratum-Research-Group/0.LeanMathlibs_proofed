import Mathlib
import Foliation.Compat.FiniteGeneration.SubringAtlas
import Foliation.Statement.LogCanonicalModification
import Foliation.Curves.GaloisCharts.CompositeValuationCentre

open Foliation.Statement.CompleteModels Foliation.Compat.FiniteGeneration Foliation.Curves.GaloisCharts

universe u

namespace Foliation.Curves.GaloisCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ}

def subalgebraSupOver (A : Fin s → Subalgebra k K) (S : NonemptyFinSubset s) : Subalgebra k K := S.1.sup A

section
variable (A : Fin s → Subalgebra k K)

theorem le_subalgebraSupOver {S : NonemptyFinSubset s} {j : Fin s} (hj : j ∈ S.1) : A j ≤ subalgebraSupOver A S := Finset.le_sup (f := A) hj

theorem subalgebraSupOver_anti {S T : NonemptyFinSubset s} (h : S ≤ T) : subalgebraSupOver A T ≤ subalgebraSupOver A S := Finset.sup_mono (f := A) h

theorem finset_sup_fg_of_isModelData (hmd : IsModelData k A) (t : Finset (Fin s)) : (t.sup A).FG := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Subalgebra.fg_bot
  | insert a t _ ih => rw [Finset.sup_insert]; exact (hmd.2 a).1.sup ih

abbrev comapToMember {S : NonemptyFinSubset s} (Q : Ideal (subalgebraSupOver A S)) {j : Fin s} (hj : j ∈ S.1) : Ideal (A j) :=
  Q.comap (Subalgebra.inclusion (le_subalgebraSupOver A hj))

theorem subalgebraSupOver_le_localization_of_isSeparatedModel (hsep : IsSeparatedModel k A) (S : NonemptyFinSubset s) (Q : Ideal (subalgebraSupOver A S)) [hQ : Q.IsPrime]
    {j0 : Fin s} (hj0 : j0 ∈ S.1) :
    subalgebraSupOver A S ≤ localizationSubalgebra k (A j0) (comapToMember A Q hj0) (Ideal.comap_isPrime _ _) := by
  let AS := subalgebraSupOver A S
  let L := Localization.AtPrime Q
  have hu : ∀ y : Q.primeCompl, IsUnit (AS.val (y : AS)) := by
    intro y
    refine isUnit_iff_ne_zero.2 fun h => y.2 ?_
    have : (y : AS) = 0 := Subtype.ext h
    exact this ▸ Q.zero_mem
  let fL : L →+* K := IsLocalization.lift (M := Q.primeCompl) (S := L) hu
  obtain ⟨V, hVm, hloc⟩ := IsLocalRing.exists_factor_valuationRing fL
  have hb0 : ∀ b : AS, b ∉ Q → (b : K) ≠ 0 := fun b hb h => hb (by
    rw [show b = 0 from Subtype.ext h]; exact Q.zero_mem)
  have hfL : ∀ (a : AS) (b : AS) (hb : b ∉ Q),
      fL (IsLocalization.mk' L a (⟨b, hb⟩ : Q.primeCompl)) = (a : K) / (b : K) := by
    intro a b hb
    rw [IsLocalization.lift_mk'_spec]
    change (a : K) = (b : K) * ((a : K) / (b : K))
    rw [mul_div_cancel₀ _ (hb0 b hb)]

  have F1 : ∀ a b : AS, b ∉ Q → (a : K) / (b : K) ∈ V := by
    intro a b hb
    rw [← hfL a b hb]; exact hVm _

  have F2 : ∀ a b : AS, b ∉ Q → a ∈ Q → (a : K) / (b : K) ≠ 0 → ((a : K) / (b : K))⁻¹ ∉ V := by
    intro a b hb ha h0 hinv
    set x := IsLocalization.mk' L a (⟨b, hb⟩ : Q.primeCompl)
    have hux : IsUnit (fL.codRestrict V.toSubring hVm x) := by
      rw [isUnit_iff_ne_zero_and_inv_mem_subring]
      change fL x ≠ 0 ∧ (fL x)⁻¹ ∈ V
      rw [hfL a b hb]; exact ⟨h0, hinv⟩
    have := isUnit_of_map_unit _ x hux
    rw [IsLocalization.AtPrime.isUnit_mk'_iff] at this
    exact this ha
  have hV : IsValuationRingOver k V := by
    intro c
    have := F1 (algebraMap k AS c) 1 (Q.ne_top_iff_one.1 hQ.ne_top)
    simpa using this

  have hdom : ∀ (j : Fin s) (hj : j ∈ S.1),
      RingDominates ((localizationSubalgebra k (A j) (comapToMember A Q hj) (Ideal.comap_isPrime _ _) : Subalgebra k K) : Set K)
        (V : Set K) := by
    intro j hj
    have hP : (comapToMember A Q hj).IsPrime := Ideal.comap_isPrime _ _
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, b, hb, rfl⟩
      exact F1 (Subalgebra.inclusion (le_subalgebraSupOver A hj) a) (Subalgebra.inclusion (le_subalgebraSupOver A hj) b) hb
    · rintro _ ⟨a, b, hb, rfl⟩
      rw [coe_localizationSubalgebra, isNonunitIn_localizationSet_div_iff k (A j) _ hP a b hb]
      change Subalgebra.inclusion (le_subalgebraSupOver A hj) a ∈ Q ↔ _
      constructor
      · intro ha
        by_cases h0 : (a : K) / (b : K) = 0
        · exact Or.inl h0
        · exact Or.inr (F2 (Subalgebra.inclusion (le_subalgebraSupOver A hj) a) (Subalgebra.inclusion (le_subalgebraSupOver A hj) b)
            hb ha h0)
      · intro h
        by_contra ha
        have ha0 : (a : K) ≠ 0 := hb0 (Subalgebra.inclusion (le_subalgebraSupOver A hj) a) ha
        have hbK : (b : K) ≠ 0 := hb0 (Subalgebra.inclusion (le_subalgebraSupOver A hj) b) hb
        rcases h with h | h
        · exact div_ne_zero ha0 hbK h
        · apply h
          rw [inv_div]
          exact F1 (Subalgebra.inclusion (le_subalgebraSupOver A hj) b) (Subalgebra.inclusion (le_subalgebraSupOver A hj) a) ha
  have hloc' : ∀ (j : Fin s) (hj : j ∈ S.1),
      IsLocalRingOfModel k A (localizationSubalgebra k (A j) (comapToMember A Q hj) (Ideal.comap_isPrime _ _)) :=
    fun j hj => ⟨j, comapToMember A Q hj, Ideal.comap_isPrime _ _, rfl⟩
  refine Finset.sup_le fun j hj => ?_
  have he := hsep V hV _ _ (hloc' j hj) (hloc' j0 hj0) (hdom j hj) (hdom j0 hj0)
  intro x hx
  rw [← he]
  exact coe_mem_localizationSet k (A j) _ (Ideal.comap_isPrime _ _) ⟨x, hx⟩

end

def goodDenominators (A : Fin s → Subalgebra k K) (S T : NonemptyFinSubset s) : Set (subalgebraSupOver A S) :=
  {x | (x : K) ∈ subalgebraSupOver A T ∧ ∀ y ∈ subalgebraSupOver A S, ∃ n : ℕ, (x : K) ^ n * y ∈ subalgebraSupOver A T}

theorem exists_goodDenominators_not_mem (A : Fin s → Subalgebra k K) (hmd : IsModelData k A) (hsep : IsSeparatedModel k A)
    (S T : NonemptyFinSubset s) (h : S ≤ T) (Q : Ideal (subalgebraSupOver A S)) [hQ : Q.IsPrime] : ∃ x ∈ goodDenominators A S T, x ∉ Q := by
  classical
  obtain ⟨j0, hj0T⟩ := T.2
  have hj0 : j0 ∈ S.1 := h hj0T
  have hle := subalgebraSupOver_le_localization_of_isSeparatedModel A hsep S Q hj0
  set q0 := comapToMember A Q hj0
  obtain ⟨F, hF⟩ := finset_sup_fg_of_isModelData A hmd S.1
  have hFS : ∀ z ∈ F, z ∈ subalgebraSupOver A S := fun z hz => by
    rw [subalgebraSupOver, ← hF]; exact Algebra.subset_adjoin hz
  have hz : ∀ z ∈ F, ∃ a b : A j0, b ∉ q0 ∧ z = (a : K) / (b : K) := fun z hz => hle (hFS z hz)
  choose! a b hb hab using hz
  let gA : A j0 := ∏ z ∈ F, b z
  have hgA : gA ∉ q0 := by
    intro hm
    have : q0.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzF, hzq⟩ := (Ideal.IsPrime.prod_mem_iff (p := q0)).1 hm
    exact hb z hzF hzq
  have hgK : (gA : K) = ∏ z ∈ F, (b z : K) := by simp [gA]
  have hj0T' : A j0 ≤ subalgebraSupOver A T := le_subalgebraSupOver A hj0T
  have hgz : ∀ z ∈ F, (gA : K) * z ∈ A j0 := by
    intro z hzF
    have hbz : (b z : K) ≠ 0 := coe_ne_zero_of_not_mem_ideal k (hb z hzF)
    have hz' : (b z : K) * z = a z := by
      have := hab z hzF
      calc (b z : K) * z = (b z : K) * ((a z : K) / (b z : K)) := by rw [← this]
        _ = a z := by field_simp
    have : (gA : K) * z = (a z : K) * ∏ w ∈ F.erase z, (b w : K) := by
      rw [hgK, ← Finset.mul_prod_erase F (fun w => (b w : K)) hzF, mul_comm (b z : K), mul_assoc, hz',
        mul_comm]
    rw [this]
    exact (A j0).mul_mem (a z).2 (Subalgebra.prod_mem _ fun w _ => (b w).2)
  refine ⟨Subalgebra.inclusion (le_subalgebraSupOver A hj0) gA, ⟨hj0T' gA.2, ?_⟩, hgA⟩
  intro y hy
  change ∃ n : ℕ, (gA : K) ^ n * y ∈ subalgebraSupOver A T
  rw [subalgebraSupOver, ← hF] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact hj0T' (hgz x hx)⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact (subalgebraSupOver A T).algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (gA : K) ^ (n + m) * (x + y) = (gA : K) ^ m * ((gA : K) ^ n * x) + (gA : K) ^ n * ((gA : K) ^ m * y) := by
      ring
    rw [this]
    have hg : (gA : K) ∈ subalgebraSupOver A T := hj0T' gA.2
    exact (subalgebraSupOver A T).add_mem ((subalgebraSupOver A T).mul_mem ((subalgebraSupOver A T).pow_mem hg _) hn)
      ((subalgebraSupOver A T).mul_mem ((subalgebraSupOver A T).pow_mem hg _) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (gA : K) ^ (n + m) * (x * y) = ((gA : K) ^ n * x) * ((gA : K) ^ m * y) := by ring
    rw [this]
    exact (subalgebraSupOver A T).mul_mem hn hm

theorem subalgebraSupOver_isAwayLocalizationCover (A : Fin s → Subalgebra k K) (hmd : IsModelData k A) (hsep : IsSeparatedModel k A)
    (S T : NonemptyFinSubset s) (h : S ≤ T) : IsAwayLocalizationCover (subalgebraSupOver A T).toSubring (subalgebraSupOver A S).toSubring := by
  classical
  refine ⟨fun x hx => subalgebraSupOver_anti A h hx, ?_⟩
  have htop : Ideal.span (goodDenominators A S T) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x, hx, hxM⟩ := exists_goodDenominators_not_mem A hmd hsep S T h M
    exact hxM (hle (Ideal.subset_span hx))
  have h1 : (1 : subalgebraSupOver A S) ∈ Ideal.span (goodDenominators A S T) := htop ▸ Submodule.mem_top
  obtain ⟨m, f, g, hsum⟩ := Submodule.mem_span_set'.1 h1
  refine ⟨m, fun l => ((g l : subalgebraSupOver A S) : K), fun l => ((f l : subalgebraSupOver A S) : K), fun l => (g l).2.1,
    fun l => (f l).2, ?_, fun y hy l => (g l).2.2 y hy⟩
  have := congrArg (fun z : subalgebraSupOver A S => (z : K)) hsum
  simpa [smul_eq_mul] using this

end Foliation.Curves.GaloisCharts
