import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm

universe u

namespace ComapBaseDomination

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem dominates_trans {R'' R' R : Subalgebra k L} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem mem_radicalIn_of_mem_radical_span {R : Subalgebra k L} {x y : L} (hy : y ∈ R) (hx : x ∈ R)
    (h : (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨y, hy⟩ : R)}).radical) : x ∈ radicalIn R {y} := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨hx, n, ?_⟩
  have : x ^ n = (a : L) * y := by have := congrArg Subtype.val ha; simpa using this.symm
  rw [this]; exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩

theorem mem_radical_span_of_mem_radicalIn {R : Subalgebra k L} {x y : L} (hy : y ∈ R) (h : x ∈ radicalIn R {y}) :
    ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨y, hy⟩ : R)}).radical := by
  obtain ⟨hx, n, hn⟩ := h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨hx, n, Ideal.mem_span_singleton'.2 ⟨a, Subtype.ext ?_⟩⟩
  simpa [Subalgebra.smul_def] using ha

theorem mem_radical_of_mul_prod_mem_radical {A : Type*} [CommRing A] {J : Ideal A} {x : A} {ι : Type*} (s : Finset ι) (y : ι → A)
    (hxy : x * ∏ j ∈ s, y j ∈ J.radical) (hx : ∀ j ∈ s, x ∈ (Ideal.span {y j}).radical) :
    x ∈ J.radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨hJP, hP⟩
  have h1 : x * ∏ j ∈ s, y j ∈ P := (hP.radical_le_iff.2 hJP) hxy
  rcases hP.mem_or_mem h1 with h | h
  · exact h
  · obtain ⟨j, hj, hyj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).1 h
    have : Ideal.span {y j} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hyj
    exact (hP.radical_le_iff.2 this) (hx j hj)

theorem eq_of_dominates_of_mem_space {j : ℕ} (F : EquivariantBoundaryVariety k L j) {RB R1 R2 : Subalgebra k L} (h1 : R1 ∈ F.X) (h2 : R2 ∈ F.X)
    (hloc : ∀ x ∈ RB, ∀ y ∈ RB, IsUnitIn RB (x + y) → IsUnitIn RB x ∨ IsUnitIn RB y) (hd1 : Dominates RB R1)
    (hd2 : Dominates RB R2) : R1 = R2 := by
  have : IsLocalRing RB := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    have h1 : IsUnitIn RB ((a : L) + ((1 - a : RB) : L)) := by
      rw [show (a : L) + ((1 - a : RB) : L) = 1 by push_cast; ring]; exact isUnitIn_one RB
    rcases hloc _ a.2 _ (1 - a).2 h1 with h | h
    · exact Or.inl ((isUnitIn_iff_isUnit a).1 h)
    · exact Or.inr ((isUnitIn_iff_isUnit (1 - a)).1 h)
  let L' : LocalSubring L := LocalSubring.mk RB.toSubring (isLocalRing := inferInstanceAs (IsLocalRing RB))
  obtain ⟨B, hle, hlh⟩ := L'.exists_le_valuationSubring
  let O : Subalgebra k L := ⟨B.toSubring.toSubsemiring, fun c => hle (RB.algebraMap_mem c)⟩
  have hval : ∀ x : L, x ∈ O ∨ x⁻¹ ∈ O := fun x => B.mem_or_inv_mem x
  have hdom : Dominates O RB := by
    refine ⟨fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
    have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) := by
      obtain ⟨-, hne, hinv⟩ := hu
      exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
    exact (isUnitIn_iff_isUnit (R := RB) ⟨x, hx.1⟩).2 (hlh.map_nonunit _ hu')
  exact F.var.2 R1 h1 R2 h2 O hval (dominates_trans hdom hd1) (dominates_trans hdom hd2)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase {R : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) R ↔ algebraMap K K' x ∈ R := Iff.rfl

theorem isUnitIn_comapBase_iff {R : Subalgebra k K'} {x : K} : IsUnitIn (comapBase (K := K) R) x ↔ IsUnitIn R (algebraMap K K' x) := by
  simp only [IsUnitIn, mem_comapBase, map_inv₀, ne_eq, map_eq_zero]

theorem dominates_comapBase {R' R : Subalgebra k K'} (h : Dominates R' R) : Dominates (comapBase R') (comapBase (K := K) R) :=
  ⟨fun _ hx => h.1 hx, fun _ hx => ⟨h.1 hx.1, fun hu =>
    (h.2 ⟨hx.1, fun hu' => hx.2 (isUnitIn_comapBase_iff.2 hu')⟩).2 (isUnitIn_comapBase_iff.1 hu)⟩⟩

theorem isUnitIn_or_of_isUnitIn_add_comapBase {R : Subalgebra k K'} (hR : IsLocalSubalgebra k R) :
    ∀ x ∈ comapBase (K := K) R, ∀ y ∈ comapBase (K := K) R, IsUnitIn (comapBase (K := K) R) (x + y) → IsUnitIn (comapBase (K := K) R) x ∨ IsUnitIn (comapBase (K := K) R) y := by
  intro x hx y hy h
  rw [isUnitIn_comapBase_iff, map_add] at h
  rcases hR _ hx _ hy h with h | h
  · exact Or.inl (isUnitIn_comapBase_iff.2 h)
  · exact Or.inr (isUnitIn_comapBase_iff.2 h)

theorem exists_mem_spec_dominates_comapBase {A : Subalgebra k K} {B : Subalgebra k K'} (hAB : ∀ a : A, algebraMap K K' a ∈ B)
    {R0 : Subalgebra k K'} (h : R0 ∈ spec B) : ∃ Rb ∈ spec A, Dominates (comapBase (K := K) R0) Rb := by
  obtain ⟨P, hP, rfl⟩ := h
  let ψ : A →+* B :=
    { toFun := fun a => ⟨algebraMap K K' a, hAB a⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hψ : ∀ a : A, ((ψ a : B) : K') = algebraMap K K' a := fun _ => rfl
  let q : Ideal A := P.comap ψ
  have hq : q.IsPrime := by have := hP; exact Ideal.comap_isPrime ψ P
  have hle : localizationAt A q ≤ comapBase (localizationAt B P) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact mem_comapBase.2 (le_localizationAt B P (hAB ⟨x, hx⟩))
    · have hb' : ψ b ∉ P := hb
      refine mem_comapBase.2 ?_
      rw [map_inv₀, ← hψ]
      exact inv_mem_localizationAt hb'
  refine ⟨localizationAt A q, ⟨q, hq, rfl⟩, hle, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨hle hx, fun hu => hnu ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hq).1 hx
  have hb' : ψ b ∉ P := hb
  rw [isUnitIn_localizationAt_div_iff hq hb]
  intro ha
  have ha' : ψ a ∉ P := by
    rw [isUnitIn_comapBase_iff, map_div₀, ← hψ, ← hψ, isUnitIn_localizationAt_div_iff hP hb'] at hu
    exact hu
  exact ha' ha

end

end ComapBaseDomination

variable (k : Type u) [CommRing k]

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ComapBaseDomination in
theorem firstCenterGeneratorMonomial : FirstCenterGeneratorMonomial k := by
  intro K K' _ _ _ _ _ _ F₀ l X' I R R1 R0 hR _hI hmono hR1 hR0 hd1 hd0 i hi hi0 hfi
  have hR0' := hR0
  obtain ⟨A, -, hAX, hR0A⟩ := hR0'
  have hAB : ∀ a : A, algebraMap K K' a ∈
      Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range X'.v) :=
    fun a => Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)
  have h01 : R0 ≤ R := hd0.1.trans hd1.1
  have hvR : ∀ j, X'.v j ∈ R := fun j =>
    h01 (le_of_mem_spec hR0A (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))
  have hm := hmono R0 hR0
  have hIR0 : I R0 ⊆ R0 := by
    rw [hm]; exact spanIn_subset (fun x hx => hx.2.1)
  have hiR : i ∈ R := h01 (hIR0 hi)
  obtain ⟨g, hgI, hgM⟩ : ∃ g, g ∈ I R0 ∧ g ∈ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π X'.v) R0 := by
    by_contra hc
    push Not at hc
    have he : I R0 ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π X'.v) R0 = ∅ :=
      Set.eq_empty_of_forall_notMem (fun x hx => hc x hx.1 hx.2)
    have : i ∈ spanIn R0 (I R0 ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π X'.v) R0) := hm ▸ hi
    rw [he] at this
    simp [spanIn] at this
    exact hi0 this
  have hgiR : g / i ∈ R := hd1.1 (hfi g hgI)
  let Q : Ideal R := (Ideal.span {(⟨i, hiR⟩ : R)}).radical
  have key : ∀ f₀ : K, ∀ Rb ∈ F₀.X, ∀ R1' ∈ X'.F.X, Dominates R R1' → Dominates (comapBase (K := K) R1') Rb →
      f₀ ∈ F₀.π Rb → ∃ h : algebraMap K K' f₀ ∈ R, (⟨_, h⟩ : R) ∈ Q := by
    intro f₀ Rb hRb R1' hR1' hd hdb hf₀
    obtain ⟨Rb', hRb'A, hdb'⟩ := exists_mem_spec_dominates_comapBase hAB hR0A
    have hRb'X : Rb' ∈ F₀.X := hAX hRb'A
    have heq : Rb = Rb' := eq_of_dominates_of_mem_space F₀ hRb hRb'X (isUnitIn_or_of_isUnitIn_add_comapBase hR) (dominates_trans (dominates_comapBase hd) hdb)
      (dominates_trans (dominates_comapBase (dominates_trans hd1 hd0)) hdb')
    subst heq
    have hfpull : algebraMap K K' f₀ ∈ pullback X'.F.X X'.F.π R := by
      refine Submodule.subset_span ⟨R1', hR1', hd, ?_⟩
      rw [X'.piEq R1' hR1']
      exact Submodule.subset_span ⟨f₀, ⟨Rb, hRb, hdb, hf₀⟩, rfl⟩
    have hfR : algebraMap K K' f₀ ∈ R :=
      spanIn_subset (S := {f | ∃ R' ∈ X'.F.X, Dominates R R' ∧ f ∈ X'.F.π R'})
        (fun g hg => by obtain ⟨R', hR', hd', hg⟩ := hg; exact hd'.1 (boundaryIdeal_subset X'.F hR' hg)) hfpull
    refine ⟨hfR, ?_⟩
    have hfg : algebraMap K K' f₀ ∈ pullToExtension F₀.X F₀.π R0 :=
      Submodule.subset_span ⟨f₀, ⟨Rb, hRb, hdb', hf₀⟩, rfl⟩
    have hbd : algebraMap K K' f₀ * ∏ j, X'.v j ∈ productBoundaryIdeal F₀.X F₀.π X'.v R0 :=
      Submodule.subset_span ⟨_, hfg, rfl⟩
    obtain ⟨-, n, hn⟩ := hgM.2.2 hbd
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
    apply mem_radical_of_mul_prod_mem_radical Finset.univ (fun j => (⟨X'.v j, hvR j⟩ : R))
    · refine ⟨n, Ideal.mem_span_singleton'.2
        ⟨⟨(a : K') * (g / i), R.mul_mem (h01 a.2) hgiR⟩, Subtype.ext ?_⟩⟩
      have ha' : (a : K') * g = (algebraMap K K' f₀ * ∏ j, X'.v j) ^ n := by
        simpa [Subalgebra.smul_def] using ha
      push_cast
      rw [mul_assoc, div_mul_cancel₀ g hi0, ha']
    · intro j _
      obtain ⟨_, h⟩ := mem_radical_span_of_mem_radicalIn (hvR j) (pullback_boundaryIdeal_subset_radicalIn_var X' hvR j hfpull)
      exact h
  refine ⟨hiR, hi0, ?_⟩
  intro f hf
  have hgen : ∀ s ∈ {f | ∃ R' ∈ X'.F.X, Dominates R R' ∧ f ∈ X'.F.π R'}, ∃ hs : s ∈ R, (⟨s, hs⟩ : R) ∈ Q := by
    rintro s ⟨R1', hR1', hd, hs⟩
    rw [X'.piEq R1' hR1'] at hs
    exact mem_ideal_of_mem_spanIn hd.1 Q
      (fun t ht => by
        obtain ⟨f₀, ⟨Rb, hRb, hdb, hf₀⟩, rfl⟩ := ht
        exact key f₀ Rb hRb R1' hR1' hd hdb hf₀) s hs
  obtain ⟨hfR, hq⟩ := mem_ideal_of_mem_spanIn le_rfl Q hgen f hf
  exact mem_radicalIn_of_mem_radical_span hiR hfR hq

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
