import Desingularization.SemistableReduction.FamiliesOverCurves.IntegralClosureFiniteness
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
universe u
namespace Desingularization.SemistableReduction.SemistableModelsOverDvr

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels

namespace FiniteIntegralClosure

variable {A F E : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]

theorem exists_nonZeroDivisor_smul_mem_span {s T : Set E} (hsT : ∀ x ∈ s, ∃ b : nonZeroDivisors A, (b : A) • x ∈ T)
    {x : E} (hx : x ∈ Submodule.span F s) : ∃ b : nonZeroDivisors A, (b : A) • x ∈ Submodule.span A T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb⟩ := hsT x hx
    exact ⟨b, Submodule.subset_span hb⟩
  | zero => exact ⟨1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b₁, h₁⟩ := hx
    obtain ⟨b₂, h₂⟩ := hy
    refine ⟨b₁ * b₂, ?_⟩
    have e : ((b₁ * b₂ : nonZeroDivisors A) : A) • (x + y) = (b₂ : A) • ((b₁ : A) • x) + (b₁ : A) • ((b₂ : A) • y) := by
      simp only [smul_add, Submonoid.coe_mul, mul_smul]
      rw [smul_comm (b₁ : A) (b₂ : A) x]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
  | smul f x _ hx =>
    obtain ⟨b, hb⟩ := hx
    obtain ⟨⟨c, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) f
    refine ⟨d * b, ?_⟩
    have key : ((d : A) : A) • (IsLocalization.mk' F c d • x) = c • x := by
      have h' : (d : A) • IsLocalization.mk' F c d = algebraMap A F c := by
        rw [Algebra.smul_def, mul_comm, IsLocalization.mk'_spec]
      rw [← smul_assoc, h', algebraMap_smul]
    have e : ((d * b : nonZeroDivisors A) : A) • (IsLocalization.mk' F c d • x) = c • ((b : A) • x) := by
      rw [Submonoid.coe_mul, mul_comm, mul_smul, key, smul_comm]
    rw [e]
    exact Submodule.smul_mem _ _ hb

section
variable (k : Type u) (A : Type u) {E : Type u} [Field k] [CommRing A] [Algebra k A] [Field E] [Algebra A E]
  [Algebra k E] [IsScalarTower k A E]

def rangeSupAdjoin (T : Set E) : Subalgebra k E := (IsScalarTower.toAlgHom k A E).range ⊔ Algebra.adjoin k T

variable {k A}

theorem fg_rangeSupAdjoin [hA : Algebra.FiniteType k A] {T : Set E} (hT : T.Finite) : (rangeSupAdjoin k A T).FG := by
  refine Subalgebra.FG.sup ?_ ⟨hT.toFinset, by simp⟩
  rw [← Algebra.map_top]
  exact Subalgebra.FG.map _ hA.out

theorem algebraMap_mem_rangeSupAdjoin (T : Set E) (a : A) : algebraMap A E a ∈ rangeSupAdjoin k A T :=
  Algebra.mem_sup_left (AlgHom.mem_range_self (IsScalarTower.toAlgHom k A E) a)

theorem mem_rangeSupAdjoin_of_mem_span {T : Set E} {y : E} (hy : y ∈ Submodule.span A T) : y ∈ rangeSupAdjoin k A T := by
  induction hy using Submodule.span_induction with
  | mem t ht => exact Algebra.mem_sup_right (Algebra.subset_adjoin ht)
  | zero => exact (rangeSupAdjoin k A T).zero_mem
  | add _ _ _ _ h₁ h₂ => exact (rangeSupAdjoin k A T).add_mem h₁ h₂
  | smul a y _ h => rw [Algebra.smul_def]; exact (rangeSupAdjoin k A T).mul_mem (algebraMap_mem_rangeSupAdjoin T a) h

theorem mem_adjoin_of_mem_rangeSupAdjoin {T : Set E} {y : E} (hy : y ∈ rangeSupAdjoin k A T) : y ∈ Algebra.adjoin A T := by
  have h : rangeSupAdjoin k A T ≤ (Algebra.adjoin A T).restrictScalars k := by
    unfold rangeSupAdjoin
    apply sup_le
    · rintro _ ⟨a, rfl⟩
      rw [Subalgebra.mem_restrictScalars]
      exact (Algebra.adjoin A T).algebraMap_mem a
    · rw [Algebra.adjoin_le_iff]
      intro t ht
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.subset_adjoin ht
  exact h hy

theorem isIntegral_rangeSupAdjoin (T : Set E) {x : E} (hx : IsIntegral A x) : IsIntegral (rangeSupAdjoin k A T) x := by
  let φ : A →+* rangeSupAdjoin k A T :=
    ((IsScalarTower.toAlgHom k A E).codRestrict (rangeSupAdjoin k A T) (fun a => algebraMap_mem_rangeSupAdjoin T a)).toRingHom
  exact IsIntegral.map_of_comp_eq φ (RingHom.id E) (by ext a; rfl) hx

end

end FiniteIntegralClosure

open Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure in
theorem finiteIntegralClosure : FiniteIntegralClosure.{u} := by
  intro p _ k _ _ _ A F E _ _ _ _ _ _ _ _ _ _ _ _
  classical
  letI : Algebra k E := Algebra.compHom E (algebraMap k A)
  haveI : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.IsIntegral F E := Algebra.IsIntegral.of_finite F E
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := E)
  have hint : ∀ x : E, ∃ m : nonZeroDivisors A, IsIntegral A ((m : A) • x) := fun x =>
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors A) (Rₘ := F) x
      (Algebra.IsIntegral.isIntegral x)
  choose m hm using hint
  obtain ⟨T, hTfin, hTint, hsT⟩ : ∃ T : Set E, T.Finite ∧ (∀ t ∈ T, IsIntegral A t) ∧
      ∀ x ∈ (s : Set E), ∃ b : nonZeroDivisors A, (b : A) • x ∈ T :=
    ⟨(fun x => (m x : A) • x) '' (s : Set E), s.finite_toSet.image _,
      by rintro _ ⟨x, -, rfl⟩; exact hm x, fun x hx => ⟨m x, ⟨x, hx, rfl⟩⟩⟩
  have hBfg : (Subalgebra.toSubmodule (Algebra.adjoin A T)).FG := fg_adjoin_of_finite hTfin hTint
  have hinj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
  have hfrac : SpansFractionField (rangeSupAdjoin k A T) := by
    intro x
    have hx : x ∈ Submodule.span F (s : Set E) := hs ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := exists_nonZeroDivisor_smul_mem_span (A := A) (F := F) hsT hx
    have hb0 : algebraMap A E b ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero b.2 (hinj (h.trans (map_zero _).symm))
    have hbA : algebraMap A E (b : A) ∈ rangeSupAdjoin k A T := algebraMap_mem_rangeSupAdjoin (k := k) T (b : A)
    have haA : (b : A) • x ∈ rangeSupAdjoin k A T := mem_rangeSupAdjoin_of_mem_span (k := k) hb
    refine ⟨(b : A) • x, haA, algebraMap A E b, hbA, hb0, ?_⟩
    rw [Algebra.smul_def, mul_div_cancel_left₀ _ hb0]
  obtain ⟨-, T', hT'fin, hT'⟩ := normalizationFinite k (fg_rangeSupAdjoin (k := k) (A := A) hTfin) hfrac
  let M : Submodule A E := Subalgebra.toSubmodule (Algebra.adjoin A T) * Submodule.span A T'
  have hMfg : M.FG := hBfg.mul (Submodule.fg_span hT'fin)
  have hle : Subalgebra.toSubmodule (integralClosure A E) ≤ M := by
    intro x hx
    have hx₁ : IsIntegral (rangeSupAdjoin k A T) x := isIntegral_rangeSupAdjoin T hx
    have hxn : x ∈ (Desingularization.LogRegularModels.normalization (rangeSupAdjoin k A T) : Set E) := NormalizationFinite.mem_normalize_iff_isIntegral.mpr hx₁
    rw [hT'] at hxn
    change x ∈ Submodule.span (rangeSupAdjoin k A T) T' at hxn
    clear hx hx₁
    induction hxn using Submodule.span_induction with
    | mem t ht =>
      simpa using Submodule.mul_mem_mul (M := Subalgebra.toSubmodule (Algebra.adjoin A T))
        (show (1 : E) ∈ Subalgebra.toSubmodule (Algebra.adjoin A T) from (Algebra.adjoin A T).one_mem) (Submodule.subset_span ht)
    | zero => exact M.zero_mem
    | add _ _ _ _ h₁ h₂ => exact M.add_mem h₁ h₂
    | smul a y _ h =>
      have h1 : (a : E) ∈ Subalgebra.toSubmodule (Algebra.adjoin A T) := mem_adjoin_of_mem_rangeSupAdjoin a.2
      have h2 := Submodule.mul_mem_mul h1 h
      have h3 : Subalgebra.toSubmodule (Algebra.adjoin A T) * M ≤ M := by
        simp only [M]
        rw [← mul_assoc]
        have hBB : Subalgebra.toSubmodule (Algebra.adjoin A T) * Subalgebra.toSubmodule (Algebra.adjoin A T) ≤
            Subalgebra.toSubmodule (Algebra.adjoin A T) :=
          (Subalgebra.mul_toSubmodule_le _ _).trans (by rw [sup_idem])
        exact mul_le_mul' hBB le_rfl
      exact h3 h2
  haveI := isNoetherian_of_fg_of_noetherian M hMfg
  have h := (IsNoetherian.noetherian
    ((Subalgebra.toSubmodule (integralClosure A E)).comap M.subtype)).map M.subtype
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle] at h
  exact Module.Finite.iff_fg.mpr h

end Desingularization.SemistableReduction.SemistableModelsOverDvr
