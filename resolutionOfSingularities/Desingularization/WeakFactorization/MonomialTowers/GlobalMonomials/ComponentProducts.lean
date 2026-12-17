import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.Pullbacks
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyPrincipalIdeals
import Desingularization.SemistableReduction.SncBlowups.LogRegularCoherentIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def componentProduct : List (Subalgebra k K) → (Subalgebra k K → ℕ) → _root_.Desingularization.LogRegularModels.IdealSheaf k K
  | [], _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal
  | ξ :: l, n => Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) (n ξ)) (componentProduct l n)

private theorem isUnitIn_one' (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private theorem isUnitIn_mul' {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a)
    (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

private theorem isUnitIn_pow' {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (m : ℕ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a ^ m) :=
  ⟨R.pow_mem ha.1 m, pow_ne_zero m ha.2.1, by rw [← inv_pow]; exact R.pow_mem ha.2.2 m⟩

private theorem coe_eq_spanIn_one' (R : Subalgebra k K) : ((R : Set K)) = _root_.Desingularization.LogRegularModels.spanIn R {(1 : K)} := by
  ext f
  show f ∈ R ↔ f ∈ (Submodule.span R {(1 : K)} : Submodule R K)
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hf
    exact ⟨⟨f, hf⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rintro ⟨r, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact r.2

theorem mulIdeal_span_singleton {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : I R = _root_.Desingularization.LogRegularModels.spanIn R {a})
    (hb : J R = _root_.Desingularization.LogRegularModels.spanIn R {b}) : Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R = _root_.Desingularization.LogRegularModels.spanIn R {a * b} := by
  have key : Submodule.span R {f | ∃ x ∈ I R, ∃ y ∈ J R, f = x * y} = Submodule.span R {a * b} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f ⟨x, hx, y, hy, rfl⟩
      rw [ha] at hx
      rw [hb] at hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨r * s, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Submodule.subset_span ⟨a, ?_, b, ?_, rfl⟩
      · rw [ha]; exact Submodule.subset_span rfl
      · rw [hb]; exact Submodule.subset_span rfl
  show ((Submodule.span R _ : Submodule R K) : Set K) = ((Submodule.span R {a * b} : Submodule R K) : Set K)
  rw [key]

theorem powIdeal_span_singleton {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {a : K} (ha : I R = _root_.Desingularization.LogRegularModels.spanIn R {a}) (n : ℕ) :
    Desingularization.SemistableReduction.BallPresentations.powIdeal I n R = _root_.Desingularization.LogRegularModels.spanIn R {a ^ n} := by
  show ((Submodule.span R (I R) ^ n : Submodule R K) : Set K) = ((Submodule.span R {a ^ n} : Submodule R K) : Set K)
  rw [ha]
  show ((Submodule.span R ((Submodule.span R {a} : Submodule R K) : Set K) ^ n : Submodule R K) : Set K) = _
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem closureIdeal_eq_top_of_not_le {ξ R : Subalgebra k K} (h : ¬ R ≤ ξ) : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  ext f
  show (f ∈ R ∧ (R ≤ ξ → f ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ)) ↔ f ∈ (Submodule.span R {(1 : K)} : Submodule R K)
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hf, -⟩
    exact ⟨⟨f, hf⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rintro ⟨r, rfl⟩
    refine ⟨?_, fun h' => absurd h' h⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact r.2

theorem isMonomialIdeal_of_eq_span_singleton {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {g : K} (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π R)
    (hJ : J R = _root_.Desingularization.LogRegularModels.spanIn R {g}) : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J R := by
  show J R = _root_.Desingularization.LogRegularModels.spanIn R (J R ∩ _root_.Desingularization.LogRegularModels.monomials π R)
  rw [hJ]
  show ((Submodule.span R {g} : Submodule R K) : Set K) = ((Submodule.span R (((Submodule.span R {g} : Submodule R K) : Set K) ∩ _root_.Desingularization.LogRegularModels.monomials π R) : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨Submodule.subset_span rfl, hg⟩)
  · rw [Submodule.span_le]
    exact fun x hx => hx.1

variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

open Classical in
theorem exists_generator_componentProduct {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hCd : SncCoordinates Cd) (n : Subalgebra k K → ℕ) :
    ∀ l : List (Subalgebra k K), l.Nodup → (∀ ξ ∈ l, ξ ∈ boundaryComponents X π) →
      ∃ g ∈ _root_.Desingularization.LogRegularModels.monomials π R, componentProduct l n R = _root_.Desingularization.LogRegularModels.spanIn R {g} ∧
        ∀ η ∈ boundaryComponents X π, R ≤ η → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π η g = if η ∈ l then (n η : ℤ) else 0 := by
  have hπR : π R ⊆ R := (F.coherent_ideals.at_pt (isOpenSubspace_self F.normal_variety hX.1) hX.2 hR).1
  have key : ∀ l : List (Subalgebra k K), l.Nodup → (∀ ξ ∈ l, ξ ∈ boundaryComponents X π) →
      ∃ g ∈ _root_.Desingularization.LogRegularModels.monomials π R,
        componentProduct l n R = _root_.Desingularization.LogRegularModels.spanIn R {g} ∧
        ∀ η ∈ boundaryComponents X π, R ≤ η → ∀ i : Fin Cd.r,
          Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R =
            _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e i : Kˣ) : K)} →
          (∀ c, c ≠ i → _root_.Desingularization.LogRegularModels.IsUnitIn η (Cd.e c : K)) →
          ∃ u, _root_.Desingularization.LogRegularModels.IsUnitIn η u ∧
            g = u * (Cd.e i : K) ^ (if η ∈ l then n η else 0) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      refine ⟨1, one_mem_monomials hπR, ?_, ?_⟩
      · rw [componentProduct]
        exact coe_eq_spanIn_one' R
      · intro η _ _ i _ _
        exact ⟨1, isUnitIn_one' η, by simp⟩
    | cons ξ l ih =>
      intro hnd hl
      rw [List.nodup_cons] at hnd
      obtain ⟨hξl, hnd⟩ := hnd
      have hξ : ξ ∈ boundaryComponents X π := hl ξ (by simp)
      obtain ⟨g, hgm, hgeq, hinv⟩ := ih hnd (fun η hη => hl η (List.mem_cons_of_mem _ hη))
      by_cases hRξ : R ≤ ξ
      · obtain ⟨i₀, hcl₀, hu₀, hgen₀⟩ := exists_log_coordinate_of_component F hX hR Cd hCd hξ hRξ
        refine ⟨(Cd.e i₀ : K) ^ n ξ * g,
          mul_mem_monomials (pow_mem_monomials hπR (log_coordinate_mem_monomials F hX hR Cd hCd i₀) (n ξ)) hgm, ?_, ?_⟩
        · rw [componentProduct]
          exact mulIdeal_span_singleton (powIdeal_span_singleton hcl₀ (n ξ)) hgeq
        · intro η hη hRη i hcl hu
          by_cases hηξ : η = ξ
          · subst hηξ
            have hi : i₀ = i := by
              by_contra h
              exact hgen₀.2.1 (hu i₀ h)
            subst hi
            obtain ⟨u, hu', hgu⟩ := hinv η hη hRη i₀ hcl hu
            refine ⟨u, hu', ?_⟩
            rw [hgu, if_neg hξl, if_pos (by simp), pow_zero, mul_one, mul_comm]
          · have hi : i₀ ≠ i := by
              rintro rfl
              have hξs := (F.normal_variety.gen hX.1 hR).mpr ⟨hξ.1, hRξ⟩
              have hηs := (F.normal_variety.gen hX.1 hR).mpr ⟨hη.1, hRη⟩
              exact hηξ (eq_of_closureIdeal_eq F hξs hηs (hcl₀.trans hcl.symm)).symm
            obtain ⟨u, hu', hgu⟩ := hinv η hη hRη i hcl hu
            refine ⟨(Cd.e i₀ : K) ^ n ξ * u, isUnitIn_mul' (isUnitIn_pow' (hu i₀ hi) _) hu', ?_⟩
            have hmem : (η ∈ ξ :: l) ↔ η ∈ l := by simp [hηξ]
            rw [hgu, if_congr hmem rfl rfl, mul_assoc]
      · have hcl₀ := closureIdeal_eq_top_of_not_le (K := K) (ξ := ξ) (R := R) hRξ
        refine ⟨1 ^ n ξ * g, by rw [one_pow, one_mul]; exact hgm, ?_, ?_⟩
        · rw [componentProduct]
          exact mulIdeal_span_singleton (powIdeal_span_singleton hcl₀ (n ξ)) hgeq
        · intro η hη hRη i hcl hu
          have hηξ : η ≠ ξ := by
            rintro rfl
            exact hRξ hRη
          obtain ⟨u, hu', hgu⟩ := hinv η hη hRη i hcl hu
          have hmem : (η ∈ ξ :: l) ↔ η ∈ l := by simp [hηξ]
          refine ⟨u, hu', ?_⟩
          rw [hgu, if_congr hmem rfl rfl, one_pow, one_mul]
  intro l hnd hl
  obtain ⟨g, hgm, hgeq, hinv⟩ := key l hnd hl
  refine ⟨g, hgm, hgeq, ?_⟩
  intro η hη hRη
  obtain ⟨i, hcl, hu, hgen⟩ := exists_log_coordinate_of_component F hX hR Cd hCd hη hRη
  obtain ⟨u, hu', hgu⟩ := hinv η hη hRη i hcl hu
  have hp := isPoint_of_mem F.normal_variety hX.1 hη.1
  have hπη : π η ⊆ η := (F.coherent_ideals.at_pt (isOpenSubspace_self F.normal_variety hX.1) hX.2 hη.1).1
  rw [hgu, ord_unit_mul F hp hη.2 hu', ord_pow F hp hη.2 hπη hgen.1, ord_log_coordinate F Cd.e i hgen hu i, if_pos rfl,
    mul_one]
  split_ifs <;> simp

theorem isCoherentIdeal_componentProduct {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (n : Subalgebra k K → ℕ) :
    ∀ l : List (Subalgebra k K), (∀ ξ ∈ l, ξ ∈ boundaryComponents X π) → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (componentProduct l n) := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [componentProduct]
    exact (F.coherent_ideals.ops hX.2 hX.2).2.2.2.2
  | cons ξ l ih =>
    intro hl
    have hξ : ξ ∈ boundaryComponents X π := hl ξ (by simp)
    have hne : ξ ≠ ⊤ := by
      rintro rfl
      obtain ⟨-, g, hg, hgu, -⟩ := hξ.2
      exact hgu ⟨Algebra.mem_top, hg.2.1, Algebra.mem_top⟩
    have hcl := (F.coherent_ideals.closure hX.1 hξ.1 hne).1
    have hrest := ih (fun η hη => hl η (List.mem_cons_of_mem _ hη))
    rw [componentProduct]
    exact (F.coherent_ideals.ops ((F.coherent_ideals.ops hcl hcl).2.2.1 (n ξ)) hrest).1

theorem componentProduct_isPrincipalAt_and_isMonomial {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (n : Subalgebra k K → ℕ)
    (l : List (Subalgebra k K)) (hnd : l.Nodup) (hl : ∀ ξ ∈ l, ξ ∈ boundaryComponents X π) {R : Subalgebra k K}
    (hR : R ∈ X) :
    Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (componentProduct l n) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (componentProduct l n) R := by
  obtain ⟨Cd, hCd⟩ := hX.4 R hR
  obtain ⟨g, hgm, hgeq, -⟩ := exists_generator_componentProduct F hX hR Cd hCd n l hnd hl
  exact ⟨⟨g, hgeq⟩, isMonomialIdeal_of_eq_span_singleton hgm hgeq⟩

theorem exists_list_components {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) :
    ∃ l : List (Subalgebra k K), l.Nodup ∧ ∀ ξ, ξ ∈ l ↔ ξ ∈ boundaryComponents X π := by
  have hfin := boundaryComponents_finite F hX
  refine ⟨hfin.toFinset.toList, Finset.nodup_toList _, fun ξ => ?_⟩
  simp

theorem div_mem_of_ord_le {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    {m m' : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ _root_.Desingularization.LogRegularModels.monomials π R)
    (h : ∀ ξ ∈ boundaryComponents X π, R ≤ ξ → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ m ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ m') : m' / m ∈ R := by
  have hmR := monomials_congr (pullback_self F hX hR)
  refine (F.local_toric_structure.div K X π X (isGoodModelOver_self F hX) R hR m (by rw [hmR]; exact hm) m'
    (by rw [hmR]; exact hm')).mpr ?_
  rintro ξ ⟨hξX, hRξ, hξc⟩
  rw [ord_congr (pullback_self F hX hξX), ord_congr (pullback_self F hX hξX)]
  exact h ξ ⟨hξX, (isBoundaryComponent_congr (pullback_self F hX hξX)).mp hξc⟩ hRξ

theorem componentProduct_ord_eq {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (l : List (Subalgebra k K))
    (hnd : l.Nodup) (hl : ∀ ξ, ξ ∈ l ↔ ξ ∈ boundaryComponents X π) {R : Subalgebra k K} (hR : R ∈ X) {s : K}
    (hs : s ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    componentProduct l (fun ξ => (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ s).toNat) R = _root_.Desingularization.LogRegularModels.spanIn R {s} := by
  obtain ⟨Cd, hCd⟩ := hX.4 R hR
  have hπR : π R ⊆ R := (F.coherent_ideals.at_pt (isOpenSubspace_self F.normal_variety hX.1) hX.2 hR).1
  have hmR := monomials_congr (pullback_self F hX hR)
  have hdiv := (F.local_toric_structure.div K X π X (isGoodModelOver_self F hX) R hR 1
    (by rw [hmR]; exact one_mem_monomials hπR) s (by rw [hmR]; exact hs)).mp (by rw [div_one]; exact hs.1)
  have hnn : ∀ η ∈ boundaryComponents X π, R ≤ η →
      0 ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π η s := by
    intro η hη hRη
    have h := hdiv η ⟨hη.1, hRη, (isBoundaryComponent_congr (pullback_self F hX hη.1)).mpr hη.2⟩
    rwa [ord_congr (pullback_self F hX hη.1), ord_congr (pullback_self F hX hη.1), ord_one hη.2] at h
  obtain ⟨g, hgm, hgeq, hord⟩ := exists_generator_componentProduct F hX hR Cd hCd
    (fun ξ => (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ s).toNat) l hnd
    (fun ξ h => (hl ξ).mp h)
  have h1 : s / g ∈ R := div_mem_of_ord_le F hX hR hgm hs (fun η hη hRη => by
    rw [hord η hη hRη, if_pos ((hl η).mpr hη)]
    exact (Int.toNat_of_nonneg (hnn η hη hRη)).le)
  have h2 : g / s ∈ R := div_mem_of_ord_le F hX hR hs hgm (fun η hη hRη => by
    rw [hord η hη hRη, if_pos ((hl η).mpr hη)]
    exact Int.self_le_toNat _)
  rw [hgeq]
  show ((Submodule.span R {g} : Submodule R K) : Set K) = ((Submodule.span R {s} : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨g / s, h2⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact div_mul_cancel₀ g hs.2.1
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨s / g, h1⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact div_mul_cancel₀ s hgm.2.1

end

end Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials
