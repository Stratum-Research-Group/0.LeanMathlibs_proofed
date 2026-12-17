import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ClosedAndOpenLoci
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.BoundaryCasts
import Desingularization.WeakFactorization.LogChartChanges.AfterCoordinateBlowup
import Desingularization.WeakFactorization.MonomialTowers.LogMonomialPersistence
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualConditions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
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
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def ExponentTransformRel {R R' : Subalgebra k K} {πR πR' : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (C' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πR')
    (a : Fin C.r → ℕ) (b : Fin C'.r → ℕ) : Prop :=
  ∃ w, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ monomial C a = w * monomial C' b

def exponentTransform {R R' : Subalgebra k K} {πR πR' : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (C' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πR')
    (N : Set (Fin C.r → ℕ)) : Set (Fin C'.r → ℕ) :=
  {b | ∃ a ∈ N, ExponentTransformRel C C' a b}

theorem spanIn_exponentTransform {R R' : Subalgebra k K} {πR πR' : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (C' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πR')
    (htot : ∀ a, ∃ b, ExponentTransformRel C C' a b) (N : Set (Fin C.r → ℕ)) :
    _root_.Desingularization.LogRegularModels.spanIn R' (monomial C' '' exponentTransform C C' N) = _root_.Desingularization.LogRegularModels.spanIn R' (monomial C '' N) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, ⟨a, ha, w, hw, he⟩, rfl⟩
    have hw0 : w ≠ 0 := hw.2.1
    have hb : monomial C' b = w⁻¹ * monomial C a := by
      rw [he, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    rw [SetLike.mem_coe, hb]
    have := Submodule.smul_mem (Submodule.span (↥R') (monomial C '' N)) (⟨w⁻¹, hw.2.2⟩ : ↥R')
      (Submodule.subset_span (Set.mem_image_of_mem _ ha))
    simpa [Subalgebra.smul_def] using this
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, w, hw, he⟩ := htot a
    rw [SetLike.mem_coe, he]
    have := Submodule.smul_mem (Submodule.span (↥R') (monomial C' '' exponentTransform C C' N)) (⟨w, hw.1⟩ : ↥R')
      (Submodule.subset_span (Set.mem_image_of_mem _ ⟨a, ha, w, hw, he⟩))
    simpa [Subalgebra.smul_def] using this

theorem exponentTransform_union {R R' : Subalgebra k K} {πR πR' : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (C' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πR')
    (N1 N2 : Set (Fin C.r → ℕ)) : exponentTransform C C' (N1 ∪ N2) = exponentTransform C C' N1 ∪ exponentTransform C C' N2 := by
  ext b
  simp only [exponentTransform, Set.mem_union]
  constructor
  · rintro ⟨a, ha | ha, h⟩
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨a, Or.inl ha, h⟩
    · exact ⟨a, Or.inr ha, h⟩

theorem exponentTransform_iUnion {R R' : Subalgebra k K} {πR πR' : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (C' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πR')
    {ι : Sort*} (N : ι → Set (Fin C.r → ℕ)) : exponentTransform C C' (⋃ j, N j) = ⋃ j, exponentTransform C C' (N j) := by
  ext b
  simp only [exponentTransform, Set.mem_iUnion]
  constructor
  · rintro ⟨a, ⟨j, ha⟩, h⟩
    exact ⟨j, a, ha, h⟩
  · rintro ⟨j, a, ha, h⟩
    exact ⟨a, ⟨j, ha⟩, h⟩

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem parameter_mem_nonUnits {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (t : Fin C.c) : C.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inr ⟨t, rfl⟩)

private theorem isUnitIn_mul_aux {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x)
    (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

private theorem isUnitIn_one_aux (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private theorem isUnitIn_inv_aux {R : Subalgebra k K} {x : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R x⁻¹ := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

private theorem isUnitIn_pow_aux {R : Subalgebra k K} {x : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one_aux R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul_aux ih hx

private theorem isUnitIn_prod_aux {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ ha hb => isUnitIn_mul_aux ha hb) (isUnitIn_one_aux R) h

private theorem monomial_add_aux {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (a b : Fin C.r → ℕ) : monomial C (a + b) = monomial C a * monomial C b := by
  unfold monomial
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem monomial_zero_aux {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) :
    monomial C 0 = 1 := by
  unfold monomial
  simp

private theorem monomial_nsmul_aux {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (n : ℕ) (a : Fin C.r → ℕ) : monomial C (n • a) = monomial C a ^ n := by
  unfold monomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← pow_mul, mul_comm]

private theorem monomial_sum_aux {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    {ι : Type*} (s : Finset ι) (f : ι → Fin C.r → ℕ) : monomial C (∑ i ∈ s, f i) = ∏ i ∈ s, monomial C (f i) := by
  unfold monomial
  simp only [Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

private theorem monomial_single_aux {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (j : Fin C.r) : monomial C (Pi.single j 1) = ((C.e j : Kˣ) : K) := by
  unfold monomial
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

private theorem spanIn_spanIn_of_le_aux {R R' : Subalgebra k K} (h : R ≤ R') (G : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R G) =
      _root_.Desingularization.LogRegularModels.spanIn R' G := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span (↥R) G := hx
    clear hx
    show x ∈ Submodule.span (↥R') G
    induction hx' using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add z y _ _ hz hy => exact Submodule.add_mem _ hz hy
    | smul a z _ hz =>
      have ha : a • z = (⟨(a : K), h a.2⟩ : ↥R') • z := by simp [Subalgebra.smul_def]
      rw [ha]
      exact Submodule.smul_mem _ _ hz
  · exact Submodule.span_mono Submodule.subset_span

private theorem spanIn_eq_of_unit_mul_aux {R' : Subalgebra k K} {A B : Set K}
    (hAB : ∀ x ∈ A, ∃ w y, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ y ∈ B ∧ x = w * y)
    (hBA : ∀ y ∈ B, ∃ w x, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ x ∈ A ∧ y = w * x) :
    _root_.Desingularization.LogRegularModels.spanIn R' A = _root_.Desingularization.LogRegularModels.spanIn R' B := by
  have key : ∀ {A B : Set K}, (∀ x ∈ A, ∃ w y, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ y ∈ B ∧ x = w * y) →
      Submodule.span (↥R') A ≤ Submodule.span (↥R') B := by
    intro A B hh
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨w, y, hw, hy, rfl⟩ := hh x hx
    have := Submodule.smul_mem (Submodule.span (↥R') B) (⟨w, hw.1⟩ : ↥R') (Submodule.subset_span hy)
    simpa [Subalgebra.smul_def] using this
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact congrArg _ (le_antisymm (key hAB) (key hBA))

private theorem dominates_eq_of_mem_normalizedBlowup_aux {X : _root_.Desingularization.LogRegularModels.Model k K}
    {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π)
    {R R0 R' : Subalgebra k K} (hR : R ∈ X) (hR0 : R0 ∈ X) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) (hd0 : _root_.Desingularization.LogRegularModels.Dominates R' R0) :
    R0 = R := by
  obtain ⟨Rc, hRc, j, hj, hj0, A, hA, hspec, hdc⟩ := hR'
  have hS := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hloc := (hS.spec_iff.mp hspec).1
  obtain ⟨O, hO, hOd⟩ := hS.val_ex hloc
  have hN : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.1
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hN
  exact hN.2 R0 hR0 R hR O hO ⟨hd0.1.trans hOd.1, hd0.2.trans hOd.2⟩ ⟨hd.1.trans hOd.1, hd.2.trans hOd.2⟩

theorem exists_transformed_presentation {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C)
    {R R' : Subalgebra k K} (hR : R ∈ X) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (hB : BoundaryCenter π C R) (P : LogMonomialPresentation π II R) :
    ∃ P' : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R', ∃ ι : Fin P'.coefficient' ≃ Fin P.coefficient',
      (∀ a, ∃ b, ExponentTransformRel P.coordinates P'.coordinates a b) ∧ P'.initialSize = exponentTransform P.coordinates P'.coordinates P.initialSize ∧
      ∀ m, P'.size m = exponentTransform P.coordinates P'.coordinates (P.size (ι m)) := by
  obtain ⟨i₁, i₂, hi₁₂, hCR⟩ := hB P.coordinates P.snc
  have hCR' : C R = _root_.Desingularization.LogRegularModels.spanIn R
      ((fun i => ((P.coordinates.e i : Kˣ) : K)) '' (({i₁, i₂} : Finset (Fin P.coordinates.r)) : Set (Fin P.coordinates.r)) ∪
        P.coordinates.y '' ((∅ : Finset (Fin P.coordinates.c)) : Set (Fin P.coordinates.c))) := by
    rw [hCR]
    congr 1
    simp [Set.image_insert_eq, Set.image_singleton]
  obtain ⟨Cd', g, i₀, ζ, fe, fy, ue, uy, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    Desingularization.WeakFactorization.LogChartChanges.exists_log_coordinates_after_coordinate_blowup k K X π C R R'
      P.coordinates {i₁, i₂} ∅ hX hC hR P.snc (Or.inl ⟨i₁, by simp⟩) hCR' hR' hd
  subst h4
  
  have hE : ∀ l, ∃ (wl : K) (bl : Fin Cd'.r → ℕ), _root_.Desingularization.LogRegularModels.IsUnitIn R' wl ∧
      ((P.coordinates.e l : Kˣ) : K) = wl * monomial Cd' bl := by
    intro l
    have h7l := h7 l
    rcases hfe : fe l with _ | l'
    · rw [hfe] at h7l
      dsimp only at h7l
      by_cases hl : l ∈ ({i₁, i₂} : Finset (Fin P.coordinates.r))
      · rw [if_pos hl] at h7l
        refine ⟨ζ * ue l, Pi.single i₀ 1, isUnitIn_mul_aux h3 (h5 l), ?_⟩
        rw [h7l, monomial_single_aux]
        ring
      · rw [if_neg hl] at h7l
        refine ⟨ue l, 0, h5 l, ?_⟩
        rw [h7l, monomial_zero_aux]
        ring
    · rw [hfe] at h7l
      dsimp only at h7l
      by_cases hl : l ∈ ({i₁, i₂} : Finset (Fin P.coordinates.r))
      · rw [if_pos hl] at h7l
        refine ⟨ζ * ue l, Pi.single i₀ 1 + Pi.single l' 1, isUnitIn_mul_aux h3 (h5 l), ?_⟩
        rw [h7l, monomial_add_aux, monomial_single_aux, monomial_single_aux]
        ring
      · rw [if_neg hl] at h7l
        refine ⟨ue l, Pi.single l' 1, h5 l, ?_⟩
        rw [h7l, monomial_single_aux]
        ring
  choose w β hw hwβ using hE
  have hmono : ∀ a : Fin P.coordinates.r → ℕ,
      monomial P.coordinates a = (∏ l, w l ^ a l) * monomial Cd' (∑ l, a l • β l) := by
    intro a
    rw [monomial_sum_aux]
    simp only [monomial_nsmul_aux]
    show ∏ l, ((P.coordinates.e l : Kˣ) : K) ^ a l = _
    simp only [hwβ, mul_pow, Finset.prod_mul_distrib]
  have hW : ∀ a : Fin P.coordinates.r → ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn R' (∏ l, w l ^ a l) :=
    fun a => isUnitIn_prod_aux _ _ fun l _ => isUnitIn_pow_aux (hw l) (a l)
  have hrel : ∀ a : Fin P.coordinates.r → ℕ, ExponentTransformRel P.coordinates Cd' a (∑ l, a l • β l) :=
    fun a => ⟨_, hW a, hmono a⟩
  
  have hY : ∀ t, ∃ t', fy t = some (Sum.inr t') := by
    intro t
    have h8t := h8 t
    rcases hft : fy t with _ | (l' | t')
    · exfalso
      rw [hft] at h8t
      simp at h8t
      have hnu : P.coordinates.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R' :=
        hd.2 (parameter_mem_nonUnits P.coordinates t)
      have hnu' : P.coordinates.y t ∈ R' ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (P.coordinates.y t) := hnu
      exact hnu'.2 (by rw [h8t]; exact h6 t)
    · exact absurd hft (h10 t l')
    · exact ⟨t', rfl⟩
  choose σ hσ using hY
  have hyσ : ∀ t, P.coordinates.y t = uy t * Cd'.y (σ t) := by
    intro t
    have h8t := h8 t
    rw [hσ t] at h8t
    simpa using h8t
  have hσinj : Function.Injective σ := by
    intro t s hts
    exact h15.1 t s (by rw [hσ t, hσ s, hts]) (by rw [hσ t]; simp)
  have hpull : _root_.Desingularization.LogRegularModels.pullback X II R' = _root_.Desingularization.LogRegularModels.spanIn R' (II R) := by
    unfold _root_.Desingularization.LogRegularModels.pullback
    congr 1
    ext f
    constructor
    · rintro ⟨R0, hR0, hd0, hf⟩
      rwa [dominates_eq_of_mem_normalizedBlowup_aux hX hR hR0 hR' hd hd0] at hf
    · intro hf
      exact ⟨R, hR, hd, hf⟩
  have hpres : _root_.Desingularization.LogRegularModels.pullback X II R' = _root_.Desingularization.LogRegularModels.spanIn R'
      (monomial Cd' '' exponentTransform P.coordinates Cd' P.initialSize ∪
        ⋃ j, (fun b => monomial Cd' b * Cd'.y (σ (P.unit j))) '' exponentTransform P.coordinates Cd' (P.size j)) := by
    rw [hpull, P.presentation_eq, spanIn_spanIn_of_le_aux hd.1]
    apply spanIn_eq_of_unit_mul_aux
    · rintro x (⟨a, ha, rfl⟩ | hx)
      · exact ⟨_, _, hW a, Or.inl ⟨_, ⟨a, ha, hrel a⟩, rfl⟩, hmono a⟩
      · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        obtain ⟨a, ha, rfl⟩ := hxj
        refine ⟨(∏ l, w l ^ a l) * uy (P.unit j), monomial Cd' (∑ l, a l • β l) * Cd'.y (σ (P.unit j)),
          isUnitIn_mul_aux (hW a) (h6 _), Or.inr (Set.mem_iUnion.mpr ⟨j, _, ⟨a, ha, hrel a⟩, rfl⟩), ?_⟩
        dsimp only
        rw [hmono a, hyσ (P.unit j)]
        ring
    · rintro y (⟨b, ⟨a, ha, w0, hw0, hab⟩, rfl⟩ | hy)
      · refine ⟨w0⁻¹, monomial P.coordinates a, isUnitIn_inv_aux hw0, Or.inl ⟨a, ha, rfl⟩, ?_⟩
        rw [hab, ← mul_assoc, inv_mul_cancel₀ hw0.2.1, one_mul]
      · obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
        obtain ⟨b, ⟨a, ha, w0, hw0, hab⟩, rfl⟩ := hyj
        refine ⟨w0⁻¹ * (uy (P.unit j))⁻¹, monomial P.coordinates a * P.coordinates.y (P.unit j),
          isUnitIn_mul_aux (isUnitIn_inv_aux hw0) (isUnitIn_inv_aux (h6 _)),
          Or.inr (Set.mem_iUnion.mpr ⟨j, a, ha, rfl⟩), ?_⟩
        dsimp only
        have hw00 : w0 ≠ 0 := hw0.2.1
        have hu0 : uy (P.unit j) ≠ 0 := (h6 (P.unit j)).2.1
        rw [hab, hyσ (P.unit j)]
        field_simp
  have hnd : (exponentTransform P.coordinates Cd' P.initialSize ∪ ⋃ j, exponentTransform P.coordinates Cd' (P.size j)).Nonempty := by
    obtain ⟨a, ha⟩ := P.nondegenerate
    rcases ha with ha | ha
    · exact ⟨_, Or.inl ⟨a, ha, hrel a⟩⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
      exact ⟨_, Or.inr (Set.mem_iUnion.mpr ⟨j, a, hj, hrel a⟩)⟩
  exact ⟨⟨Cd', h1, P.coefficient', fun j => σ (P.unit j), hσinj.comp P.unit_injective,
    exponentTransform P.coordinates Cd' P.initialSize, fun m => exponentTransform P.coordinates Cd' (P.size m), hpres, hnd⟩,
    Equiv.refl _, fun a => ⟨_, hrel a⟩, rfl, fun m => rfl⟩

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
