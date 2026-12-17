import Desingularization.WeakFactorization.BarycentricBlowups.ClosureIdeals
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
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BarycentricBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open scoped Pointwise

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]

private theorem pow_mem_monomials_of_one_mem {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.monomials π R) (n : ℕ) :
    x ^ n ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate.mul_mem_monomials ih hx

theorem prod_pow_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R) {r : ℕ} (f : Fin r → K)
    (hf : ∀ i, f i ∈ _root_.Desingularization.LogRegularModels.monomials π R) (a : Fin r → ℕ) (s : Finset (Fin r)) : (∏ i ∈ s, f i ^ a i) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  classical
  exact Finset.prod_induction _ (· ∈ _root_.Desingularization.LogRegularModels.monomials π R)
    (fun x y hx hy => SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate.mul_mem_monomials hx hy) h1
    (fun i _ => pow_mem_monomials_of_one_mem h1 (hf i) (a i))

include F

theorem order_prod_pow {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π ξ)
    {r : ℕ} (f : Fin r → K) (hf : ∀ i, f i ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) (a : Fin r → ℕ) (s : Finset (Fin r)) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (∏ i ∈ s, f i ^ a i) = ∑ i ∈ s, (a i : ℤ) * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (f i) := by
  classical
  have h0 : ToricResolution.ord π ξ 1 = 0 := ToricResolution.OrderLattices.ord_one F.local_toric_structure hp hc h1
  have hpow : ∀ x : K, x ∈ _root_.Desingularization.LogRegularModels.monomials π ξ → ∀ n : ℕ,
      ToricResolution.ord π ξ (x ^ n) = (n : ℤ) * ToricResolution.ord π ξ x := by
    intro x hx n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [pow_succ, ToricResolution.MonomialIdeals.ord_mul F.local_toric_structure hp hc
        (pow_mem_monomials_of_one_mem h1 hx n) hx, ih]
      push_cast
      ring
  refine Finset.induction_on s ?_ ?_
  · simp [h0]
  · intro j s hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      ToricResolution.MonomialIdeals.ord_mul F.local_toric_structure hp hc
        (pow_mem_monomials_of_one_mem h1 (hf j) (a j)) (prod_pow_mem_monomials h1 f hf a s),
      ih, hpow _ (hf j)]

theorem exists_coordinate_index {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {R : Subalgebra k K}
    (hR : R ∈ V) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) :
    ∃ idx : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R → Fin Cd.r, Function.Injective idx ∧
      ∀ ξ, (∀ c, c ≠ idx ξ → _root_.Desingularization.LogRegularModels.IsUnitIn ξ.1 (Cd.e c : K)) ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ.1 (Cd.e (idx ξ) : K) := by
  classical
  obtain ⟨hX, hπ₀, hV, hVX, -⟩ := id hG
  have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) :=
    ToricResolution.ImageLattices.isIdealSheaf_pullback F.coherent_ideals hX hV hVX hπ₀
  have key : ∀ ξ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R,
      ∃ i : Fin Cd.r, SemistableReduction.SingularLocusIdeals.closureIdeal ξ.1 R = _root_.Desingularization.LogRegularModels.spanIn R {(Cd.e i : K)} ∧
        (∀ c, c ≠ i → _root_.Desingularization.LogRegularModels.IsUnitIn ξ.1 (Cd.e c : K)) ∧
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ.1 (Cd.e i : K) := by
    intro ξ
    obtain ⟨hξV, hRξ, hξb⟩ := ξ.2
    exact component_coordinate' F hV hcoh hR Cd hCd hξV hξb hRξ
  choose idx hidx using key
  refine ⟨idx, ?_, fun ξ => ⟨(hidx ξ).2.1, (hidx ξ).2.2⟩⟩
  have hs : ∀ ζ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R,
      ζ.1 ∈ _root_.Desingularization.LogRegularModels.spec R := by
    intro ζ
    obtain ⟨hζV, hRζ, -⟩ := ζ.2
    exact (F.normal_variety.gen hV hR).2 ⟨hζV, hRζ⟩
  intro ξ ξ' h
  have hc : SemistableReduction.SingularLocusIdeals.closureIdeal ξ.1 R = SemistableReduction.SingularLocusIdeals.closureIdeal ξ'.1 R := by
    rw [(hidx ξ).1, (hidx ξ').1, h]
  exact Subtype.ext (eq_of_closureIdeal_eq F (hs ξ) (hs ξ') hc)

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem order_at {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {R : Subalgebra k K}
    (hR : R ∈ V) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd)
    (idx : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R → Fin Cd.r)
    (hidx : ∀ ξ, (∀ c, c ≠ idx ξ → _root_.Desingularization.LogRegularModels.IsUnitIn ξ.1 (Cd.e c : K)) ∧
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ.1 (Cd.e (idx ξ) : K))
    (ξ : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {m : K} (a : Fin Cd.r → ℕ) (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R (m / ∏ i, (Cd.e i : K) ^ a i)) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ.1 m = a (idx ξ) := by
  classical
  obtain ⟨-, hRξ, -⟩ := ξ.2
  obtain ⟨hunit, hgen⟩ := hidx ξ
  have hu : _root_.Desingularization.LogRegularModels.IsUnitIn ξ.1 (m / ∏ i, (Cd.e i : K) ^ a i) :=
    SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isUnitIn_of_le hRξ ha
  have hrest : _root_.Desingularization.LogRegularModels.IsUnitIn ξ.1 (∏ i ∈ Finset.univ.erase (idx ξ), (Cd.e i : K) ^ a i) :=
    SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isUnitIn_prod _ _
      (fun i hi => SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isUnitIn_pow (hunit i (Finset.ne_of_mem_erase hi)) _)
  have hne : (∏ i ∈ Finset.univ.erase (idx ξ), (Cd.e i : K) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (Cd.e i).ne_zero)
  have hsplit : (∏ i, (Cd.e i : K) ^ a i) = (Cd.e (idx ξ) : K) ^ a (idx ξ) * ∏ i ∈ Finset.univ.erase (idx ξ), (Cd.e i : K) ^ a i :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
  have h2 : _root_.Desingularization.LogRegularModels.IsUnitIn ξ.1 (m / (Cd.e (idx ξ) : K) ^ ((a (idx ξ) : ℕ) : ℤ)) := by
    have heq : m / (Cd.e (idx ξ) : K) ^ ((a (idx ξ) : ℕ) : ℤ) =
        (m / ∏ i, (Cd.e i : K) ^ a i) * ∏ i ∈ Finset.univ.erase (idx ξ), (Cd.e i : K) ^ a i := by
      rw [hsplit, ← div_div, div_mul_cancel₀ _ hne, zpow_natCast]
    rw [heq]
    exact SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isUnitIn_mul hu hrest
  exact ToricResolution.MonomialGenerators.ord_eq_of_isUnit_div_zpow hgen h2

theorem weightedSum_at {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R))
    (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (T : Finset (Fin Cd.r)) (hTc : T.card = (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard)
    (hT : ∀ i, i ∈ T ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn η (Cd.e i : K)) {m : K} (a : Fin Cd.r → ℕ)
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R (m / ∏ i, (Cd.e i : K) ^ a i)) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum V (_root_.Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) m = ∑ i ∈ T, (a i : ℚ) := by
  classical
  obtain ⟨idx, hinj, hidx⟩ := exists_coordinate_index F hG hR Cd hCd
  have hfin : (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).Finite :=
    F.local_toric_structure.fin K X π₀ V hG η hηV
  have hsub : ∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η,
      ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R := by
    intro ζ hζ
    simp only [ToricResolution.components, Set.mem_ofPred_eq] at hζ ⊢
    exact ⟨hζ.1, le_trans hRη hζ.2.1, hζ.2.2⟩
  letI : Fintype (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η) := hfin.fintype
  let j : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η → Fin Cd.r :=
    fun ζ => idx ⟨ζ.1, hsub ζ.1 ζ.2⟩
  have hj_inj : Function.Injective j := by
    intro ζ ζ' h
    have h' := congrArg Subtype.val (hinj h)
    exact Subtype.ext h'
  have hj_mem : ∀ ζ, j ζ ∈ T := by
    intro ζ
    rw [hT]
    intro hu
    obtain ⟨-, hηζ, -⟩ := ζ.2
    obtain ⟨-, hgen⟩ := hidx ⟨ζ.1, hsub ζ.1 ζ.2⟩
    obtain ⟨-, hnu, -⟩ := hgen
    exact hnu (SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isUnitIn_of_le hηζ hu)
  have hord : ∀ ζ, ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ.1 m = a (j ζ) :=
    fun ζ => order_at F hG hR Cd hCd idx hidx ⟨ζ.1, hsub ζ.1 ζ.2⟩ a ha
  have himg : Finset.univ.image j = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨ζ, -, rfl⟩ := Finset.mem_image.1 hi
      exact hj_mem ζ
    · rw [Finset.card_image_of_injective _ hj_inj, Finset.card_univ, hTc, ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card]
  unfold ToricResolution.weightedOrderSum
  rw [finsum_eq_sum_of_fintype, ← himg, Finset.sum_image (fun x _ y _ h => hj_inj h)]
  refine Finset.sum_congr rfl (fun ζ _ => ?_)
  rw [hord ζ]
  push_cast
  ring

theorem starIdeal_eq {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {η : Subalgebra k K} (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    (N : ℕ) {R : Subalgebra k K} (hR : R ∈ V) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.starIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N R = Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) N R := by
  classical
  obtain ⟨hX, hπ₀, hV, hVX, -⟩ := id hG
  have h1R : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) R :=
    ToricResolution.OrderLattices.one_mem_mono F.coherent_ideals hG hR
  by_cases hRη : R ≤ η
  swap
  · have hsubR : _root_.Desingularization.LogRegularModels.pullback X π₀ R ⊆ (R : Set K) := by
      intro x hx
      obtain ⟨-, -, hrad⟩ := h1R
      obtain ⟨hxR, -⟩ := hrad hx
      exact hxR
    rw [ToricResolution.MonomialIdeals.starIdeal_eq_self_of_not_le hsubR hRη,
      SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.powIdeal_eq_span_pow]
    have hone : Submodule.span ↥R (SemistableReduction.SingularLocusIdeals.closureIdeal η R) = 1 := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro f hf
        obtain ⟨hfR, -⟩ := hf
        exact Submodule.mem_one.mpr ⟨⟨f, hfR⟩, rfl⟩
      · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span (one_mem_closureIdeal_of_not_le F hRη)
    rw [hone, one_pow]
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_one]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  obtain ⟨Cd, hCd⟩ := hsnc R hR
  have hCd' : SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd := hCd
  obtain ⟨T, hTc, hcl, hT⟩ := closureIdeal_at F hG hηV hη hR hRη Cd hCd'
  have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) :=
    ToricResolution.ImageLattices.isIdealSheaf_pullback F.coherent_ideals hX hV hVX hπ₀
  have hE : ∀ i, (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) R :=
    coordinate_mem_monomials F hV hcoh hR Cd hCd'
  have hER : ∀ i, (Cd.e i : K) ∈ R := by
    intro i
    obtain ⟨h, -⟩ := hE i
    exact h
  have hPne : ∀ a : Fin Cd.r → ℕ, (∏ i, (Cd.e i : K) ^ a i) ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (Cd.e i).ne_zero)
  have hP : ∀ a : Fin Cd.r → ℕ, (∏ i, (Cd.e i : K) ^ a i) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) R :=
    fun a => prod_pow_mem_monomials h1R (fun i => (Cd.e i : K)) hE a Finset.univ
  have hw : ∀ (m : K) (a : Fin Cd.r → ℕ), _root_.Desingularization.LogRegularModels.IsUnitIn R (m / ∏ i, (Cd.e i : K) ^ a i) →
      ToricResolution.weightedOrderSum V (_root_.Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) m = ∑ i ∈ T, (a i : ℚ) :=
    fun m a ha => weightedSum_at F hG hηV hR hRη Cd hCd' T hTc hT a ha
  have hEFT := isEssentiallyFiniteType_of_mem F.normal_variety hV hR
  have hmono : ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) R,
      ∃ a : Fin Cd.r → ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn R (m / ∏ i, (Cd.e i : K) ^ a i) := by
    intro m hm
    obtain ⟨hmR, hm0, hrad⟩ := hm
    exact F.snc_log_coordinates.mono Cd hEFT hCd' m hmR hm0 hrad
  have hJ : Submodule.span ↥R (SemistableReduction.SingularLocusIdeals.closureIdeal η R) =
      Submodule.span ↥R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))) := by
    rw [hcl]
    exact Submodule.span_eq _
  have hI1 : Submodule.span ↥R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))) ≤ 1 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, -, rfl⟩
    exact Submodule.mem_one.mpr ⟨⟨_, hER i⟩, rfl⟩
  have hPI : ∀ a : Fin Cd.r → ℕ, (∏ i, (Cd.e i : K) ^ a i) ∈
      Submodule.span ↥R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))) ^ (∑ i ∈ T, a i) := by
    intro a
    have key : ∀ s : Finset (Fin Cd.r), (∏ i ∈ s, (Cd.e i : K) ^ a i) ∈
        Submodule.span ↥R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))) ^ (∑ i ∈ s, if i ∈ T then a i else 0) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
        exact Submodule.mem_one.mpr ⟨1, map_one _⟩
      · intro j s hj ih
        rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
        refine Submodule.mul_mem_mul ?_ ih
        split_ifs with hjT
        · have hj' : (Cd.e j : K) ∈ Submodule.span ↥R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))) :=
            Submodule.subset_span ⟨j, hjT, rfl⟩
          exact Submodule.pow_mem_pow _ hj' (a j)
        · rw [pow_zero]
          exact Submodule.mem_one.mpr ⟨⟨_, pow_mem (hER j) _⟩, rfl⟩
    have := key Finset.univ
    rwa [Finset.sum_ite_mem, Finset.univ_inter] at this
  have hpowset : ∀ n : ℕ, ∀ x ∈ ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))) ^ n,
      ∃ a : Fin Cd.r → ℕ, x = ∏ i, (Cd.e i : K) ^ a i ∧ ∑ i ∈ T, a i = n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, Set.mem_one] at hx
      exact ⟨0, by simp [hx], by simp⟩
    | succ n ih =>
      intro x hx
      rw [pow_succ, Set.mem_mul] at hx
      obtain ⟨y, hy, z, ⟨t, ht, rfl⟩, rfl⟩ := hx
      obtain ⟨a, rfl, ha⟩ := ih y hy
      refine ⟨a + Pi.single t 1, ?_, ?_⟩
      · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        congr 1
        rw [Fintype.prod_eq_single t (fun i hi => by simp [hi])]
        simp
      · simp [Finset.sum_add_distrib, ha, Finset.sum_pi_single', Finset.mem_coe.mp ht]
  unfold ToricResolution.starIdeal _root_.Desingularization.LogRegularModels.spanIn
  rw [SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.powIdeal_eq_span_pow, hJ]
  refine SetLike.coe_set_eq.mpr (le_antisymm ?_ ?_)
  · rw [Submodule.span_le]
    rintro m ⟨hm, hmN⟩
    obtain ⟨a, ha⟩ := hmono m hm
    have hN : N ≤ ∑ i ∈ T, a i := by
      have h := hmN hRη
      rw [hw m a ha] at h
      exact_mod_cast h
    have hPa := pow_le_pow_right_of_le_one' hI1 hN (hPI a)
    obtain ⟨hu, -, -⟩ := ha
    have hm' : m = (m / ∏ i, (Cd.e i : K) ^ a i) * ∏ i, (Cd.e i : K) ^ a i :=
      (div_mul_cancel₀ _ (hPne a)).symm
    rw [hm']
    have h := Submodule.smul_mem _ (⟨_, hu⟩ : ↥R) hPa
    rwa [Subalgebra.smul_def, smul_eq_mul] at h
  · rw [Submodule.span_pow]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨a, rfl, hsum⟩ := hpowset N x hx
    refine ⟨hP a, fun _ => ?_⟩
    rw [hw _ a (by rw [div_self (hPne a)]; exact SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isUnitIn_one R)]
    exact_mod_cast hsum.ge

end

theorem normalizedBlowup_congr {k K : Type u} [Field k] [Field K] [Algebra k K] {V : _root_.Desingularization.LogRegularModels.Model k K} {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ V, I R = J R) : _root_.Desingularization.LogRegularModels.normalizedBlowup V I = _root_.Desingularization.LogRegularModels.normalizedBlowup V J := by
  ext R'
  simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, rest⟩
    exact ⟨R, hR, by rwa [← h R hR]⟩
  · rintro ⟨R, hR, rest⟩
    exact ⟨R, hR, by rwa [h R hR]⟩

end Desingularization.WeakFactorization.BarycentricBlowups
