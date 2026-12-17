import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts.BirationalAlgebraFacts
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialGenerator
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadical
import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealSimplicial
import Desingularization.SemistableReduction.SncBlowups.BoundaryComponents
import Desingularization.SemistableReduction.SncBlowups.BoundaryFaces
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem mem_nonUnits_iff_aux {R : Subalgebra k K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x :=
  Iff.rfl

theorem isPoint_of_mem (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  exact (hB.pt (isPoint_of_mem hV hX hR)).1

theorem isEssentiallyFiniteType_of_mem (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA.1, hA.2.1, hRA⟩

theorem isOpenSubspace_self (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) : _root_.Desingularization.LogRegularModels.IsOpenSubspace X X := by
  exact ⟨subset_rfl, fun R hR => hV.pt hX hR⟩

theorem monomials_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : _root_.Desingularization.LogRegularModels.monomials π R = _root_.Desingularization.LogRegularModels.monomials π' R := by
  unfold _root_.Desingularization.LogRegularModels.monomials
  rw [h]

theorem isBoundaryComponent_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (h : π ξ = π' ξ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ ↔ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π' ξ := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint _root_.Desingularization.LogRegularModels.IsLogRegular
  rw [monomials_congr h, h]

noncomputable def orderAlong (ξ : Subalgebra k K) (M : Set K) (x : K) : ℤ := by
  classical
  exact if h : ∃ n : ℤ, ∃ g ∈ M, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ g ∧ (∀ m ∈ M, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n) then
    h.choose else 0

theorem ord_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (h : π ξ = π' ξ) (x : K) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ x = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π' ξ x := by
  have hm := monomials_congr (R := ξ) h
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
  generalize _root_.Desingularization.LogRegularModels.monomials π ξ = M at hm ⊢
  subst hm
  rfl

noncomputable def generatorOf (ξ : Subalgebra k K) (M S : Set K) : K := by
  classical
  exact if h : ∃ g ∈ M, S = _root_.Desingularization.LogRegularModels.spanIn ξ {g} then h.choose else 0

noncomputable def generator (π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) : K := generatorOf ξ (_root_.Desingularization.LogRegularModels.monomials π ξ) (J ξ)

noncomputable def exponent (π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) : ℤ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (generator π J ξ)

theorem generator_spec {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (h : ∃ g ∈ _root_.Desingularization.LogRegularModels.monomials π ξ, J ξ = _root_.Desingularization.LogRegularModels.spanIn ξ {g}) :
    generator π J ξ ∈ _root_.Desingularization.LogRegularModels.monomials π ξ ∧ J ξ = _root_.Desingularization.LogRegularModels.spanIn ξ {generator π J ξ} := by
  unfold generator generatorOf
  rw [dif_pos h]
  exact h.choose_spec

theorem exponent_congr {π π' J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hπ : π ξ = π' ξ) (hJ : J ξ = J' ξ) :
    exponent π J ξ = exponent π' J' ξ := by
  unfold exponent generator
  rw [monomials_congr hπ, hJ, ord_congr hπ]

theorem spanIn_spanIn {R ξ : Subalgebra k K} (h : R ≤ ξ) (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn ξ (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn ξ S := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_spanIn_of_le h S

variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

theorem pullback_self {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X) :
    _root_.Desingularization.LogRegularModels.pullback X π R = π R := by
  exact F.coherent_ideals.pull_self hX.is_variety hX.is_ideal hR

theorem isGoodModelOver_self {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π X := by
  refine ⟨hX.is_variety, hX.is_ideal, hX.is_variety,
    fun R hR => ⟨R, hR, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.dominates_self R⟩, fun R hR => ?_⟩
  obtain ⟨C, -⟩ := hX.snc R hR
  show Nonempty (_root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π R))
  rw [pullback_self F hX hR]
  exact ⟨C⟩

def boundaryComponents (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Set (Subalgebra k K) := {ξ | ξ ∈ X ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ}

theorem boundaryComponents_finite {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) : (boundaryComponents X π).Finite := by
  refine (F.local_toric_structure.strata K X π X (isGoodModelOver_self F hX)).subset ?_
  rintro ξ ⟨hξ, hc⟩
  exact ⟨hξ, ((isBoundaryComponent_congr (pullback_self F hX hξ)).mpr hc).1⟩

theorem exponent_eq_ord {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) {g : K}
    (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) (hJ : J ξ = _root_.Desingularization.LogRegularModels.spanIn ξ {g}) : exponent π J ξ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ g := by
  have hspec := generator_spec (π := π) (J := J) (ξ := ξ) ⟨g, hg, hJ⟩
  have hg0 : g ≠ 0 := hg.2.1
  have h1 : generator π J ξ ∈ _root_.Desingularization.LogRegularModels.spanIn ξ {g} := by
    rw [← hJ, hspec.2]
    exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_spanIn ξ _ (Set.mem_singleton _)
  have h2 : g ∈ _root_.Desingularization.LogRegularModels.spanIn ξ {generator π J ξ} := by
    rw [← hspec.2, hJ]
    exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_spanIn ξ _ (Set.mem_singleton _)
  obtain ⟨b, hb, hbg⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff.mp h1
  obtain ⟨a, ha, hag⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff.mp h2
  have hab : a * b = 1 := by
    have h3 : (a * b) * g = 1 * g := by
      rw [mul_assoc, ← hbg, ← hag, one_mul]
    exact mul_right_cancel₀ hg0 h3
  have hbu : _root_.Desingularization.LogRegularModels.IsUnitIn ξ b := by
    have hinv : b⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hab)
    exact ⟨hb, right_ne_zero_of_mul_eq_one hab, hinv ▸ ha⟩
  unfold exponent
  rw [hbg]
  exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.ord_unit_mul hbu g

theorem exponent_eq_ord_of_generator {X : _root_.Desingularization.LogRegularModels.Model k K} {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hJi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X)
    {g : K} (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hJ : J R = _root_.Desingularization.LogRegularModels.spanIn R {g}) {ξ : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π) (hRξ : R ≤ ξ) :
    exponent π J ξ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ g := by
  have hξX := hξ.1
  have hJξ : J ξ = _root_.Desingularization.LogRegularModels.spanIn ξ {g} := by
    rw [F.coherent_ideals.gen hX.is_variety hJi hR hξX hRξ, hJ]
    exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_spanIn_of_le hRξ {g}
  exact exponent_eq_ord F (isPoint_of_mem F.normal_variety hX.is_variety hξX) hξ.2
    (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_monomials_of_le F.coherent_ideals hX.is_variety hX.is_ideal hR hξX hRξ hg) hJξ

theorem eq_of_closureIdeal_eq {R ξ η : Subalgebra k K} (hξ : ξ ∈ _root_.Desingularization.LogRegularModels.spec R) (hη : η ∈ _root_.Desingularization.LogRegularModels.spec R)
    (h : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R) : ξ = η := by
  have hB := F.subalgebra_spectrum
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.le_of_mem_spec hB hξ
  have hRη : R ≤ η := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.le_of_mem_spec hB hη
  obtain ⟨p, _, hpξ, hξp, -⟩ := hB.atPrime hRξ hξ
  obtain ⟨q, _, hqη, hηq, -⟩ := hB.atPrime hRη hη
  have hpq : p = q := by
    ext a
    rw [hpξ, hqη]
    have ha : (a : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R ↔ (a : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R := by rw [h]
    rw [Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ, Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRη,
      mem_nonUnits_iff_aux, mem_nonUnits_iff_aux] at ha
    constructor
    · intro hna
      exact (ha.mp ⟨a.2, hRξ a.2, hna⟩).2.2
    · intro hna
      exact (ha.mpr ⟨a.2, hRη a.2, hna⟩).2.2
  rw [hξp, hηq, hpq]

theorem exists_log_coordinate_of_component {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hCd : SncCoordinates Cd) {ξ : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π) (hRξ : R ≤ ξ) :
    ∃ i, Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e i : Kˣ) : K)} ∧ (∀ c, c ≠ i → _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e c : K)) ∧
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator π ξ (Cd.e i : K) := by
  have hB := F.subalgebra_spectrum
  have hV := F.normal_variety
  have hS := F.snc_log_coordinates
  obtain ⟨hξX, hc⟩ := hξ
  have hξR : ξ ∈ _root_.Desingularization.LogRegularModels.spec R := (hV.gen hX.is_variety hR).mpr ⟨hξX, hRξ⟩
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ := isLocalSubalgebra_of_mem hB hV hX.is_variety hξX
  have hEFT : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R := isEssentiallyFiniteType_of_mem hV hX.is_variety hR
  have hsnc : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd := hCd
  obtain ⟨hemem, -, -, -, hrad⟩ := hS.mem Cd hEFT hsnc
  have heR : ∀ j, ((Cd.e j : Kˣ) : K) ∈ R := fun j => ((mem_nonUnits_iff_aux).mp (hemem j)).1
  have hπR : π R ⊆ R := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices.apply_subset_of_mem F.coherent_ideals hX.is_variety hX.is_ideal hR
  have hprodR : (∏ j, ((Cd.e j : Kˣ) : K)) ∈ R := Subalgebra.prod_mem R (fun j _ => heR j)
  have hπξ : π R ⊆ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
    intro f hf
    apply Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_nonUnits_of_isBoundaryComponent hc
    rw [F.coherent_ideals.gen hX.is_variety hX.is_ideal hR hξX hRξ]
    exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_spanIn ξ _ hf
  have hprodξ : (∏ j, ((Cd.e j : Kˣ) : K)) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ :=
    (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_nonUnits_iff_subset_of_radical_eq hB hπR hrad hprodR hloc hRξ).mpr hπξ
  obtain ⟨i, hi⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.exists_mem_nonUnits_of_prod_mem (fun j => ((Cd.e j : Kˣ) : K))
    (fun j => hRξ (heR j)) hprodξ
  have hiu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ ((Cd.e i : Kˣ) : K) := ((mem_nonUnits_iff_aux).mp hi).2
  obtain ⟨ξ', hξ'R, hcl', hu', -⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.exists_face_mem_spec hS Cd hEFT hsnc {i}
  have hcl'' : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ' R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e i : Kˣ) : K)} := by
    rw [hcl']
    simp only [Finset.coe_singleton, Set.image_singleton]
  have hRξ' : R ≤ ξ' := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.le_of_mem_spec hB hξ'R
  have hei' : ((Cd.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ' := by
    have hmem : ((Cd.e i : Kˣ) : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ' R := by
      rw [hcl'']
      exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_spanIn R _ (Set.mem_singleton _)
    exact ((Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ').mp hmem).2
  have hξξ' : ξ ≤ ξ' := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.le_of_forall_mem_nonUnits hB hξR hξ'R (fun x hxR hx' => by
    have hx : x ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ' R := (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ').mpr ⟨hxR, hx'⟩
    rw [hcl''] at hx
    obtain ⟨r, hr, rfl⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff.mp hx
    exact Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mul_mem_nonUnits (hRξ hr) hi)
  obtain ⟨g, hg⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.exists_isMonomialGenerator_of_isBoundaryComponent hc
  have hg0 : g ≠ 0 := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isMonomialGenerator_ne_zero hg
  have hgξ : g ∈ ξ := hg.1.1
  have hemR : ((Cd.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
    refine ⟨heR i, (Cd.e i).ne_zero, ?_⟩
    intro f hf
    have hf' : f ∈ _root_.Desingularization.LogRegularModels.radical R {∏ j, ((Cd.e j : Kˣ) : K)} := by
      rw [← hrad]
      exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_radical hπR hf
    obtain ⟨hfR, n, hn⟩ := hf'
    refine ⟨hfR, n, ?_⟩
    obtain ⟨r, hr, hrn⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff.mp hn
    rw [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff]
    refine ⟨r * ∏ j ∈ Finset.univ.erase i, ((Cd.e j : Kˣ) : K),
      R.mul_mem hr (R.prod_mem fun j _ => heR j), ?_⟩
    rw [hrn, ← Finset.mul_prod_erase Finset.univ (fun j => ((Cd.e j : Kˣ) : K)) (Finset.mem_univ i)]
    ring
  have hemξ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_monomials_of_le F.coherent_ideals hX.is_variety hX.is_ideal hR hξX hRξ hemR
  obtain ⟨n, hn⟩ := hg.2.2 _ hemξ
  have hgn' : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ' g := by
    intro hgu
    have hprod : _root_.Desingularization.LogRegularModels.IsUnitIn ξ' ((((Cd.e i : Kˣ) : K) / g ^ n) * g ^ n) :=
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_mul (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_of_le hξξ' hn) (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_pow hgu n)
    rw [div_mul_cancel₀ _ (pow_ne_zero n hg0)] at hprod
    exact ((mem_nonUnits_iff_aux).mp hei').2 hprod
  have hξ'ξ : ξ' ∈ _root_.Desingularization.LogRegularModels.spec ξ := hB.mid hξ'R hRξ hξξ'
  have heq : ξ' = ξ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.eq_of_mem_spec_of_not_isUnit_generator hB hloc hc hg hξ'ξ hgn'
  rw [heq] at hcl'' hu'
  have hgspan : g ∈ _root_.Desingularization.LogRegularModels.spanIn ξ {((Cd.e i : Kˣ) : K)} := by
    refine Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem_nonUnits_of_le hB hξR le_rfl ?_ hgξ
      (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.generator_mem_nonUnits hg)
    intro x hxR hxn
    rw [← hcl'']
    exact (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ).mpr ⟨hxR, hxn⟩
  have hv : _root_.Desingularization.LogRegularModels.IsUnitIn ξ (((Cd.e i : Kˣ) : K) / g) := by
    obtain ⟨r, hr, hgr⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff.mp hgspan
    rcases n with _ | m
    · exfalso
      simp only [pow_zero, div_one] at hn
      exact hiu hn
    · rcases m with _ | m
      · simpa using hn
      · exfalso
        obtain ⟨hu_mem, -, -⟩ := hn
        have he : ((Cd.e i : Kˣ) : K) = (((Cd.e i : Kˣ) : K) / g ^ (m + 1 + 1)) * g ^ (m + 1 + 1) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]
        have h2 : g * (r * (((Cd.e i : Kˣ) : K) / g ^ (m + 1 + 1)) * g ^ m * g) = g * 1 := by
          calc g * (r * (((Cd.e i : Kˣ) : K) / g ^ (m + 1 + 1)) * g ^ m * g)
              = r * ((((Cd.e i : Kˣ) : K) / g ^ (m + 1 + 1)) * g ^ (m + 1 + 1)) := by ring
            _ = r * ((Cd.e i : Kˣ) : K) := by rw [← he]
            _ = g := hgr.symm
            _ = g * 1 := (mul_one g).symm
        have h1 := mul_left_cancel₀ hg0 h2
        have hginv : r * (((Cd.e i : Kˣ) : K) / g ^ (m + 1 + 1)) * g ^ m = g⁻¹ :=
          eq_inv_of_mul_eq_one_left h1
        exact hg.2.1 ⟨hgξ, hg0, hginv ▸ ξ.mul_mem (ξ.mul_mem hr hu_mem) (ξ.pow_mem hgξ m)⟩
  refine ⟨i, hcl'', fun c hc' => hu' c (by simpa using hc'), hemξ, hiu, fun m hm => ?_⟩
  obtain ⟨a, ha⟩ := hg.2.2 m hm
  refine ⟨a, ?_⟩
  have hq := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_div ha (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_pow hv a)
  have hrw : m / g ^ a / (((Cd.e i : Kˣ) : K) / g) ^ a = m / ((Cd.e i : Kˣ) : K) ^ a := by
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero a hg0)]
  rwa [hrw] at hq

theorem ord_log_coordinate {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) (i : Fin r)
    (hg : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator π ξ (e i : K)) (hu : ∀ c, c ≠ i → _root_.Desingularization.LogRegularModels.IsUnitIn ξ (e c : K)) (c : Fin r) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (e c : K) = if c = i then 1 else 0 := by
  by_cases hci : c = i
  · subst hci
    rw [if_pos rfl]
    refine Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.ord_eq_of_isUnit_div_zpow (n := 1) hg ?_
    rw [zpow_one, div_self (Units.ne_zero _)]
    exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_one ξ
  · rw [if_neg hci]
    refine Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.ord_eq_of_isUnit_div_zpow (n := 0) hg ?_
    rw [zpow_zero, div_one]
    exact hu c hci

end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
