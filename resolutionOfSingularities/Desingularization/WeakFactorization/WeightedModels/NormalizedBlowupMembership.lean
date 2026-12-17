import Desingularization.WeakFactorization.WallAndWeightConditions
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WeightedModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
open scoped Pointwise

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_of_le {R0 R : Subalgebra k K} (h : R0 ≤ R) {S : Set K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R0 S) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  rw [SetLike.mem_coe] at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
      have hc : c • y = (⟨c, h c.2⟩ : R) • y := rfl
      rw [hc]
      exact Submodule.smul_mem _ _ hy

theorem spanIn_spanIn_of_le {R0 R : Subalgebra k K} (h : R0 ≤ R) (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R0 S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    exact mem_spanIn_of_le h hy
  · exact Submodule.span_mono Submodule.subset_span

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  exact Submodule.subset_span hx

theorem setOf_prod_eq_prod (X : ℤ → Set K) (S : Finset ℤ) :
    {f | ∃ g : ℤ → K, (∀ l ∈ S, g l ∈ X l) ∧ f = ∏ l ∈ S, g l} = ∏ l ∈ S, X l := by
  ext f
  rw [Set.mem_ofPred_eq, Set.mem_finsetProd]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun hl => hg _ hl, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, fun l hl => hg hl, rfl⟩

theorem spanIn_idealProduct {R0 R : Subalgebra k K} (h : R0 ≤ R) (a : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (S : Finset ℤ) :
    _root_.Desingularization.LogRegularModels.spanIn R (idealProduct a S R0) = ((∏ l ∈ S, Submodule.span R (a l R0) : Submodule R K) : Set K) := by
  show _root_.Desingularization.LogRegularModels.spanIn R
      (_root_.Desingularization.LogRegularModels.spanIn R0 {f | ∃ g : ℤ → K, (∀ l ∈ S, g l ∈ a l R0) ∧ f = ∏ l ∈ S, g l}) = _
  rw [spanIn_spanIn_of_le h, setOf_prod_eq_prod (fun l => a l R0) S, Submodule.prod_span]
  rfl

theorem isLocal_and_dominates_of_mem_normalized_blowup [Desingularization.PerfectBaseField k] {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R ∧ ∃ R0 ∈ W, _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  obtain ⟨R0, hR0, j, hj, hj0, A, hA, hRA, hd⟩ := hR
  obtain ⟨p, hp, rfl⟩ := hRA
  exact ⟨Localizations.isLocalSubalgebra_localizationAt hp, R0, hR0, hd⟩

theorem mem_normalized_blowup_of_dominates [Desingularization.PerfectBaseField k] {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R0 : Subalgebra k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    (hR : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) (hR0 : R0 ∈ W) (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) (hJ : J' R0 = J R0) : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R0} J' := by
  have hloc := (isLocal_and_dominates_of_mem_normalized_blowup hR).1
  obtain ⟨R1, hR1, j, hj, hj0, A, hA, hRA, hd1⟩ := hR
  obtain ⟨O, hO, hOR⟩ := Localizations.exists_isValuationSubalgebra_dominates k hloc
  have dom_trans : ∀ {A B C : Subalgebra k K}, _root_.Desingularization.LogRegularModels.Dominates A B →
      _root_.Desingularization.LogRegularModels.Dominates B C → _root_.Desingularization.LogRegularModels.Dominates A C :=
    fun h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  have h10 : R1 = R0 := hW.2 R1 hR1 R0 hR0 O hO (dom_trans hOR hd1) (dom_trans hOR hd)
  subst h10
  refine ⟨R1, Set.mem_singleton R1, j, ?_, hj0, A, ?_, hRA, hd1⟩
  · rw [hJ]
    exact hj
  · rw [hA, hJ]

private theorem exists_eq_span_singleton_of_mul_eq_one {R : Subalgebra k K} [IsLocalRing R]
    {I J : Submodule R K} (hIJ : I * J = 1) : ∃ y : K, y ≠ 0 ∧ I = Submodule.span R {y} := by
  classical
  have hex : ∃ a ∈ I, ∃ b ∈ J, ∃ u : R, IsUnit u ∧ a * b = (u : K) := by
    by_contra hne
    push Not at hne
    have hle : I * J ≤ Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R) := by
      rw [Submodule.mul_le]
      intro a ha b hb
      have hab : a * b ∈ (1 : Submodule R K) := by
        rw [← hIJ]
        exact Submodule.mul_mem_mul ha hb
      obtain ⟨r, hr⟩ := Submodule.mem_one.1 hab
      refine Submodule.mem_map.2 ⟨r, ?_, hr⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hne a ha b hb r hu hr.symm
    have h1 : (1 : K) ∈ I * J := by
      rw [hIJ]
      exact Submodule.mem_one.2 ⟨1, map_one _⟩
    obtain ⟨m, hm, hm1⟩ := Submodule.mem_map.1 (hle h1)
    have hm1' : m = 1 := Subtype.ext hm1
    rw [hm1'] at hm
    exact (IsLocalRing.mem_maximalIdeal _).1 hm isUnit_one
  obtain ⟨a, ha, b, hb, u, hu, hab⟩ := hex
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have huv : (u : K) * (v : K) = 1 := by
    rw [← MulMemClass.coe_mul, hv, OneMemClass.coe_one]
  have ha0 : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_mul] at hab
    rw [← hab, zero_mul] at huv
    exact zero_ne_one huv
  refine ⟨a, ha0, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ha)⟩
  intro c hc
  have hcb : c * b ∈ (1 : Submodule R K) := by
    rw [← hIJ]
    exact Submodule.mul_mem_mul hc hb
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 hcb
  have hr' : (r : K) = c * b := hr
  rw [Submodule.mem_span_singleton]
  refine ⟨r * v, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul, MulMemClass.coe_mul, hr']
  calc c * b * (v : K) * a = c * ((a * b) * (v : K)) := by ring
    _ = c := by rw [hab, huv, mul_one]

theorem factor_principal_of_product_principal [Desingularization.PerfectBaseField k] {R0 R : Subalgebra k K} (h : R0 ≤ R) (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (a : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (S : Finset ℤ) {x : K} (hx : x ≠ 0) (hp : _root_.Desingularization.LogRegularModels.spanIn R (idealProduct a S R0) = _root_.Desingularization.LogRegularModels.spanIn R {x}) {l0 : ℤ} (hl0 : l0 ∈ S) :
    ∃ y, y ≠ 0 ∧ _root_.Desingularization.LogRegularModels.spanIn R (a l0 R0) = _root_.Desingularization.LogRegularModels.spanIn R {y} := by
  classical
  have : IsLocalRing R := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isLocalRing_of_isLocalSubalgebra hloc
  have hP : Submodule.span R (a l0 R0) * ∏ l ∈ S.erase l0, Submodule.span R (a l R0) = Submodule.span R {x} := by
    rw [Finset.mul_prod_erase S (fun l => Submodule.span R (a l R0)) hl0]
    apply SetLike.coe_injective
    rw [← spanIn_idealProduct h a S, hp]
    rfl
  have hx' : (Submodule.span R {x} : Submodule R K) * Submodule.span R {x⁻¹} = 1 := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, mul_inv_cancel₀ hx, ← Submodule.one_eq_span]
  have hIJ : Submodule.span R (a l0 R0) *
      ((∏ l ∈ S.erase l0, Submodule.span R (a l R0)) * Submodule.span R {x⁻¹}) = 1 := by
    rw [← mul_assoc, hP, hx']
  obtain ⟨y, hy0, hy⟩ := exists_eq_span_singleton_of_mul_eq_one hIJ
  refine ⟨y, hy0, ?_⟩
  show ((Submodule.span R (a l0 R0) : Submodule R K) : Set K) = ((Submodule.span R {y} : Submodule R K) : Set K)
  rw [hy]

def idealOf (R : Subalgebra k K) (X : Set K) : Ideal R := Ideal.span {r : R | (r : K) ∈ X}

theorem mem_spanIn_iff_mem_idealOf {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) (r : R) :
    (r : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R X ↔ r ∈ idealOf R X := by
  have himg : (Algebra.linearMap R K) '' {r : R | (r : K) ∈ X} = X := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hy
      exact ⟨⟨y, hX hy⟩, hy, rfl⟩
  have hspan : (Submodule.span R X : Submodule R K) = Submodule.map (Algebra.linearMap R K) (idealOf R X) := by
    unfold idealOf Ideal.span
    rw [Submodule.map_span, himg]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, hspan, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyr⟩
    have hyr' : y = r := Subtype.ext hyr
    rw [← hyr']
    exact hy
  · intro hr
    exact ⟨r, hr, rfl⟩

theorem mem_radical_iff {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) (r : R) :
    (r : K) ∈ _root_.Desingularization.LogRegularModels.radical R X ↔ r ∈ (idealOf R X).radical := by
  show ((r : K) ∈ R ∧ ∃ n : ℕ, (r : K) ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R X) ↔
    ∃ n : ℕ, r ^ n ∈ idealOf R X
  constructor
  · rintro ⟨_, n, hn⟩
    refine ⟨n, (mem_spanIn_iff_mem_idealOf hX (r ^ n)).1 ?_⟩
    rw [SubmonoidClass.coe_pow]
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨r.2, n, ?_⟩
    have hn' := (mem_spanIn_iff_mem_idealOf hX (r ^ n)).2 hn
    rw [SubmonoidClass.coe_pow] at hn'
    exact hn'

theorem radical_eq_of_idealOf_radical_eq {R : Subalgebra k K} {X X' : Set K} (hX : X ⊆ R) (hX' : X' ⊆ R)
    (h : (idealOf R X).radical = (idealOf R X').radical) : _root_.Desingularization.LogRegularModels.radical R X = _root_.Desingularization.LogRegularModels.radical R X' := by
  ext f
  constructor
  · intro hf
    have hfR : f ∈ R := hf.1
    have h1 := (mem_radical_iff hX ⟨f, hfR⟩).1 hf
    rw [h] at h1
    exact (mem_radical_iff hX' ⟨f, hfR⟩).2 h1
  · intro hf
    have hfR : f ∈ R := hf.1
    have h1 := (mem_radical_iff hX' ⟨f, hfR⟩).1 hf
    rw [← h] at h1
    exact (mem_radical_iff hX ⟨f, hfR⟩).2 h1

theorem radical_spanIn (R : Subalgebra k K) (X : Set K) : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R X) = _root_.Desingularization.LogRegularModels.radical R X := by
  have hss : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R X) =
      _root_.Desingularization.LogRegularModels.spanIn R X := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
  unfold _root_.Desingularization.LogRegularModels.radical
  rw [hss]

end Desingularization.WeakFactorization.WeightedModels
