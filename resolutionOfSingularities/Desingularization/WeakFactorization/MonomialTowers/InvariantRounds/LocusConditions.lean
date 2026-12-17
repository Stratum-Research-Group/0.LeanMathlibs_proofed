import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.RoundInputs
import Desingularization.SemistableReduction.LogChartAlgebra.AwayLocalization
import Desingularization.SemistableReduction.LogChartAlgebra.FaceGeneralization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def LocusClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  ResidualPrincipalInput X π II ρ₀ → ∀ A : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart A → _root_.Desingularization.LogRegularModels.spec A ⊆ X →
  ∃ S : Set K, S ⊆ A ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, (InNonMonomialLocus π II ρ₀ R ↔ S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R)

section
variable {k}
variable {K : Type u} [Field K] [Algebra k K]

private theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {β : A} (hβ : β ∉ p) : (β : K) ≠ 0 := by
  intro h
  apply hβ
  have : β = 0 := Subtype.ext (by simpa using h)
  rw [this]
  exact p.zero_mem

private theorem exists_div_of_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ α β : A, β ∉ p ∧ x = (α : K) / β := by
  let T : Subalgebra k K :=
    { carrier := {x | ∃ α β : A, β ∉ p ∧ x = (α : K) / β}
      mul_mem' := by
        rintro x y ⟨α, β, hβ, rfl⟩ ⟨α', β', hβ', rfl⟩
        refine ⟨α * α', β * β', fun h => (hp.mem_or_mem h).elim hβ hβ', ?_⟩
        push_cast
        rw [div_mul_div_comm]
      one_mem' := ⟨1, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
      add_mem' := by
        rintro x y ⟨α, β, hβ, rfl⟩ ⟨α', β', hβ', rfl⟩
        refine ⟨α * β' + β * α', β * β', fun h => (hp.mem_or_mem h).elim hβ hβ', ?_⟩
        push_cast
        rw [div_add_div _ _ (coe_ne_zero_of_not_mem hβ) (coe_ne_zero_of_not_mem hβ')]
      zero_mem' := ⟨0, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
      algebraMap_mem' := fun c => ⟨algebraMap k A c, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩ }
  have hle : _root_.Desingularization.LogRegularModels.localizationAt A p ≤ T := by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact ⟨⟨y, hy⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  exact hle hx

private theorem coe_mem_nonUnits_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    (a : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits (_root_.Desingularization.LogRegularModels.localizationAt A p) ↔ a ∈ p := by
  have hA : (a : K) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := Algebra.subset_adjoin (Or.inl a.2)
  unfold _root_.Desingularization.LogRegularModels.nonUnits _root_.Desingularization.LogRegularModels.IsUnitIn
  constructor
  · rintro ⟨-, hnu⟩
    by_contra ha
    exact hnu ⟨hA, coe_ne_zero_of_not_mem ha, Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)⟩
  · intro ha
    refine ⟨hA, ?_⟩
    rintro ⟨-, h0, hinv⟩
    obtain ⟨α, β, hβ, hαβ⟩ := exists_div_of_mem_localizationAt hp hinv
    apply hβ
    have hβ0 := coe_ne_zero_of_not_mem hβ
    have hK : (β : K) = (a : K) * α := by
      field_simp at hαβ
      linear_combination hαβ
    have : β = a * α := Subtype.ext (by simpa using hK)
    rw [this]
    exact p.mul_mem_right α ha

theorem subset_nonUnits_localizationAt_iff {A : Subalgebra k K} {S : Set K} (hSA : S ⊆ A) {p : Ideal A} (hp : p.IsPrime) :
    S ⊆ _root_.Desingularization.LogRegularModels.nonUnits (_root_.Desingularization.LogRegularModels.localizationAt A p) ↔ Ideal.span {a : A | (a : K) ∈ S} ≤ p := by
  constructor
  · intro h
    rw [Ideal.span_le]
    intro a ha
    exact (coe_mem_nonUnits_localizationAt_iff hp a).1 (h ha)
  · intro h x hx
    obtain ⟨a, rfl⟩ : ∃ a : A, (a : K) = x := ⟨⟨x, hSA hx⟩, rfl⟩
    exact (coe_mem_nonUnits_localizationAt_iff hp a).2 (h (Ideal.subset_span hx))

private theorem localizationAt_anti {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) :
    _root_.Desingularization.LogRegularModels.localizationAt A p ≤ _root_.Desingularization.LogRegularModels.localizationAt A q := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  apply Algebra.adjoin_mono
  rintro y (hy | ⟨b, hb, rfl⟩)
  · exact Or.inl hy
  · exact Or.inr ⟨b, fun hq => hb (h hq), rfl⟩

private theorem localizationAt_injective {A : Subalgebra k K} {p q : Ideal A} (hp : p.IsPrime) (hq : q.IsPrime)
    (h : _root_.Desingularization.LogRegularModels.localizationAt A p = _root_.Desingularization.LogRegularModels.localizationAt A q) : p = q := by
  ext a
  rw [← coe_mem_nonUnits_localizationAt_iff hp a, ← coe_mem_nonUnits_localizationAt_iff hq a, h]

theorem genericPoints_chart_finite {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A)
    (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X) {S : Set K} (hSA : S ⊆ A) (hS : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, (InNonMonomialLocus π II ρ₀ R ↔ S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R)) :
    {z | z ∈ nonMonomialLocusGenericPoints X π II ρ₀ ∧ z ∈ _root_.Desingularization.LogRegularModels.spec A}.Finite := by
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set I : Ideal A := Ideal.span {a : A | (a : K) ∈ S} with hI
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing A I).image
    (fun p => _root_.Desingularization.LogRegularModels.localizationAt A p)).subset ?_
  rintro z ⟨⟨hzX, hzL, hzmin⟩, p, hp, rfl⟩
  refine ⟨p, ?_, rfl⟩
  have hIp : I ≤ p := (subset_nonUnits_localizationAt_iff hSA hp).1 ((hS _ ⟨p, hp, rfl⟩).1 hzL)
  refine ⟨⟨hp, hIp⟩, ?_⟩
  rintro q ⟨hq, hIq⟩ hqp
  have hqspec : _root_.Desingularization.LogRegularModels.localizationAt A q ∈ _root_.Desingularization.LogRegularModels.spec A := ⟨q, hq, rfl⟩
  have hqL : InNonMonomialLocus π II ρ₀ (_root_.Desingularization.LogRegularModels.localizationAt A q) :=
    (hS _ hqspec).2 ((subset_nonUnits_localizationAt_iff hSA hq).2 hIq)
  have heq := hzmin _ (hAX hqspec) hqL (localizationAt_anti hqp)
  exact (localizationAt_injective hq hp heq).symm.le

theorem genericPoints_finite {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hC : ∀ A : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart A → _root_.Desingularization.LogRegularModels.spec A ⊆ X →
      ∃ S : Set K, S ⊆ A ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, (InNonMonomialLocus π II ρ₀ R ↔ S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R)) :
    (nonMonomialLocusGenericPoints X π II ρ₀).Finite := by
  obtain ⟨⟨s, hs, -, hsA, hXs⟩, -⟩ := hX
  have hsub : ∀ A ∈ s, _root_.Desingularization.LogRegularModels.spec A ⊆ X := fun A hA => hXs ▸ Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
  refine Set.Finite.subset (s := ⋃ A ∈ s, {z | z ∈ nonMonomialLocusGenericPoints X π II ρ₀ ∧ z ∈ _root_.Desingularization.LogRegularModels.spec A})
    (hs.biUnion fun A hA => ?_) ?_
  · obtain ⟨S, hSA, hS⟩ := hC A (hsA A hA) (hsub A hA)
    exact genericPoints_chart_finite (hsA A hA) (hsub A hA) hSA hS
  · intro z hz
    have hzX : z ∈ X := hz.1
    rw [hXs, Set.mem_iUnion₂] at hzX
    obtain ⟨A, hA, hzA⟩ := hzX
    exact Set.mem_biUnion hA ⟨hz, hzA⟩

end

theorem round_invariant_of_locus_closed (hJ : LocusClosed k) : ResidualMeasureFinite k := by
  intro K _ _ X π II ρ₀ hin
  exact ⟨_, genericPoints_finite hin.1.1.1 (fun A hA hAX => hJ K X π II ρ₀ hin A hA hAX), le_rfl⟩

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
