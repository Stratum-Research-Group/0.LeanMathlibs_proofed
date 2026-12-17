import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.MvRationalFunctionField
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {f g : K} :
    f ∈ radicalIn R {g} ↔ f ∈ R ∧ ∃ (n : ℕ) (r : K), r ∈ R ∧ f ^ n = r * g := by
  unfold radicalIn
  simp only [Set.mem_ofPred_eq, mem_spanIn_singleton_iff]

theorem mem_radicalIn_singleton_trans {R : Subalgebra k K} {p q m : K} (h1 : p ∈ radicalIn R {q}) (h2 : q ∈ radicalIn R {m}) :
    p ∈ radicalIn R {m} := by
  obtain ⟨hp, a, r, hr, ha⟩ := mem_radicalIn_singleton_iff.1 h1
  obtain ⟨_, b, r', hr', hb⟩ := mem_radicalIn_singleton_iff.1 h2
  refine mem_radicalIn_singleton_iff.2 ⟨hp, a * b, r ^ b * r', R.mul_mem (R.pow_mem hr b) hr', ?_⟩
  rw [pow_mul, ha, mul_pow, hb, mul_assoc]

theorem mem_radicalIn_singleton_self {R : Subalgebra k K} {p : K} (hp : p ∈ R) : p ∈ radicalIn R {p} :=
  mem_radicalIn_singleton_iff.2 ⟨hp, 1, 1, R.one_mem, by simp⟩

theorem spanIn_singleton_subset_radicalIn_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    spanIn R {p} ⊆ radicalIn R {m} ↔ p ∈ radicalIn R {m} := by
  constructor
  · intro h
    exact h (mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩)
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    obtain ⟨_, n, r', hr', hn⟩ := mem_radicalIn_singleton_iff.1 h
    exact mem_radicalIn_singleton_iff.2 ⟨R.mul_mem hr hp, n, r ^ n * r', R.mul_mem (R.pow_mem hr n) hr',
      by rw [mul_pow, hn, mul_assoc]⟩

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn spanIn
  rw [Submodule.span_eq]

theorem mem_monomials_principalIdeal_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    m ∈ monomials (principalIdeal p) R ↔ m ∈ R ∧ m ≠ 0 ∧ p ∈ radicalIn R {m} := by
  unfold monomials principalIdeal
  simp only [Set.mem_ofPred_eq]
  rw [spanIn_singleton_subset_radicalIn_iff hp]

theorem mem_monomials_principalIdeal_congr {R : Subalgebra k K} {p q m : K} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ∈ radicalIn R {q})
    (hqp : q ∈ radicalIn R {p}) : m ∈ monomials (principalIdeal p) R ↔ m ∈ monomials (principalIdeal q) R := by
  rw [mem_monomials_principalIdeal_iff hp, mem_monomials_principalIdeal_iff hq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mem_radicalIn_singleton_trans hqp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mem_radicalIn_singleton_trans hpq h3⟩

theorem radicalIn_spanIn_singleton_eq_of_mem_radicalIn {R : Subalgebra k K} {p q : K} (hpq : p ∈ radicalIn R {q}) (hqp : q ∈ radicalIn R {p}) :
    radicalIn R (spanIn R {p}) = radicalIn R {q} := by
  rw [radicalIn_spanIn]
  ext f
  exact ⟨fun h => mem_radicalIn_singleton_trans h hpq, fun h => mem_radicalIn_singleton_trans h hqp⟩

theorem mem_monomials_iff_of_eq_spanIn_singleton {π : IdealSheaf k K} {R : Subalgebra k K} {g m : K} (hπ : π R = spanIn R {g}) :
    m ∈ monomials π R ↔ m ∈ monomials (principalIdeal g) R := by
  simp only [monomials, Set.mem_ofPred_eq, principalIdeal, hπ]
end

section
variable {k : Type u} [Field k]

theorem isExtensionFixing_of_comp (hS : PowerSeriesHomExtensionLaws k) {Kc K₁ K' : Type u} [Field Kc] [Algebra k Kc] [Field K₁] [Algebra k K₁]
    [Field K'] [Algebra k K'] {σ ι₁ ιU ιv : Type} (κ : Kc →ₐ[k] K₁) (w : ι₁ → K₁) (i : K₁ →ₐ[k] K')
    (wU : ιU → K') (v' : ιv → K') (hgen : IntermediateField.adjoin k (Set.range κ ∪ Set.range w) = ⊤)
    (hw : ∀ a, ∃ b, i (w a) = wU b) (hv : ∀ a, ∃ b, v' a = wU b)
    (αc : PowerSeriesHom k Kc σ) (α₁ : PowerSeriesHom k K₁ σ) (αU : PowerSeriesHom k K' σ)
    (h₁ : IsExtensionFixing κ w αc α₁) (hU : IsExtensionFixing (i.comp κ) wU αc αU) : IsExtensionFixing i v' α₁ αU := by
  refine ⟨?_, fun a => by obtain ⟨b, hb⟩ := hv a; rw [hb]; exact hU.2 b⟩
  haveI : IsDomain (MvPowerSeries σ K') := NoZeroDivisors.to_isDomain _
  have key : αU.comp (i.restrictScalars (⊥ : Subfield k)) = (MvPowerSeries.mapAlgHom (σ := σ) (i.restrictScalars (⊥ : Subfield k))).comp α₁ := by
    refine hS.algHom_ext_of_range_algebraMap_subset _ _ _ hgen ?_
    rintro f (⟨g, rfl⟩ | ⟨a, rfl⟩)
    · ext d
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPowerSeries.mapAlgHom_apply,
        MvPowerSeries.coeff_map]
      rw [h₁.1 g d]
      exact hU.1 g d
    · obtain ⟨b, hb⟩ := hw a
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPowerSeries.mapAlgHom_apply, AlgHom.coe_restrictScalars',
        h₁.2 a, MvPowerSeries.map_C, hb, hU.2 b]
      rw [← hb]; rfl
  intro f d
  have := congrArg (fun φ : K₁ →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' => coeff d (φ f)) key
  simpa [MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map] using this

theorem isConstantCoeffSection_of_isExtensionFixing (hS : PowerSeriesHomExtensionLaws k) {Kc K' : Type u} [Field Kc] [Algebra k Kc] [Field K'] [Algebra k K']
    {σ ι : Type} (κ : Kc →ₐ[k] K') (w : ι → K') (hgen : IntermediateField.adjoin k (Set.range κ ∪ Set.range w) = ⊤)
    (αc : PowerSeriesHom k Kc σ) (αU : PowerSeriesHom k K' σ) (hαc : IsConstantCoeffSection αc) (h : IsExtensionFixing κ w αc αU) : IsConstantCoeffSection αU := by
  have key : (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) (constantCoeff : MvPowerSeries σ K' →+* K')).comp αU =
      AlgHom.id (⊥ : Subfield k) K' := by
    refine hS.algHom_ext_of_range_algebraMap_subset _ _ _ hgen ?_
    rintro f (⟨g, rfl⟩ | ⟨a, rfl⟩)
    · show constantCoeff (αU (κ g)) = κ g
      rw [← coeff_zero_eq_constantCoeff_apply, h.1 g 0, coeff_zero_eq_constantCoeff_apply, hαc g]
    · show constantCoeff (αU (w a)) = w a
      rw [h.2 a]; simp
  intro f
  exact congrArg (fun φ : K' →ₐ[(⊥ : Subfield k)] K' => φ f) key
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
