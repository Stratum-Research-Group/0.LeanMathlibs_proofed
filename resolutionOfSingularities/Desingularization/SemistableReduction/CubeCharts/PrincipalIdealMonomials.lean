import Desingularization.SemistableReduction.CubeCharts.RationalFunctionField
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_radical_singleton_iff {R : Subalgebra k K} {f g : K} :
    f ∈ Desingularization.LogRegularModels.radical R {g} ↔ f ∈ R ∧ ∃ (n : ℕ) (r : K), r ∈ R ∧ f ^ n = r * g := by
  unfold Desingularization.LogRegularModels.radical
  simp only [Set.mem_ofPred_eq, mem_spanIn_singleton_iff]

theorem mem_radical_singleton_trans {R : Subalgebra k K} {p q m : K} (h1 : p ∈ Desingularization.LogRegularModels.radical R {q}) (h2 : q ∈ Desingularization.LogRegularModels.radical R {m}) :
    p ∈ Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hp, a, r, hr, ha⟩ := mem_radical_singleton_iff.1 h1
  obtain ⟨_, b, r', hr', hb⟩ := mem_radical_singleton_iff.1 h2
  refine mem_radical_singleton_iff.2 ⟨hp, a * b, r ^ b * r', R.mul_mem (R.pow_mem hr b) hr', ?_⟩
  rw [pow_mul, ha, mul_pow, hb, mul_assoc]

theorem self_mem_radical_singleton {R : Subalgebra k K} {p : K} (hp : p ∈ R) : p ∈ Desingularization.LogRegularModels.radical R {p} :=
  mem_radical_singleton_iff.2 ⟨hp, 1, 1, R.one_mem, by simp⟩

theorem spanIn_singleton_subset_radical_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    Desingularization.LogRegularModels.spanIn R {p} ⊆ Desingularization.LogRegularModels.radical R {m} ↔ p ∈ Desingularization.LogRegularModels.radical R {m} := by
  constructor
  · intro h
    exact h (mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩)
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    obtain ⟨_, n, r', hr', hn⟩ := mem_radical_singleton_iff.1 h
    exact mem_radical_singleton_iff.2 ⟨R.mul_mem hr hp, n, r ^ n * r', R.mul_mem (R.pow_mem hr n) hr',
      by rw [mul_pow, hn, mul_assoc]⟩

theorem radical_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  unfold Desingularization.LogRegularModels.radical Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem mem_monomials_principalIdeal_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R ↔ m ∈ R ∧ m ≠ 0 ∧ p ∈ Desingularization.LogRegularModels.radical R {m} := by
  unfold Desingularization.LogRegularModels.monomials principalIdeal
  simp only [Set.mem_ofPred_eq]
  rw [spanIn_singleton_subset_radical_iff hp]

theorem mem_monomials_principalIdeal_congr {R : Subalgebra k K} {p q m : K} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ∈ Desingularization.LogRegularModels.radical R {q})
    (hqp : q ∈ Desingularization.LogRegularModels.radical R {p}) : m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R ↔ m ∈ Desingularization.LogRegularModels.monomials (principalIdeal q) R := by
  rw [mem_monomials_principalIdeal_iff hp, mem_monomials_principalIdeal_iff hq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mem_radical_singleton_trans hqp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mem_radical_singleton_trans hpq h3⟩

theorem radical_spanIn_singleton_eq_of_mem_radical {R : Subalgebra k K} {p q : K} (hpq : p ∈ Desingularization.LogRegularModels.radical R {q}) (hqp : q ∈ Desingularization.LogRegularModels.radical R {p}) :
    Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {p}) = Desingularization.LogRegularModels.radical R {q} := by
  rw [radical_spanIn]
  ext f
  exact ⟨fun h => mem_radical_singleton_trans h hpq, fun h => mem_radical_singleton_trans h hqp⟩

theorem mem_monomials_iff_principalIdeal_of_eq_spanIn {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {g m : K} (hπ : π R = Desingularization.LogRegularModels.spanIn R {g}) :
    m ∈ Desingularization.LogRegularModels.monomials π R ↔ m ∈ Desingularization.LogRegularModels.monomials (principalIdeal g) R := by
  simp only [Desingularization.LogRegularModels.monomials, Set.mem_ofPred_eq, principalIdeal, hπ]
end

section
variable {k : Type u} [Field k]

theorem extendsFixing_of_extendsFixing_comp (hS : DeformationExtensionProperties k) {Kc K₁ K' : Type u} [Field Kc] [Algebra k Kc] [Field K₁] [Algebra k K₁]
    [Field K'] [Algebra k K'] {σ ι₁ ιU ιv : Type} (κ : Kc →ₐ[k] K₁) (w : ι₁ → K₁) (i : K₁ →ₐ[k] K')
    (wU : ιU → K') (v' : ιv → K') (hgen : IntermediateField.adjoin k (Set.range κ ∪ Set.range w) = ⊤)
    (hw : ∀ a, ∃ b, i (w a) = wU b) (hv : ∀ a, ∃ b, v' a = wU b)
    (αc : SeriesAlgHom k Kc σ) (α₁ : SeriesAlgHom k K₁ σ) (αU : SeriesAlgHom k K' σ)
    (h₁ : ExtendsFixing κ w αc α₁) (hU : ExtendsFixing (i.comp κ) wU αc αU) : ExtendsFixing i v' α₁ αU := by
  refine ⟨?_, fun a => by obtain ⟨b, hb⟩ := hv a; rw [hb]; exact hU.2 b⟩
  haveI : IsDomain (MvPowerSeries σ K') := NoZeroDivisors.to_isDomain _
  have key : αU.comp i = (MvPowerSeries.mapAlgHom (σ := σ) i).comp α₁ := by
    refine hS.hom_ext _ _ _ hgen ?_
    rintro f (⟨g, rfl⟩ | ⟨a, rfl⟩)
    · ext d
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPowerSeries.mapAlgHom_apply,
        MvPowerSeries.coeff_map]
      rw [h₁.1 g d]
      exact hU.1 g d
    · obtain ⟨b, hb⟩ := hw a
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPowerSeries.mapAlgHom_apply, hb, hU.2 b, h₁.2 a,
        MvPowerSeries.map_C]
      rw [← hb]; rfl
  intro f d
  have := congrArg (fun φ : K₁ →ₐ[k] MvPowerSeries σ K' => coeff d (φ f)) key
  simpa [MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map] using this

noncomputable def constantCoeffAlgHom {K : Type u} [Field K] [Algebra k K] (σ : Type) : MvPowerSeries σ K →ₐ[k] K :=
  { constantCoeff with
    commutes' := fun c => by
      simp [MvPowerSeries.algebraMap_apply] }

theorem isDeformation_of_extendsFixing (hS : DeformationExtensionProperties k) {Kc K' : Type u} [Field Kc] [Algebra k Kc] [Field K'] [Algebra k K']
    {σ ι : Type} (κ : Kc →ₐ[k] K') (w : ι → K') (hgen : IntermediateField.adjoin k (Set.range κ ∪ Set.range w) = ⊤)
    (αc : SeriesAlgHom k Kc σ) (αU : SeriesAlgHom k K' σ) (hαc : IsDeformation αc) (h : ExtendsFixing κ w αc αU) : IsDeformation αU := by
  have key : (constantCoeffAlgHom σ).comp αU = AlgHom.id k K' := by
    refine hS.hom_ext _ _ _ hgen ?_
    rintro f (⟨g, rfl⟩ | ⟨a, rfl⟩)
    · show constantCoeff (αU (κ g)) = κ g
      rw [← coeff_zero_eq_constantCoeff_apply, h.1 g 0, coeff_zero_eq_constantCoeff_apply, hαc g]
    · show constantCoeff (αU (w a)) = w a
      rw [h.2 a]; simp
  intro f
  exact congrArg (fun φ : K' →ₐ[k] K' => φ f) key
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
