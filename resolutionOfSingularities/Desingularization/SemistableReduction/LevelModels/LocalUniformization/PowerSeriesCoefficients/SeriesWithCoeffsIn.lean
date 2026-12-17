import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeChartNormalizationCover
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

noncomputable def mapAlgHom (i : K →ₐ[k] K') (σ : Type) : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K' :=
  { MvPowerSeries.map (σ := σ) i.toRingHom with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
      simp }

theorem mapAlgHom_apply (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) : mapAlgHom i σ F = mapCoeffs i F := by
  ext d
  rw [coeff_mapCoeffs]
  exact coeff_map _ _ _

theorem mapAlgHom_C (i : K →ₐ[k] K') {σ : Type} (a : K) : mapAlgHom i σ (C a) = C (i a) :=
  MvPowerSeries.map_C _ _

theorem mapAlgHom_X (i : K →ₐ[k] K') {σ : Type} (s : σ) : mapAlgHom i σ (X s) = X s := by
  classical
  ext d
  rw [mapAlgHom_apply, coeff_mapCoeffs, coeff_X, coeff_X]
  split_ifs <;> simp

theorem constantCoeff_mapAlgHom (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) :
    constantCoeff (mapAlgHom i σ F) = i (constantCoeff F) :=
  constantCoeff_map _ _

noncomputable def substAlgHom {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) : MvPowerSeries σ K' →ₐ[k] MvPowerSeries σ' K' :=
  (MvPowerSeries.substAlgHom (R := K') (hasSubst_of_constantCoeff_zero hc)).restrictScalars k

theorem substAlgHom_apply {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) (F : MvPowerSeries σ K') :
    substAlgHom (k := k) c hc F = subst c F := by
  simp [substAlgHom]

theorem substAlgHom_C {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) (a : K') : substAlgHom (k := k) c hc (C a) = C a := by
  rw [substAlgHom_apply, subst_C]

theorem substAlgHom_X {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) (s : σ) : substAlgHom (k := k) c hc (X s) = c s := by
  rw [substAlgHom_apply, subst_X (hasSubst_of_constantCoeff_zero hc)]

theorem constantCoeff_substAlgHom {σ σ' : Type} [Finite σ] (c : σ → MvPowerSeries σ' K')
    (hc : ∀ l, constantCoeff (c l) = 0) (F : MvPowerSeries σ K') :
    constantCoeff (substAlgHom (k := k) c hc F) = constantCoeff F := by
  have hF : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have h0 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  conv_lhs => rw [hF]
  rw [map_add, substAlgHom_C, map_add, substAlgHom_apply,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hc) hc h0, constantCoeff_C, add_zero]

theorem mem_span_singleton {L : Type u} [Field L] [Algebra k L] {R : Subalgebra vk.integer L} {a f : L} :
    f ∈ span R {a} ↔ ∃ r ∈ R, f = r * a := by
  unfold span
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem self_mem_span_singleton {L : Type u} [Field L] [Algebra k L] {R : Subalgebra vk.integer L} (a : L) :
    a ∈ span R {a} := Submodule.subset_span rfl

theorem span_singleton_subset {L : Type u} [Field L] [Algebra k L] {R : Subalgebra vk.integer L} {a : L} (ha : a ∈ R) :
    span R {a} ⊆ R := by
  intro f hf
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hf
  exact R.mul_mem hr ha

theorem map_mem_monomials (i : K →ₐ[k] K') {π : IdealSheaf vk K} {π' : IdealSheaf vk K'} {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
    {g m : K} (hd : R.map (i.restrictScalars vk.integer) ≤ R') (hπ : π R = span R {g}) (hπ' : π' R' = span R' {i g})
    (hm : m ∈ monomials π R) : i m ∈ monomials π' R' := by
  refine ⟨hd ⟨m, hm.1, rfl⟩, (map_ne_zero i).mpr hm.2.1, ?_⟩
  intro f hf
  rw [hπ'] at hf
  obtain ⟨a, ha, rfl⟩ := mem_span_singleton.mp hf
  have hgπ : g ∈ π R := by
    rw [hπ]
    exact self_mem_span_singleton g
  obtain ⟨hgR, n, hn⟩ := hm.2.2 hgπ
  obtain ⟨b, hb, hbe⟩ := mem_span_singleton.mp hn
  refine ⟨R'.mul_mem ha (hd ⟨g, hgR, rfl⟩), n, ?_⟩
  rw [mem_span_singleton]
  refine ⟨a ^ n * i b, R'.mul_mem (R'.pow_mem ha n) (hd ⟨b, hb, rfl⟩), ?_⟩
  rw [mul_pow, ← map_pow, hbe, map_mul]
  ring

noncomputable def seriesWithCoeffsIn (R : Subalgebra vk.integer K') (σ : Type) : Subring (MvPowerSeries σ K') :=
  (MvPowerSeries.map (σ := σ) R.val.toRingHom).range

theorem hasCoeffsIn_iff_mem_seriesWithCoeffsIn (R : Subalgebra vk.integer K') {σ : Type} (F : MvPowerSeries σ K') :
    HasCoeffsIn (R : Set K') F ↔ F ∈ seriesWithCoeffsIn R σ := by
  constructor
  · intro h
    let G : MvPowerSeries σ R := fun d => ⟨coeff d F, h d⟩
    refine ⟨G, ?_⟩
    ext d
    show coeff d (MvPowerSeries.map R.val.toRingHom G) = coeff d F
    rw [coeff_map]
    rfl
  · rintro ⟨G, rfl⟩ d
    rw [coeff_map]
    exact (coeff d G).2

theorem hasCoeffsIn_mul (R : Subalgebra vk.integer K') {σ : Type} {F G : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) (hG : HasCoeffsIn (R : Set K') G) : HasCoeffsIn (R : Set K') (F * G) := by
  rw [hasCoeffsIn_iff_mem_seriesWithCoeffsIn] at *
  exact Subring.mul_mem _ hF hG

theorem hasCoeffsIn_sub (R : Subalgebra vk.integer K') {σ : Type} {F G : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) (hG : HasCoeffsIn (R : Set K') G) : HasCoeffsIn (R : Set K') (F - G) := by
  rw [hasCoeffsIn_iff_mem_seriesWithCoeffsIn] at *
  exact Subring.sub_mem _ hF hG

theorem hasCoeffsIn_pow (R : Subalgebra vk.integer K') {σ : Type} {F : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) (n : ℕ) : HasCoeffsIn (R : Set K') (F ^ n) := by
  rw [hasCoeffsIn_iff_mem_seriesWithCoeffsIn] at *
  exact Subring.pow_mem _ hF n

theorem hasCoeffsIn_one (R : Subalgebra vk.integer K') {σ : Type} : HasCoeffsIn (R : Set K') (1 : MvPowerSeries σ K') := by
  rw [hasCoeffsIn_iff_mem_seriesWithCoeffsIn]
  exact Subring.one_mem _

theorem hasCoeffsIn_C (R : Subalgebra vk.integer K') {σ : Type} {a : K'} (ha : a ∈ R) :
    HasCoeffsIn (R : Set K') (C a : MvPowerSeries σ K') := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact R.zero_mem

theorem hasCoeffsIn_C_mul (R : Subalgebra vk.integer K') {σ : Type} {a : K'} (ha : a ∈ R) {F : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) : HasCoeffsIn (R : Set K') (C a * F) :=
  hasCoeffsIn_mul R (hasCoeffsIn_C R ha) hF

theorem hasCoeffsIn_mapAlgHom (i : K →ₐ[k] K') {σ : Type} {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
    (h : R.map (i.restrictScalars vk.integer) ≤ R') {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) :
    HasCoeffsIn (R' : Set K') (mapAlgHom i σ F) := by
  intro d
  rw [mapAlgHom_apply, coeff_mapCoeffs]
  exact h ⟨_, hF d, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTaylorMapsSubstitution
