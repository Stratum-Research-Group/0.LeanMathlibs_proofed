import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TaylorStableIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ConstantsSubalgebra
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem algebraMap_mem_of_inv_uniformizer_mem (D : Subalgebra g.vE.integer K) (h : (algebraMap g.Eb K g.π)⁻¹ ∈ D) (e : g.Eb) : algebraMap g.Eb K e ∈ D := by
  by_cases he : e = 0
  · rw [he, map_zero]; exact D.zero_mem
  have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
  have hve : 0 < (g.vE e)⁻¹ := inv_pos.2 (zero_lt_iff.2 ((g.vE.ne_zero_iff).2 he))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hve g.π_lt
  have h1 : g.vE (e * g.π ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    have := mul_le_mul_of_nonneg_left hn.le (zero_le (a := g.vE e))
    rwa [mul_inv_cancel₀ ((g.vE.ne_zero_iff).2 he)] at this
  have h2 : algebraMap g.Eb K e = algebraMap g.Eb K (e * g.π ^ n) * ((algebraMap g.Eb K g.π)⁻¹) ^ n := by
    rw [map_mul, map_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hπ0), mul_one]
  rw [h2]
  exact mul_mem (D.algebraMap_mem (⟨e * g.π ^ n, h1⟩ : g.vE.integer)) (pow_mem h n)

theorem exists_eq_C_mul_isPrimitive {σ : Type} (p : MvPolynomial σ g.Eb) (hp : p ≠ 0) :
    ∃ c : g.Eb, c ≠ 0 ∧ ∃ p' : MvPolynomial σ g.Eb, Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE p' ∧ p = MvPolynomial.C c * p' := by
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image p.support (fun m => g.vE (p.coeff m)) (MvPolynomial.support_nonempty.2 hp)
  have hc : p.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hm₀
  have hvc : g.vE (p.coeff m₀) ≠ 0 := (g.vE.ne_zero_iff).2 hc
  refine ⟨p.coeff m₀, hc, MvPolynomial.C (p.coeff m₀)⁻¹ * p, ⟨fun m => ?_, m₀, ?_⟩, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hm : m ∈ p.support
    · rw [inv_mul_le_iff₀ (zero_lt_iff.2 hvc), mul_one]
      exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero]
      exact zero_le
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]

theorem ne_zero_of_isPrimitive {σ : Type} {p : MvPolynomial σ g.Eb} (hp : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE p) : p ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm⟩ := hp.2
  rw [MvPolynomial.coeff_zero_apply, map_zero] at hm
  exact zero_ne_one hm

noncomputable def horizontalLogCoord {R : Subalgebra g.vE.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (hm : C.m = 0) :
    Desingularization.LogRegularModels.LogCoordinates (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R (C.hor hm).2) ({1} : Set K) where
  r := C.r
  c := C.c
  d := C.d
  e := C.e
  Q := ⊤
  y := C.y
  W := C.W
  fg := by
    have : IsEmpty (Fin C.r) := by rw [(C.hor hm).1]; infer_instance
    refine (AddSubmonoid.fg_iff (⊤ : AddSubmonoid (Fin C.r → ℤ))).2 ⟨∅, ?_, Set.finite_empty⟩
    rw [AddSubmonoid.closure_empty, eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]; exact zero_mem _
  sat := fun _ _ _ _ => AddSubmonoid.mem_top _
  gen := by
    rw [eq_top_iff]
    intro x _
    exact AddSubgroup.subset_closure (AddSubmonoid.mem_top x)
  maxl := by
    have h1 : IsEmpty (Fin C.r) := by rw [(C.hor hm).1]; infer_instance
    have h2 : IsEmpty (Fin C.m) := by rw [hm]; infer_instance
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonUnits_toConstantsSubalgebra, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_toConstantsSubalgebra, C.maxl]
    congr 2
    ext f
    constructor
    · rintro ⟨q, _, _, hq, _⟩
      exact absurd (fun s => h2.elim s) hq
    · rintro ⟨a, _, ha, _⟩
      exact absurd (Subsingleton.elim a 0) ha
  res := by
    refine ⟨fun p hp => ?_, fun f hf => ?_⟩
    · obtain ⟨c, hc, p', hp', rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_C_mul_isPrimitive p hp
      have hU := C.res.1 p' hp'
      have hc0 : algebraMap g.Eb K c ≠ 0 := (map_ne_zero _).2 hc
      rw [map_mul, MvPolynomial.aeval_C]
      refine ⟨mul_mem ((C.hor hm).2 c) hU.1, mul_ne_zero hc0 hU.2.1, ?_⟩
      rw [mul_inv, ← map_inv₀]
      exact mul_mem ((C.hor hm).2 c⁻¹) hU.2.2
    · obtain ⟨q, hq, hqN⟩ := C.res.2 f hf
      exact ⟨q, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ne_zero_of_isPrimitive hq, hqN⟩
  sep := fun f hf => by
    obtain ⟨q, _, h1, h2⟩ := C.sep f hf
    exact ⟨q, h1, h2⟩
  dim := C.dim
  bdry := ⟨0, AddSubmonoid.mem_top _, fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩, by simp⟩
end

theorem taylorStable_isMonomial_at_horizontal : Desingularization.SemistableReduction.LevelSubrings.TaylorStableIsMonomialAtHorizontal.{u} := by
  intro kk _ g K _ _ R πR hR hU C τ I ⟨h0, hT, hIdealSubsetRing, hsp, hk⟩
  have : IsAlgClosed g.Eb := g.ground.1
  have hm : C.m = 0 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.numVertices_eq_zero_of_isUnitIn_uniformizer C hU
  have hemp : IsEmpty (Fin C.m) := by rw [hm]; infer_instance
  obtain ⟨A, hA, hRA⟩ := hR
  have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
  obtain ⟨hA', hspec⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).away_chart (f := algebraMap g.Eb K g.π) hA (A.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)) hπ0
  have hA'c : ∀ c : g.Eb, algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (algebraMap g.Eb K g.π) :=
    algebraMap_mem_of_inv_uniformizer_mem _ (Algebra.subset_adjoin (Or.inr rfl))
  have hRA' : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (algebraMap g.Eb K g.π)) := by
    rw [hspec]; exact ⟨hRA, hU⟩
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R (C.hor hm).2) := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra _ hA'c, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAffineChart_toConstantsSubalgebra hA', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra_mem_spec hRA'⟩
  have hTaylorStableMonomial := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.taylorStableIdealMonomial g.Eb K (fun _ => ({1} : Set K)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toConstantsSubalgebra R (C.hor hm).2) hpt (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.horizontalLogCoord C hm) τ I h0 hT hIdealSubsetRing
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_toConstantsSubalgebra I).trans hsp) hk
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_toConstantsSubalgebra] at hTaylorStableMonomial
  show I = _
  apply Set.Subset.antisymm
  · intro x hx
    rw [hTaylorStableMonomial] at hx
    refine Submodule.span_mono ?_ hx
    rintro m ⟨hmI, a, _, rfl⟩
    refine ⟨hmI, (1, a), fun s => hemp.elim s, one_ne_zero, ?_⟩
    show Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a = algebraMap g.Eb K 1 * _
    rw [map_one, one_mul]; rfl
  · intro x hx
    rw [← hsp]
    exact Submodule.span_mono Set.inter_subset_left hx

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
