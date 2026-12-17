import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.TaylorStableIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

def toFieldSubalgebra (R : Subalgebra vk.integer K) (h : ∀ c : k, algebraMap k K c ∈ R) : Subalgebra k K :=
  { R.toSubsemiring with algebraMap_mem' := h }

theorem nonUnits_toFieldSubalgebra {R : Subalgebra vk.integer K} {h : ∀ c : k, algebraMap k K c ∈ R} :
    Desingularization.LogRegularModels.nonUnits (toFieldSubalgebra R h) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := rfl

theorem spanIn_toFieldSubalgebra {R : Subalgebra vk.integer K} {h : ∀ c : k, algebraMap k K c ∈ R} (S : Set K) :
    Desingularization.LogRegularModels.spanIn (toFieldSubalgebra R h) S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span (toFieldSubalgebra R h) S := hx
    clear hx
    show x ∈ Submodule.span R S
    induction hx' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, r.2⟩ : R) hx
  · intro x hx
    have hx' : x ∈ Submodule.span R S := hx
    clear hx
    show x ∈ Submodule.span (toFieldSubalgebra R h) S
    induction hx' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, r.2⟩ : toFieldSubalgebra R h) hx

theorem toFieldSubalgebra_mem_spec {A R : Subalgebra vk.integer K} {hA : ∀ c : k, algebraMap k K c ∈ A} {hR : ∀ c : k, algebraMap k K c ∈ R}
    (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : toFieldSubalgebra R hR ∈ Desingularization.LogRegularModels.spec (toFieldSubalgebra A hA) := by
  obtain ⟨h1, h2, h3⟩ := hB.spec_iff.1 h
  exact (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).spec_iff.2 ⟨h1, h2, h3⟩

theorem isIntegral_of_subalgebra_subset {R₁ R₂ F : Type*} [CommRing R₁] [CommRing R₂] [CommRing F] [Algebra R₁ F] [Algebra R₂ F]
    (S₁ : Subalgebra R₁ F) (S₂ : Subalgebra R₂ F) (h : ∀ x, x ∈ S₁ → x ∈ S₂) {x : F} (hx : IsIntegral S₁ x) : IsIntegral S₂ x := by
  let f : S₁ →+* S₂ :=
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem isAffineChart_toFieldSubalgebra {A : Subalgebra vk.integer K} {hA : ∀ c : k, algebraMap k K c ∈ A} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) :
    Desingularization.LogRegularModels.IsAffineChart (toFieldSubalgebra A hA) := by
  obtain ⟨⟨T, hT⟩, hfr, hn⟩ := h
  refine ⟨⟨T, ?_⟩, hfr, fun x hx => hn x (isIntegral_of_subalgebra_subset _ _ (fun _ h => h) hx)⟩
  apply le_antisymm
  · refine Algebra.adjoin_le fun x hx => ?_
    show x ∈ A
    rw [← hT]; exact Algebra.subset_adjoin hx
  · intro x hx
    have hx' : x ∈ Algebra.adjoin vk.integer (T : Set K) := by rw [hT]; exact hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r => exact Subalgebra.algebraMap_mem _ (r : k)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

private theorem algebraMap_mem_of_inv_uniformizer_mem (D : Subalgebra vk.integer K) (h : (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk))⁻¹ ∈ D) (e : k) : algebraMap k K e ∈ D := by
  by_cases he : e = 0
  · rw [he, map_zero]; exact D.zero_mem
  have hπ0 : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))
  have hve : 0 < (vk e)⁻¹ := inv_pos.2 (zero_lt_iff.2 ((vk.ne_zero_iff).2 he))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hve (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
  have h1 : vk (e * (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    have := mul_le_mul_of_nonneg_left hn.le (zero_le (a := vk e))
    rwa [mul_inv_cancel₀ ((vk.ne_zero_iff).2 he)] at this
  have h2 : algebraMap k K e = algebraMap k K (e * (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n) * ((algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk))⁻¹) ^ n := by
    rw [map_mul, map_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hπ0), mul_one]
  rw [h2]
  exact mul_mem (D.algebraMap_mem (⟨e * (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n, h1⟩ : vk.integer)) (pow_mem h n)

theorem exists_eq_C_mul_isPrimitive {σ : Type} (p : MvPolynomial σ k) (hp : p ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ∃ p' : MvPolynomial σ k, Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk p' ∧ p = MvPolynomial.C c * p' := by
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image p.support (fun m => vk (p.coeff m)) (MvPolynomial.support_nonempty.2 hp)
  have hc : p.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hm₀
  have hvc : vk (p.coeff m₀) ≠ 0 := (vk.ne_zero_iff).2 hc
  refine ⟨p.coeff m₀, hc, MvPolynomial.C (p.coeff m₀)⁻¹ * p, ⟨fun m => ?_, m₀, ?_⟩, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hm : m ∈ p.support
    · rw [inv_mul_le_iff₀ (zero_lt_iff.2 hvc), mul_one]
      exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero]
      exact zero_le
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]

theorem ne_zero_of_isPrimitive {σ : Type} {p : MvPolynomial σ k} (hp : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk p) : p ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm⟩ := hp.2
  rw [MvPolynomial.coeff_zero_apply, map_zero] at hm
  exact zero_ne_one hm

noncomputable def horizontalLogCoordOverField {R : Subalgebra vk.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (hm : C.m = 0) :
    Desingularization.LogRegularModels.LogCoordinates (toFieldSubalgebra R (C.hor hm).2) ({1} : Set K) where
  r := C.r
  c := C.c
  d := C.d
  e := C.e
  Q := ⊤
  y := C.y
  W := C.W
  fg := by
    have : IsEmpty (Fin C.r) := by rw [(C.hor hm).1]; infer_instance
    apply (AddSubmonoid.fg_iff _).2
    refine ⟨∅, ?_, Set.finite_empty⟩
    rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]
    exact AddSubmonoid.zero_mem _
  sat := fun _ _ _ _ => AddSubmonoid.mem_top _
  gen := by
    rw [eq_top_iff]
    intro x _
    exact AddSubgroup.subset_closure (AddSubmonoid.mem_top x)
  maxl := by
    have h1 : IsEmpty (Fin C.r) := by rw [(C.hor hm).1]; infer_instance
    have h2 : IsEmpty (Fin C.m) := by rw [hm]; infer_instance
    rw [nonUnits_toFieldSubalgebra, spanIn_toFieldSubalgebra, C.maxl]
    congr 2
    ext f
    constructor
    · rintro ⟨q, _, _, hq, _⟩
      exact absurd (fun s => h2.elim s) hq
    · rintro ⟨a, _, ha, _⟩
      exact absurd (Subsingleton.elim a 0) ha
  res := by
    refine ⟨fun p hp => ?_, fun f hf => ?_⟩
    · obtain ⟨c, hc, p', hp', rfl⟩ := exists_eq_C_mul_isPrimitive (vk := vk) p hp
      have hU := C.res.1 p' hp'
      have hc0 : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
      rw [map_mul, MvPolynomial.aeval_C]
      refine ⟨mul_mem ((C.hor hm).2 c) hU.1, mul_ne_zero hc0 hU.2.1, ?_⟩
      rw [mul_inv, ← map_inv₀]
      exact mul_mem ((C.hor hm).2 c⁻¹) hU.2.2
    · obtain ⟨q, hq, hqN⟩ := C.res.2 f hf
      exact ⟨q, ne_zero_of_isPrimitive hq, hqN⟩
  sep := fun f hf => by
    obtain ⟨q, _, h1, h2⟩ := C.sep f hf
    exact ⟨q, h1, h2⟩
  dim := C.dim
  bdry := ⟨0, AddSubmonoid.mem_top _, fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩, by simp⟩
end

theorem stableIdealIsMonomialHorizontal_of_specLocalization {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : StableIdealIsMonomialHorizontal vk := by
  intro K _ _ R πR hR C hm τ I ⟨h0, hT, hIdealSubset, hsp, hk⟩
  have : Desingularization.PerfectBaseField k := ⟨Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.perfect⟩
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) :=
    ⟨(C.hor hm).2 _, (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)), by rw [← map_inv₀]; exact (C.hor hm).2 _⟩
  have hemp : IsEmpty (Fin C.m) := by rw [hm]; infer_instance
  obtain ⟨A, hA, hRA⟩ := hR
  have hπ0 : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))
  obtain ⟨hA', hspec⟩ := hB.away_chart (f := algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) hA (A.algebraMap_mem (⟨(Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le⟩ : vk.integer)) hπ0
  have hA'c : ∀ c : k, algebraMap k K c ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) :=
    algebraMap_mem_of_inv_uniformizer_mem _ (Algebra.subset_adjoin (Or.inr rfl))
  have hRA' : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk))) := by
    rw [hspec]; exact ⟨hRA, hU⟩
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (toFieldSubalgebra R (C.hor hm).2) := ⟨toFieldSubalgebra _ hA'c, isAffineChart_toFieldSubalgebra hA', toFieldSubalgebra_mem_spec hB hRA'⟩
  have hTaylorStableMonomial := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.taylorStableIdealMonomial k K (fun _ => ({1} : Set K)) (toFieldSubalgebra R (C.hor hm).2) hpt (horizontalLogCoordOverField C hm) τ I h0 hT hIdealSubset
    ((spanIn_toFieldSubalgebra I).trans hsp) hk
  rw [spanIn_toFieldSubalgebra] at hTaylorStableMonomial
  show I = _
  apply Set.Subset.antisymm
  · intro x hx
    rw [hTaylorStableMonomial] at hx
    refine Submodule.span_mono ?_ hx
    rintro m ⟨hmI, a, _, rfl⟩
    refine ⟨hmI, (1, a), fun s => hemp.elim s, one_ne_zero, ?_⟩
    show Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a = algebraMap k K 1 * _
    rw [map_one, one_mul]; rfl
  · intro x hx
    rw [← hsp]
    exact Submodule.span_mono Set.inter_subset_left hx

end Desingularization.SemistableReduction.LevelIdeals
