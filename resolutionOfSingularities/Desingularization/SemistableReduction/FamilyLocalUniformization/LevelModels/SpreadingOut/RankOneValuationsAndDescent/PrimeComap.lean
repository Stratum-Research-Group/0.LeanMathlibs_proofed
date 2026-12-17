import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RingHomLift
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_prime_comap_eq {σ : Type} (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {As B₁ : Subalgebra kk L.formField} (hmod : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As B₁) (hO : L.subfieldIntegers ⊆ (As : Set L.formField))
    (Bc : Subalgebra g.vE.integer (MvPowerSeries σ K)) (W : Subring Bc)
    (hlev : ∀ w : W, ∀ d, coeff d ((w : Bc) : MvPowerSeries σ K) ∈ Set.range L.incl)
    (hspan : ∀ x : Bc, (x : MvPowerSeries σ K) ∈
      Submodule.span g.vE.integer (Set.range fun w : W => ((w : Bc) : MvPowerSeries σ K)))
    (cst : B₁ →+* W) (hcst : ∀ r : B₁, ((cst r : Bc) : MvPowerSeries σ K) = C (L.incl r))
    (q : Ideal W) (hq : q.IsPrime)
    (hu : ∀ u : B₁, (u : L.formField) ≠ 0 → (u : L.formField) ∈ L.subfieldIntegers → (u : L.formField)⁻¹ ∈ L.subfieldIntegers → cst u ∉ q) :
    ∃ Q : Ideal Bc, Q.IsPrime ∧ Q.comap W.subtype = q := by
  classical
  let φ : W → MvPowerSeries σ K := fun w => ((w : Bc) : MvPowerSeries σ K)
  set MW := Submodule.span g.vE.integer (Set.range φ) with hMW
  set Mq := Submodule.span g.vE.integer (φ '' (q : Set W)) with hMq
  have hmul : MW * Mq ≤ Mq := by
    rw [hMW, hMq, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨w * w', q.mul_mem_left w hw', rfl⟩
  have claim1 : ∀ x ∈ q.map W.subtype, (x : MvPowerSeries σ K) ∈ Mq := by
    intro x hx
    have hx' : x ∈ Submodule.span Bc (W.subtype '' (q : Set W)) := hx
    refine Submodule.span_induction (p := fun (x : Bc) _ => (x : MvPowerSeries σ K) ∈ Mq) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨w, hw, rfl⟩
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    · exact Mq.zero_mem
    · intro x y _ _ hx hy
      exact Mq.add_mem hx hy
    · intro r x _ hx
      exact hmul (Submodule.mul_mem_mul (hspan r) hx)
  rw [← Ideal.comap_map_eq_self_iff_of_isPrime]
  refine le_antisymm (fun y hy => ?_) Ideal.le_comap_map
  have h1 : φ y ∈ Mq := claim1 _ hy
  obtain ⟨n, f, gq, hsum⟩ := Submodule.mem_span_set'.mp h1
  choose w hwq hw using fun i => (gq i).2
  choose yd hyd using hlev y
  choose wd hwd using fun i => hlev (w i)
  obtain ⟨b, hb, hcomb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_coeffs_mem_subfieldIntegers_of_sum L (fun i => ((f i : g.vE.integer) : g.Eb)) (fun i => (f i).2)
  have hy_d : ∀ d, yd d = ∑ i, b i * wd i d := by
    intro d
    apply hcomb
    rw [hyd d]
    show coeff d (φ y) = _
    rw [← hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw i, hwd i d]
    show coeff d (f i • φ (w i)) = _
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, coeff_C_mul]
    rfl
  obtain ⟨u, huB, hu0, hu1, hui, hden⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_unit_mul_mem_of_isLocalizationAtUnits hmod (Finset.univ.image b) (fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hO (hb i))
  have hβ : ∀ i, u * b i ∈ B₁ := fun i => hden _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have heq : cst ⟨u, huB⟩ * y = ∑ i, cst ⟨u * b i, hβ i⟩ * w i := by
    apply Subtype.ext
    apply Subtype.ext
    have hl : (((cst ⟨u, huB⟩ * y : W) : Bc) : MvPowerSeries σ K) = C (L.incl u) * φ y := by
      show ((cst ⟨u, huB⟩ : Bc) : MvPowerSeries σ K) * φ y = _
      rw [hcst]
    have hr : (((∑ i, cst ⟨u * b i, hβ i⟩ * w i : W) : Bc) : MvPowerSeries σ K) = ∑ i, C (L.incl (u * b i)) * φ (w i) := by
      rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show ((cst ⟨u * b i, hβ i⟩ : Bc) : MvPowerSeries σ K) * φ (w i) = _
      rw [hcst]
    rw [hl, hr]
    ext d
    rw [coeff_C_mul, map_sum]
    simp only [coeff_C_mul]
    show L.incl u * coeff d ((y : Bc) : MvPowerSeries σ K) = ∑ i, L.incl (u * b i) * coeff d ((w i : Bc) : MvPowerSeries σ K)
    rw [← hyd d, hy_d d, ← map_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hwd i d, ← map_mul, mul_assoc]
  have hmem : cst ⟨u, huB⟩ * y ∈ q := by
    rw [heq]
    exact q.sum_mem fun i _ => q.mul_mem_left _ (hwq i)
  exact (hq.mem_or_mem hmem).resolve_left (hu ⟨u, huB⟩ hu0 hu1 hui)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift
