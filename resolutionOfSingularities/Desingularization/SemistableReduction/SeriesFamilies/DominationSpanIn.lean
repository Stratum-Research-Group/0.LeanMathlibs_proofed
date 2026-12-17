import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealDefs
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma subset_spanIn {R : Subalgebra k K} {T : Set K} : T ⊆ Desingularization.LogRegularModels.spanIn R T := fun _ h => Submodule.subset_span h

lemma spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ Desingularization.LogRegularModels.spanIn R T') : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R T' := by
  unfold Desingularization.LogRegularModels.spanIn at *
  exact Submodule.span_le.mpr h

lemma spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R T' :=
  spanIn_subset_of_subset_spanIn (h.trans subset_spanIn)

lemma zero_mem_spanIn {R : Subalgebra k K} {T : Set K} : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R T := Submodule.zero_mem _

lemma add_mem_spanIn {R : Subalgebra k K} {T : Set K} {x y : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) (hy : y ∈ Desingularization.LogRegularModels.spanIn R T) :
    x + y ∈ Desingularization.LogRegularModels.spanIn R T := Submodule.add_mem _ hx hy

lemma mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R T := by
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R T := Submodule.smul_mem _ _ hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

lemma spanIn_induction {R : Subalgebra k K} {T : Set K} {p : K → Prop} (h0 : p 0) (hT : ∀ x ∈ T, p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ r ∈ R, ∀ x, p x → p (r * x)) {x : K}
    (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) : p x := by
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hT x h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact hmul r r.2 x hx

lemma spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ Desingularization.LogRegularModels.spanIn S T') :
    Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn S T' := fun x hx =>
  spanIn_induction zero_mem_spanIn h (fun _ _ => add_mem_spanIn) (fun r hr _ hx => mul_mem_spanIn (hRS hr) hx) hx

lemma spanIn_spanIn_of_le {R S : Subalgebra k K} (hRS : R ≤ S) {T : Set K} : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (spanIn_subset_spanIn_of_le hRS subset_spanIn)
  · exact spanIn_mono subset_spanIn

lemma spanIn_union_subset {R : Subalgebra k K} {T T' U : Set K} (h : T ⊆ Desingularization.LogRegularModels.spanIn R U) (h' : T' ⊆ Desingularization.LogRegularModels.spanIn R U) :
    Desingularization.LogRegularModels.spanIn R (T ∪ T') ⊆ Desingularization.LogRegularModels.spanIn R U := spanIn_subset_of_subset_spanIn (Set.union_subset h h')

lemma dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R S) (h2 : Desingularization.LogRegularModels.Dominates S T) : Desingularization.LogRegularModels.Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, le_rfl⟩

lemma isUnit_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x ↔ Desingularization.LogRegularModels.IsUnitIn R' (i x) := by
  unfold Desingularization.LogRegularModels.IsUnitIn; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rw [isUnit_comap_iff, isUnit_comap_iff, map_sub, map_one]
  exact h (i x) hx

lemma isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsNormal R') : IsNormal (R'.comap i) := by
  intro x hx
  let φ : (R'.comap i) →+* R' :=
    (i.toRingHom.comp (R'.comap i).val.toRingHom).codRestrict R' (fun y => y.2)
  have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap (R'.comap i) K) := by
    ext y; rfl
  have := IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx
  exact h _ this

lemma span_singleton_mul_span_singleton {S : Subalgebra k K} (g f : K) :
    (Submodule.span S {g} * Submodule.span S {f} : Submodule S K) = Submodule.span S {g * f} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

lemma le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma le_normalize (C : Subalgebra k K) : C ≤ Desingularization.LogRegularModels.normalization C := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral C x from isIntegral_algebraMap (x := (⟨x, hx⟩ : C)))

lemma mem_of_mem_spec_normalize_adjoin {T : Set K} {R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k T)))
    {x : K} (hx : x ∈ T) : x ∈ R :=
  le_of_mem_spec h (le_normalize _ (Algebra.subset_adjoin hx))

lemma algHom_mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩; rwa [← i.toRingHom.injective he]
  · intro hx; exact ⟨x, hx, rfl⟩

lemma isUnit_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) ↔ Desingularization.LogRegularModels.IsUnitIn R x := by
  unfold Desingularization.LogRegularModels.IsUnitIn; rw [← map_inv₀, algHom_mem_map_iff, algHom_mem_map_iff, map_ne_zero]

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) : Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => id (h.1 ((algHom_mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ Desingularization.LogRegularModels.nonUnits R' := h.2 ⟨(algHom_mem_map_iff i).mpr hx, fun h' => hu ((isUnit_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnit_comap_iff i).mp h')⟩

theorem zpow_mem_of_inv_mem {S : Subalgebra k K'} {v : K'} (h1 : v ∈ S) (h2 : v⁻¹ ∈ S) (n : ℤ) : v ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact S.pow_mem h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact S.pow_mem h2 m

theorem pow_mul_zpow_neg_eq_zpow_neg_mul_pow (y c μ : K') (M : ℕ) (e : ℤ) (hμ : μ ≠ 0) :
    y ^ M * c ^ (-e) = (μ ^ M * c) ^ (-e) * (y * μ ^ e) ^ M := by
  rw [mul_zpow, mul_pow, ← zpow_natCast (μ ^ e), ← zpow_mul, ← zpow_natCast μ M, ← zpow_mul]
  have : μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ)) = 1 := by
    rw [← zpow_add₀ hμ]; ring_nf; simp
  calc y ^ M * c ^ (-e) = (μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ))) * (c ^ (-e) * y ^ M) := by rw [this]; ring
    _ = _ := by ring

lemma isUnit_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnit_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnit_div_of_spanIn_singleton_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Desingularization.LogRegularModels.spanIn R {x} = Desingularization.LogRegularModels.spanIn R {y}) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn R {y} := by rw [← h]; exact Submodule.subset_span rfl
  have h2 : y ∈ Desingularization.LogRegularModels.spanIn R {x} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, he⟩ := mem_spanIn_singleton.mp h1
  obtain ⟨s, hs, he'⟩ := mem_spanIn_singleton.mp h2
  refine ⟨?_, div_ne_zero hx hy, ?_⟩
  · have : x / y = r := by rw [he, mul_div_cancel_right₀ r hy]
    rw [this]; exact hr
  · have : (x / y)⁻¹ = s := by rw [inv_div, he', mul_div_cancel_right₀ s hx]
    rw [this]; exact hs

lemma spanIn_eq_spanIn_singleton_of_mem {R : Subalgebra k K} {S : Set K} {f : K} (hf : f ∈ S)
    (h : ∀ x ∈ S, x ∈ Desingularization.LogRegularModels.spanIn R {f}) : Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {f} := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.mpr h
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hf))

lemma dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Desingularization.LogRegularModels.Dominates (R'.comap i) R) : Desingularization.LogRegularModels.Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact id (h.1 hx)
  · rintro y ⟨hy, hu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    have : x ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i) := h.2 ⟨hx, fun h' => hu ((isUnit_map_iff i).mpr h')⟩
    exact ⟨id this.1, fun h' => this.2 ((isUnit_comap_iff i).mpr h')⟩

end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
