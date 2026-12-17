import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DescentIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_span_singleton {R : Subalgebra vk.integer K} {x y : K} : x ∈ span R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma subset_span {R : Subalgebra vk.integer K} {T : Set K} : T ⊆ span R T := fun _ h => Submodule.subset_span h

lemma span_subset_of_subset_span {R : Subalgebra vk.integer K} {T T' : Set K} (h : T ⊆ span R T') : span R T ⊆ span R T' := by
  unfold span at *
  exact Submodule.span_le.mpr h

lemma span_mono {R : Subalgebra vk.integer K} {T T' : Set K} (h : T ⊆ T') : span R T ⊆ span R T' :=
  span_subset_of_subset_span (h.trans subset_span)

lemma zero_mem_span {R : Subalgebra vk.integer K} {T : Set K} : (0 : K) ∈ span R T := Submodule.zero_mem _

lemma add_mem_span {R : Subalgebra vk.integer K} {T : Set K} {x y : K} (hx : x ∈ span R T) (hy : y ∈ span R T) :
    x + y ∈ span R T := Submodule.add_mem _ hx hy

lemma mul_mem_span {R : Subalgebra vk.integer K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R T) :
    r * x ∈ span R T := by
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R T := Submodule.smul_mem _ _ hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

lemma span_induction {R : Subalgebra vk.integer K} {T : Set K} {p : K → Prop} (h0 : p 0) (hT : ∀ x ∈ T, p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ r ∈ R, ∀ x, p x → p (r * x)) {x : K}
    (hx : x ∈ span R T) : p x := by
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hT x h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact hmul r r.2 x hx

lemma span_subset_span_of_le {R S : Subalgebra vk.integer K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ span S T') :
    span R T ⊆ span S T' := fun x hx =>
  span_induction zero_mem_span h (fun _ _ => add_mem_span) (fun r hr _ hx => mul_mem_span (hRS hr) hx) hx

lemma span_span_of_le {R S : Subalgebra vk.integer K} (hRS : R ≤ S) {T : Set K} : span S (span R T) = span S T := by
  apply Set.Subset.antisymm
  · exact span_subset_of_subset_span (span_subset_span_of_le hRS subset_span)
  · exact span_mono subset_span

lemma span_union_subset {R : Subalgebra vk.integer K} {T T' U : Set K} (h : T ⊆ span R U) (h' : T' ⊆ span R U) :
    span R (T ∪ T') ⊆ span R U := span_subset_of_subset_span (Set.union_subset h h')

lemma dominates_trans {R S T : Subalgebra vk.integer K} (h1 : Dominates R S) (h2 : Dominates S T) : Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, le_rfl⟩

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {x : K} : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) x ↔ IsUnitIn R' (i x) := by
  unfold IsUnitIn; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, map_ne_zero]

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact h (i x) hx

lemma isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : IsNormal R') : IsNormal (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  let φ : (R'.comap (i.restrictScalars vk.integer)) →+* R' :=
    (i.toRingHom.comp (R'.comap (i.restrictScalars vk.integer)).val.toRingHom).codRestrict R' (fun y => y.2)
  have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap (R'.comap (i.restrictScalars vk.integer)) K) := by
    ext y; rfl
  have := IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx
  exact h _ this

lemma span_singleton_mul_span_singleton {S : Subalgebra vk.integer K} (g f : K) :
    (Submodule.span S {g} * Submodule.span S {f} : Submodule S K) = Submodule.span S {g * f} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

lemma le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma le_normalization (C : Subalgebra vk.integer K) : C ≤ GlobalPrincipalization.normalization C := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral C x from isIntegral_algebraMap (x := (⟨x, hx⟩ : C)))

lemma mem_of_mem_spec_normalization_adjoin {T : Set K} {R : Subalgebra vk.integer K} (h : R ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer T)))
    {x : K} (hx : x ∈ T) : x ∈ R :=
  le_of_mem_spec h (le_normalization _ (Algebra.subset_adjoin hx))

lemma mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} : i x ∈ R.map (i.restrictScalars vk.integer) ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩; rwa [← i.toRingHom.injective he]
  · intro hx; exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn; rw [← map_inv₀, mem_map_iff, mem_map_iff, map_ne_zero]

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (h : Dominates R' (R.map (i.restrictScalars vk.integer))) : Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => id (h.1 ((mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ nonunitsIn R' := h.2 ⟨(mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mp h')⟩

theorem zpow_mem_of_inv_mem {S : Subalgebra vk.integer K'} {v : K'} (h1 : v ∈ S) (h2 : v⁻¹ ∈ S) (n : ℤ) : v ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact S.pow_mem h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact S.pow_mem h2 m

theorem pow_mul_zpow_neg_eq (y c μ : K') (M : ℕ) (e : ℤ) (hμ : μ ≠ 0) :
    y ^ M * c ^ (-e) = (μ ^ M * c) ^ (-e) * (y * μ ^ e) ^ M := by
  rw [mul_zpow, mul_pow, ← zpow_natCast (μ ^ e), ← zpow_mul, ← zpow_natCast μ M, ← zpow_mul]
  have : μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ)) = 1 := by
    rw [← zpow_add₀ hμ]; ring_nf; simp
  calc y ^ M * c ^ (-e) = (μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ))) * (c ^ (-e) * y ^ M) := by rw [this]; ring
    _ = _ := by ring

lemma isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div_of_span_eq {R : Subalgebra vk.integer K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : span R {x} = span R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ span R {y} := by rw [← h]; exact Submodule.subset_span rfl
  have h2 : y ∈ span R {x} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, he⟩ := mem_span_singleton.mp h1
  obtain ⟨s, hs, he'⟩ := mem_span_singleton.mp h2
  refine ⟨?_, div_ne_zero hx hy, ?_⟩
  · have : x / y = r := by rw [he, mul_div_cancel_right₀ r hy]
    rw [this]; exact hr
  · have : (x / y)⁻¹ = s := by rw [inv_div, he', mul_div_cancel_right₀ s hx]
    rw [this]; exact hs

lemma span_eq_span_singleton_of_mem {R : Subalgebra vk.integer K} {S : Set K} {f : K} (hf : f ∈ S)
    (h : ∀ x ∈ S, x ∈ span R {f}) : span R S = span R {f} := by
  unfold span
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.mpr h
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hf))

lemma dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (h : Dominates (R'.comap (i.restrictScalars vk.integer)) R) : Dominates R' (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact id (h.1 hx)
  · rintro y ⟨hy, hu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    have : x ∈ nonunitsIn (R'.comap (i.restrictScalars vk.integer)) := h.2 ⟨hx, fun h' => hu ((isUnitIn_map_iff i).mpr h')⟩
    exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mpr h')⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
