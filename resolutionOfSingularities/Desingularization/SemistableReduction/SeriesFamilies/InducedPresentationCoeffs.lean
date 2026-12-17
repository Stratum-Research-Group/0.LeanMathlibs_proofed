import Desingularization.SemistableReduction.SeriesFamilies.TranscendenceDegreeAdjoin
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ScalingMoves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} {S T : Set K} (h : R ≤ R') (hS : S ⊆ Desingularization.LogRegularModels.spanIn R' T) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact (Submodule.span R' T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span R' T).add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [this]; exact (Submodule.span R' T).smul_mem _ hx

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  change x ∈ Submodule.span R {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_eq_singleton_of_mem_of_subset {R : Subalgebra k K} {S : Set K} {g : K} (hg : g ∈ S) (hS : S ⊆ Desingularization.LogRegularModels.spanIn R {g}) :
    Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {g} :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl hS) (spanIn_subset_spanIn_of_le le_rfl (Set.singleton_subset_iff.2 (subset_spanIn hg)))

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates T S) (h2 : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCoeffsIn_mono {σ : Type} {S S' : Set K} (h : S ⊆ S') {F : MvPowerSeries σ K} (hF : HasCoeffsIn S F) :
    HasCoeffsIn S' F := fun d => h (hF d)

theorem mapsToUnitMultiple_mono {σ : Type} {R R' : Subalgebra k K} (h : R ≤ R') {τ : K → MvPowerSeries σ K} {m : K}
    (hs : MapsToUnitMultiple R τ m) : MapsToUnitMultiple R' τ m := by
  obtain ⟨u, hu, h1, h2⟩ := hs
  exact ⟨u, fun d => h (hu d), h1, h2⟩

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) :
    HasCoeffsIn R (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem mapsToUnitMultiple_div (hA : CoeffSpanProperties k) {σ : Type} {R : Subalgebra k K} (τ : SeriesAlgHom k K σ) {m m' : K}
    (h1 : MapsToUnitMultiple R τ m) (h2 : MapsToUnitMultiple R τ m') (hm' : m' ≠ 0) : MapsToUnitMultiple R τ (m / m') := by
  obtain ⟨u, hu, hu1, hτu⟩ := h1
  obtain ⟨u', hu', hu'1, hτu'⟩ := h2
  have hU : Desingularization.LogRegularModels.IsUnitIn R (constantCoeff u') := by
    rw [hu'1]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hu' hU
  refine ⟨u * u'⁻¹, hasCoeffsIn_mul hu hinv, ?_, ?_⟩
  · have := congrArg constantCoeff hmul
    rw [map_mul, hu'1, one_mul, map_one] at this
    rw [map_mul, hu1, this, one_mul]
  · have e1 : τ (m / m') * τ m' = τ m := by rw [← map_mul, div_mul_cancel₀ m hm']
    have e2 : (C m' : MvPowerSeries σ K) * C m'⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hm', map_one]
    calc τ (m / m') = τ (m / m') * ((C m' * C m'⁻¹) * (u' * u'⁻¹)) := by rw [e2, hmul, mul_one, mul_one]
      _ = (τ (m / m') * (C m' * u')) * (C m'⁻¹ * u'⁻¹) := by ring
      _ = C m * u * (C m'⁻¹ * u'⁻¹) := by rw [← hτu', e1, hτu]
      _ = C (m / m') * (u * u'⁻¹) := by rw [div_eq_mul_inv, map_mul]; ring

theorem mapsToUnitMultiple_bot_of_expand_eq_C {σ : Type} {τ : K → MvPowerSeries σ K} {T : K} (h : τ T = C T) :
    MapsToUnitMultiple (⊥ : Subalgebra k K) τ T :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact (⊥ : Subalgebra k K).one_mem
    · exact (⊥ : Subalgebra k K).zero_mem, by simp, by rw [h, mul_one]⟩

theorem mapsToUnitMultiple_bot_of_expand_eq_C_mul_one_add_X {σ : Type} {τ : K → MvPowerSeries σ K} {T : K} {s : σ} (h : τ T = C T * (1 + X s)) :
    MapsToUnitMultiple (⊥ : Subalgebra k K) τ T :=
  ⟨1 + X s, fun d => by
    classical
    rw [map_add, coeff_one, coeff_X]
    refine (⊥ : Subalgebra k K).add_mem ?_ ?_ <;> split_ifs <;>
      first | exact (⊥ : Subalgebra k K).one_mem | exact (⊥ : Subalgebra k K).zero_mem, by simp, h⟩
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_comap_iff {i : K →ₐ[k] K'} {z : Subalgebra k K'} {x : K} : x ∈ z.comap i ↔ i x ∈ z := Iff.rfl

theorem isUnitIn_of_map {i : K →ₐ[k] K'} {R : Subalgebra k K} {f : K} (hf : f ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i f)) :
    Desingularization.LogRegularModels.IsUnitIn R f := by
  obtain ⟨-, h0, hinv⟩ := h
  obtain ⟨r, hr, hr'⟩ := Subalgebra.mem_map.1 hinv
  have hf0 : f ≠ 0 := by rintro rfl; exact h0 (map_zero i)
  have : r = f⁻¹ := (i : K →+* K').injective (by show i r = i f⁻¹; rw [map_inv₀]; exact hr')
  exact ⟨hf, hf0, this ▸ hr⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {z : Subalgebra k K'} (hz : BirationalAlgebra.IsLocalSubalgebra z) : BirationalAlgebra.IsLocalSubalgebra (z.comap i) := by
  have key : ∀ y, i y ∈ z → Desingularization.LogRegularModels.IsUnitIn z (i y) → Desingularization.LogRegularModels.IsUnitIn (z.comap i) y := by
    intro y hy hu
    obtain ⟨_, h0, hinv⟩ := hu
    refine ⟨mem_comap_iff.2 hy, fun h => h0 (by rw [h, map_zero]), ?_⟩
    rw [mem_comap_iff, map_inv₀]; exact hinv
  intro x hx
  have hx' : i x ∈ z := mem_comap_iff.1 hx
  rcases hz _ hx' with h | h
  · exact Or.inl (key x hx' h)
  · refine Or.inr (key (1 - x) ?_ ?_)
    · rw [map_sub, map_one]; exact h.1
    · rw [map_sub, map_one]; exact h

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {z : Subalgebra k K'} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates z (R.map i)) :
    Desingularization.LogRegularModels.Dominates (z.comap i) R := by
  refine ⟨fun r hr => mem_comap_iff.2 (h.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)), ?_⟩
  rintro f ⟨hf, hnu⟩
  have hfm : i f ∈ R.map i := Subalgebra.mem_map.2 ⟨f, hf, rfl⟩
  have h1 : i f ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := ⟨hfm, fun hu => hnu (isUnitIn_of_map hf hu)⟩
  obtain ⟨hz, hnz⟩ := h.2 h1
  refine ⟨mem_comap_iff.2 hz, fun hu => hnz ?_⟩
  obtain ⟨_, h0, hinv⟩ := hu
  refine ⟨hz, (map_ne_zero i).2 h0, ?_⟩
  have := mem_comap_iff.1 hinv
  rwa [map_inv₀] at this

theorem coeff_expand_of_induces {i : K →ₐ[k] K'} {p₀ : LocalPresentation k K} {p : LocalPresentation k K'}
    (h : Induces ⊤ (i.comp (Subalgebra.val ⊤)) p₀ p) : ∃ hN : p.N = p₀.N, ∀ f d,
    coeff d (p.τ (i f)) = i (coeff (Finsupp.equivMapDomain (finCongr hN) d) (p₀.τ f)) := by
  obtain ⟨hN, -, -, hc⟩ := h
  refine ⟨hN, fun f d => ?_⟩
  obtain ⟨_, he⟩ := hc ⟨f, trivial⟩ d
  exact he

theorem mapsToUnitMultiple_map_of_induces {i : K →ₐ[k] K'} {p₀ : LocalPresentation k K} {p : LocalPresentation k K'}
    (h : Induces ⊤ (i.comp (Subalgebra.val ⊤)) p₀ p) {R : Subalgebra k K} {m : K}
    (hs : MapsToUnitMultiple R p₀.τ m) : MapsToUnitMultiple (R.map i) p.τ (i m) := by
  obtain ⟨hN, hc⟩ := coeff_expand_of_induces h
  obtain ⟨u, hu, hu1, hτ⟩ := hs
  obtain ⟨u', hcu⟩ : ∃ u' : MvPowerSeries (Fin p.N) K',
      ∀ d, coeff d u' = i (coeff (Finsupp.equivMapDomain (finCongr hN) d) u) := ⟨fun d => _, fun d => rfl⟩
  refine ⟨u', fun d => by rw [hcu]; exact Subalgebra.mem_map.2 ⟨_, hu _, rfl⟩, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcu, Finsupp.equivMapDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hu1, map_one]
  · ext d
    rw [hc, hτ, coeff_C_mul, coeff_C_mul, map_mul, hcu]

theorem hasCoeffsIn_map_of_induces {i : K →ₐ[k] K'} {p₀ : LocalPresentation k K} {p : LocalPresentation k K'}
    (h : Induces ⊤ (i.comp (Subalgebra.val ⊤)) p₀ p) {R : Subalgebra k K} {f : K}
    (hf : HasCoeffsIn R (p₀.τ f)) : HasCoeffsIn (R.map i) (p.τ (i f)) := by
  obtain ⟨hN, hc⟩ := coeff_expand_of_induces h
  intro d
  rw [hc]
  exact Subalgebra.mem_map.2 ⟨_, hf _, rfl⟩
end
end Desingularization.SemistableReduction.BallFamilies.ScalingMoves
