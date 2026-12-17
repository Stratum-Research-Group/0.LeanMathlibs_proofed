import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TranscendenceDegreeOfTranscendental
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem subset_span {R : Subalgebra vk.integer K} {S : Set K} : S ⊆ span R S := Submodule.subset_span

theorem span_subset_span_of_le {R R' : Subalgebra vk.integer K} {S T : Set K} (h : R ≤ R') (hS : S ⊆ span R' T) :
    span R S ⊆ span R' T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact (Submodule.span R' T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span R' T).add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [this]; exact (Submodule.span R' T).smul_mem _ hx

theorem mem_span_singleton_iff {R : Subalgebra vk.integer K} {g x : K} : x ∈ span R {g} ↔ ∃ r ∈ R, x = r * g := by
  change x ∈ Submodule.span R {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem span_eq_span_singleton_of_subset {R : Subalgebra vk.integer K} {S : Set K} {g : K} (hg : g ∈ S) (hS : S ⊆ span R {g}) :
    span R S = span R {g} :=
  Set.Subset.antisymm (span_subset_span_of_le le_rfl hS) (span_subset_span_of_le le_rfl (Set.singleton_subset_iff.2 (subset_span hg)))

theorem dominates_trans {R S T : Subalgebra vk.integer K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCoeffsIn_mono {σ : Type} {S S' : Set K} (h : S ⊆ S') {F : MvPowerSeries σ K} (hF : HasCoeffsIn S F) :
    HasCoeffsIn S' F := fun d => h (hF d)

theorem scalesByUnit_mono {σ : Type} {R R' : Subalgebra vk.integer K} (h : R ≤ R') {τ : K → MvPowerSeries σ K} {m : K}
    (hs : ScalesByUnit R τ m) : ScalesByUnit R' τ m := by
  obtain ⟨u, hu, h1, h2⟩ := hs
  exact ⟨u, fun d => h (hu d), h1, h2⟩

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) :
    HasCoeffsIn R (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem scalesByUnit_div (hA : CoeffSpanProperties vk) {σ : Type} {R : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) {m m' : K}
    (h1 : ScalesByUnit R τ m) (h2 : ScalesByUnit R τ m') (hm' : m' ≠ 0) : ScalesByUnit R τ (m / m') := by
  obtain ⟨u, hu, hu1, hτu⟩ := h1
  obtain ⟨u', hu', hu'1, hτu'⟩ := h2
  have hU : IsUnitIn R (constantCoeff u') := by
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

theorem scalesByUnit_bot_of_expansion_eq_C {σ : Type} {τ : K → MvPowerSeries σ K} {T : K} (h : τ T = C T) :
    ScalesByUnit (⊥ : Subalgebra vk.integer K) τ T :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact (⊥ : Subalgebra vk.integer K).one_mem
    · exact (⊥ : Subalgebra vk.integer K).zero_mem, by simp, by rw [h, mul_one]⟩

theorem scalesByUnit_bot_of_expansion_eq_C_mul_one_add_X {σ : Type} {τ : K → MvPowerSeries σ K} {T : K} {s : σ} (h : τ T = C T * (1 + X s)) :
    ScalesByUnit (⊥ : Subalgebra vk.integer K) τ T :=
  ⟨1 + X s, fun d => by
    classical
    rw [map_add, coeff_one, coeff_X]
    refine (⊥ : Subalgebra vk.integer K).add_mem ?_ ?_ <;> split_ifs <;>
      first | exact (⊥ : Subalgebra vk.integer K).one_mem | exact (⊥ : Subalgebra vk.integer K).zero_mem, by simp, h⟩
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_comap_restrictScalars_iff {i : K →ₐ[k] K'} {z : Subalgebra vk.integer K'} {x : K} : x ∈ z.comap (i.restrictScalars vk.integer) ↔ i x ∈ z := Iff.rfl

theorem isUnitIn_of_isUnitIn_map {i : K →ₐ[k] K'} {R : Subalgebra vk.integer K} {f : K} (hf : f ∈ R) (h : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i f)) :
    IsUnitIn R f := by
  obtain ⟨-, h0, hinv⟩ := h
  obtain ⟨r, hr, hr'⟩ := Subalgebra.mem_map.1 hinv
  have hf0 : f ≠ 0 := by rintro rfl; exact h0 (map_zero i)
  have : r = f⁻¹ := (i : K →+* K').injective (by show i r = i f⁻¹; rw [map_inv₀]; exact hr')
  exact ⟨hf, hf0, this ▸ hr⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {z : Subalgebra vk.integer K'} (hz : CommutativeAlgebra.IsLocalSubalgebra z) : CommutativeAlgebra.IsLocalSubalgebra (z.comap (i.restrictScalars vk.integer)) := by
  have key : ∀ y, i y ∈ z → IsUnitIn z (i y) → IsUnitIn (z.comap (i.restrictScalars vk.integer)) y := by
    intro y hy hu
    obtain ⟨_, h0, hinv⟩ := hu
    refine ⟨mem_comap_restrictScalars_iff.2 hy, fun h => h0 (by rw [h, map_zero]), ?_⟩
    rw [mem_comap_restrictScalars_iff, map_inv₀]; exact hinv
  intro x hx
  have hx' : i x ∈ z := mem_comap_restrictScalars_iff.1 hx
  rcases hz _ hx' with h | h
  · exact Or.inl (key x hx' h)
  · refine Or.inr (key (1 - x) ?_ ?_)
    · rw [map_sub, map_one]; exact h.1
    · rw [map_sub, map_one]; exact h

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {z : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates z (R.map (i.restrictScalars vk.integer))) :
    Dominates (z.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun r hr => mem_comap_restrictScalars_iff.2 (h.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)), ?_⟩
  rintro f ⟨hf, hnu⟩
  have hfm : i f ∈ R.map (i.restrictScalars vk.integer) := Subalgebra.mem_map.2 ⟨f, hf, rfl⟩
  have h1 : i f ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := ⟨hfm, fun hu => hnu (isUnitIn_of_isUnitIn_map hf hu)⟩
  obtain ⟨hz, hnz⟩ := h.2 h1
  refine ⟨mem_comap_restrictScalars_iff.2 hz, fun hu => hnz ?_⟩
  obtain ⟨_, h0, hinv⟩ := hu
  refine ⟨hz, (map_ne_zero i).2 h0, ?_⟩
  have := mem_comap_restrictScalars_iff.1 hinv
  rwa [map_inv₀] at this

theorem coeff_expansion_of_inducesPresentation {i : K →ₐ[k] K'} {p₀ : LocalPresentation vk K} {p : LocalPresentation vk K'}
    (h : InducesPresentation ⊤ ((i.restrictScalars vk.integer).comp (Subalgebra.val ⊤)) p₀ p) : ∃ hN : p.N = p₀.N, ∀ f d,
    coeff d (p.τ (i f)) = i (coeff (Finsupp.equivMapDomain (finCongr hN) d) (p₀.τ f)) := by
  obtain ⟨hN, -, -, hc⟩ := h
  refine ⟨hN, fun f d => ?_⟩
  obtain ⟨_, he⟩ := hc ⟨f, trivial⟩ d
  exact he

theorem scalesByUnit_map_of_inducesPresentation {i : K →ₐ[k] K'} {p₀ : LocalPresentation vk K} {p : LocalPresentation vk K'}
    (h : InducesPresentation ⊤ ((i.restrictScalars vk.integer).comp (Subalgebra.val ⊤)) p₀ p) {R : Subalgebra vk.integer K} {m : K}
    (hs : ScalesByUnit R p₀.τ m) : ScalesByUnit (R.map (i.restrictScalars vk.integer)) p.τ (i m) := by
  obtain ⟨hN, hc⟩ := coeff_expansion_of_inducesPresentation h
  obtain ⟨u, hu, hu1, hτ⟩ := hs
  obtain ⟨u', hcu⟩ : ∃ u' : MvPowerSeries (Fin p.N) K',
      ∀ d, coeff d u' = i (coeff (Finsupp.equivMapDomain (finCongr hN) d) u) := ⟨fun d => _, fun d => rfl⟩
  refine ⟨u', fun d => by rw [hcu]; exact Subalgebra.mem_map.2 ⟨_, hu _, rfl⟩, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcu, Finsupp.equivMapDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hu1, map_one]
  · ext d
    rw [hc, hτ, coeff_C_mul, coeff_C_mul, map_mul, hcu]

theorem hasCoeffsIn_map_of_inducesPresentation {i : K →ₐ[k] K'} {p₀ : LocalPresentation vk K} {p : LocalPresentation vk K'}
    (h : InducesPresentation ⊤ ((i.restrictScalars vk.integer).comp (Subalgebra.val ⊤)) p₀ p) {R : Subalgebra vk.integer K} {f : K}
    (hf : HasCoeffsIn R (p₀.τ f)) : HasCoeffsIn (R.map (i.restrictScalars vk.integer)) (p.τ (i f)) := by
  obtain ⟨hN, hc⟩ := coeff_expansion_of_inducesPresentation h
  intro d
  rw [hc]
  exact Subalgebra.mem_map.2 ⟨_, hf _, rfl⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
