import Desingularization.LogResolution.ThickLocalUniformization.CoordinatesAtVanishingPoints
import Desingularization.LogResolution.ThickLocalUniformization.ResidueIntegrality
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

theorem sumElim_map_apply {K Ω : Type u} (ϑ : K → Ω) {r c s : ℕ} (x : Fin r → K) (y : Fin c → K) (W : Fin s → K) (j) :
    Sum.elim (fun i => ϑ (x i)) (Sum.elim (fun i => ϑ (y i)) fun i => ϑ (W i)) j = ϑ (Sum.elim x (Sum.elim y W) j) := by
  rcases j with i | j | l <;> rfl

theorem isCoordinateSystem_map {p : ℕ} {K Ω : Type u} [Field K] [Field Ω] (w : Valuation Ω ℝ≥0) (ϑ : K →+* Ω) {R : Set K} {r c s : ℕ}
    {x : Fin r → K} {y : Fin c → K} {W : Fin s → K} (h : IsCoordinateSystem p (w.comap ϑ) Set.univ R x y W) :
    IsCoordinateSystem p w (Set.range ϑ) (ϑ '' R) (fun i => ϑ (x i)) (fun i => ϑ (y i)) fun i => ϑ (W i) := by
  refine ⟨fun i => ⟨⟨_, (h.x_mem i).1, rfl⟩, (h.x_mem i).2⟩, fun i => ⟨⟨_, (h.y_mem i).1, rfl⟩, (h.y_mem i).2⟩,
    fun i => ⟨_, h.W_mem i, rfl⟩, ?_, ?_, fun G hG hlt => ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ h1
    obtain ⟨a, b, ha, hb, e⟩ := h.max_eq f hf h1
    exact ⟨fun i => ϑ (a i), fun i => ϑ (b i), fun i => ⟨_, ha i, rfl⟩, fun i => ⟨_, hb i, rfl⟩, by
      rw [e]; simp only [map_add, map_sum, map_mul]⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha, e⟩ := h.res_pb f hf
    refine ⟨fun I => ϑ (a I), fun I => ⟨_, ha I, rfl⟩, ?_⟩
    simpa only [Valuation.comap_apply, map_sub ϑ, map_sum ϑ, map_mul ϑ, map_prod ϑ, map_pow ϑ] using e
  · choose a ha e using hG
    intro I
    rw [← e I]
    refine h.res_pind a ha ?_ I
    simpa only [Valuation.comap_apply, map_sum ϑ, map_mul ϑ, map_prod ϑ, map_pow ϑ, e] using hlt
  · rintro _ ⟨f, rfl⟩
    obtain ⟨a, ⟨-, e⟩, hu⟩ := h.pb f trivial
    refine ⟨fun I => ϑ (a I), ⟨fun I => ⟨_, rfl⟩, ?_⟩, ?_⟩
    · conv_lhs => rw [e]
      simp only [map_sum ϑ, map_mul ϑ, map_prod ϑ, map_pow ϑ, sumElim_map_apply]
    · rintro a' ⟨ha', e'⟩
      choose b hb using ha'
      have := hu b ⟨fun _ => trivial, ϑ.injective (by
        rw [e']; simp only [map_sum ϑ, map_mul ϑ, map_prod ϑ, map_pow ϑ, sumElim_map_apply, hb])⟩
      funext I; rw [← hb I, this]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha, e⟩ := h.span f hf
    refine ⟨fun I => ϑ (a I), fun I => ⟨_, ha I, rfl⟩, ?_⟩
    conv_lhs => rw [e]
    simp only [pMonomial, map_sum ϑ, map_mul ϑ, map_prod ϑ, map_pow ϑ, sumElim_map_apply]

theorem image_centerLocalizationSet_comap {K Ω : Type u} [Field K] [Field Ω] (w : Valuation Ω ℝ≥0) (ϑ : K →+* Ω) (O : Set K) :
    ϑ '' centerLocalizationSet (w.comap ϑ) O = centerLocalizationSet w (ϑ '' O) := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, h1, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h1, map_div₀ ϑ a b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h1, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, h1, rfl⟩, map_div₀ ϑ a b⟩

theorem centerLocalizationSet_away_eq {g K : Type u} [Field g] [Field K] [Algebra g K] {v : Valuation K ℝ≥0} {O O' : Subalgebra g K} {h : K}
    (hO : h ∈ O) (h1 : v h = 1) (hle : O ≤ O') (hm : ∀ f, f ∈ O' ↔ ∃ n : ℕ, f * h ^ n ∈ O) :
    centerLocalizationSet v (O' : Set K) = centerLocalizationSet v (O : Set K) := by
  have hc : O' ≤ centerLocalization v O := fun f hf => by
    obtain ⟨n, hn⟩ := (hm f).1 hf
    exact ⟨_, hn, _, O.pow_mem hO n, by rw [map_pow, h1, one_pow],
      (mul_div_cancel_right₀ _ (pow_ne_zero _ (ne_zero_of_valuation_eq_one h1))).symm⟩
  exact Set.Subset.antisymm (centerLocalization_le (S := centerLocalization v O) (fun f hf hf1 => inv_mem_centerLocalization hf hf1) hc)
    (centerLocalization_le (S := centerLocalization v O') (fun f hf hf1 => inv_mem_centerLocalization hf hf1) (hle.trans (le_centerLocalization O')))

theorem hasChartAtOtherCenters : ExistsCoordinateSystemAtOtherCenters.{u} := by
  intro p _ g K _ _ _ _ _ hg O v₁ r c s x y W hO hfr ht hsp hpb
  obtain ⟨h, hhO, h1, O', hfg, hle, hm, ht', hsp'⟩ := pSpansWithinBasicOpen p g K hg v₁ _ O hO ht hsp
  have key : ∀ v : Valuation K ℝ≥0, (∀ f ∈ O, v f ≤ 1) → v h = 1 → (∀ i, v (x i) < 1) →
      ∃ (c' s' : ℕ) (y' : Fin c' → K) (W' : Fin s' → K), c' + s' = c + s ∧
        IsCoordinateSystem p v Set.univ (centerLocalizationSet v (O : Set K)) x y' W' := fun v hv hvh hx => by
    rw [← centerLocalizationSet_away_eq hhO hvh hle hm]
    refine coordinatesAtPointsOfVanishing p g K O' r c s x y W hfg (fun f => ?_) ht' hsp' hpb v (fun f hf => ?_) hx
    · obtain ⟨a, ha, b, hb, e⟩ := hfr f
      exact ⟨a, hle ha, b, hle hb, e⟩
    · obtain ⟨n, hn⟩ := (hm f).1 hf
      simpa [hvh] using hv _ hn
  refine ⟨h, hhO, h1, key, fun Ω _ w ϑ hv hh hx => ?_⟩
  obtain ⟨c', s', y', W', e, hC⟩ := key (w.comap ϑ) hv hh hx
  exact ⟨c', s', _, _, e, image_centerLocalizationSet_comap w ϑ _ ▸ isCoordinateSystem_map w ϑ hC⟩

end Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan
