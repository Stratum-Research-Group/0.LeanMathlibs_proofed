import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialLogJacobian
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LocalUniformization.PerfectBaseField
open IntermediateField Matrix
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ValuationNorm
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsUniquePointOfCoords_of_chartCoordsSpanPBasis [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hS : ChartCoordsSpanPBasis k Ω w) : ExistsUniquePointOfCoords k Ω w := by
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  intro K C F _ _ v hv P hP T hT
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hP f).1
  set δ : ℝ≥0 := Finset.univ.sup fun i => v (T i - P (coordInRing C i)) with hδ
  have hδ1 : δ < 1 := by
    rw [hδ, Finset.sup_lt_iff (by norm_num)]
    exact fun i _ => hT i _ rfl
  have hδi : ∀ i, v (T i - P (coordInRing C i)) ≤ δ := fun i =>
    Finset.le_sup (f := fun i => v (T i - P (coordInRing C i))) (Finset.mem_univ i)
  have ex : ∃ σ : C.R →ₐ[k] F, (∀ i, σ (coordInRing C i) = T i) ∧ ∀ f, v (σ f - P f) ≤ δ := by
    letI := toNormedField v
    haveI := isUltrametricDist_toNormedField v
    haveI := completeSpace_toNormedField v hv
    haveI := charP_centerRing C (ringExpChar Ω)
    haveI := charP_field_of_charP (k := k) Ω F (ringExpChar Ω)
    haveI : CharP k (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap k Ω) _).2 inferInstance
    have hPr : ∀ f, ‖(P : C.R →+* F) f‖ ≤ 1 := fun f => by exact_mod_cast (show v (P f) ≤ 1 from hP1 f)
    obtain ⟨σ, h1, h2, h3⟩ := DualDerivations.existsPointWithCoordinates (ringExpChar Ω) C.R F (coordInRing C) (isPBasis_coordInRing hS C) (P : C.R →+* F) hPr T δ δ.2
      (by exact_mod_cast hδ1) (fun i => by exact_mod_cast (show v (T i - P (coordInRing C i)) ≤ δ from hδi i))
    have hk : DualDerivations.SpansByPMonomials (ringExpChar Ω) (Fin.elim0 : Fin 0 → k) := by
      intro c
      haveI : ExpChar k (ringExpChar Ω) := ExpChar.prime Fact.out
      obtain ⟨b, hb⟩ := surjective_frobenius k (ringExpChar Ω) c
      exact ⟨fun _ => b, by simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, ← hb, frobenius_def]⟩
    have hc : σ.comp (algebraMap k C.R) = (P : C.R →+* F).comp (algebraMap k C.R) :=
      DualDerivations.eq_of_coordinates_eq (ringExpChar Ω) hk (fun c => hPr _) (fun c => h2 _) (θ := δ) (by exact_mod_cast hδ1) (fun c => h3 _)
        (fun i => i.elim0)
    refine ⟨⟨σ, fun c => ?_⟩, h1, fun f => ?_⟩
    · exact (RingHom.congr_fun hc c).trans (P.commutes c)
    · exact_mod_cast (show ((v (σ f - P f) : ℝ≥0) : ℝ) ≤ δ from h3 f)
  obtain ⟨σ, h1, h2⟩ := ex
  refine ⟨σ, ⟨fun i f hf => ?_, δ, hδ1, h2⟩, ?_⟩
  · rw [show f = coordInRing C i from Subtype.ext hf]; exact h1 i
  · rintro Q ⟨hQ, θ, hθ, hU⟩
    have hσ1 := valuation_le_one_of_isUniformlyClose v hP1 ⟨δ, hδ1, h2⟩
    have hU' : IsUniformlyClose v C σ Q := ⟨max θ δ, max_lt hθ hδ1, fun f => by
      have e : Q f - σ f = (Q f - P f) - (σ f - P f) := by ring
      rw [e]; exact (v.map_sub _ _).trans (max_le_max (hU f) (h2 f))⟩
    ext f
    have := valuation_sub_le_of_coordInRing_sub_le v hS hσ1 hU' 0 (fun i => by rw [hQ i _ rfl, h1 i]; simp) f
    exact sub_eq_zero.1 ((Valuation.zero_iff v).1 (le_zero_iff.1 this))

theorem uniformlyClose_of_groundClose : UniformlyCloseOfGroundClose k Ω w := by
  classical
  rintro κ K C ⟨B, ⟨⟨hκB, -, S, hBS⟩, -, -⟩, hRB⟩ F _ _ v P Q hP hpt ⟨θ₀, hθ₀, hκ⟩
  have hR : C.R = centerSubalgebra w B := SetLike.coe_injective (hRB.trans (coe_centerSubalgebra (w := w) B).symm)
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hP f).1
  have hQ1 : ∀ f, v (Q f) ≤ 1 := fun f => by
    have e : Q f = P f + (Q f - P f) := by ring
    rw [e]; exact (v.map_add _ _).trans (max_le (hP1 f) (hpt f).le)
  have hSR : ∀ s ∈ S, s ∈ C.R := fun s hs => hBR (by rw [hBS]; exact Algebra.subset_adjoin (Or.inr hs))
  set θ₁ : ℝ≥0 := S.attach.sup fun s => v (Q ⟨s.1, hSR _ s.2⟩ - P ⟨s.1, hSR _ s.2⟩) with hθ₁
  have hθ₁1 : θ₁ < 1 := by
    rw [hθ₁, Finset.sup_lt_iff (by norm_num)]
    exact fun s _ => hpt _
  have mul : ∀ a b : C.R, v (Q a - P a) ≤ max θ₀ θ₁ → v (Q b - P b) ≤ max θ₀ θ₁ →
      v (Q (a * b) - P (a * b)) ≤ max θ₀ θ₁ := fun a b ha hb => by
    have e : Q (a * b) - P (a * b) = (Q a - P a) * Q b + P a * (Q b - P b) := by simp only [map_mul]; ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_mul' ha (hQ1 b)).trans (mul_one _).le
    · exact (mul_le_mul' (hP1 a) hb).trans (one_mul _).le
  have hB : ∀ g (hg : g ∈ B), v (Q ⟨g, hBR hg⟩ - P ⟨g, hBR hg⟩) ≤ max θ₀ θ₁ := by
    subst hBS
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact (hκ _ hx).trans (le_max_left _ _)
      · exact (Finset.le_sup (f := fun s : {x // x ∈ S} => v (Q ⟨s.1, hSR _ s.2⟩ - P ⟨s.1, hSR _ s.2⟩))
          (Finset.mem_attach S ⟨x, hx⟩)).trans (le_max_right _ _)
    | algebraMap c =>
      have e : (⟨algebraMap k Ω c, hBR (Subalgebra.algebraMap_mem _ c)⟩ : C.R) = algebraMap k C.R c := rfl
      rw [e, AlgHom.commutes, AlgHom.commutes]; simp
    | add x y hx hy ihx ihy =>
      have e : Q ⟨x + y, hBR (add_mem hx hy)⟩ - P ⟨x + y, hBR (add_mem hx hy)⟩ =
          (Q ⟨x, hBR hx⟩ - P ⟨x, hBR hx⟩) + (Q ⟨y, hBR hy⟩ - P ⟨y, hBR hy⟩) := by
        rw [show (⟨x + y, hBR (add_mem hx hy)⟩ : C.R) = ⟨x, hBR hx⟩ + ⟨y, hBR hy⟩ from rfl, map_add, map_add]; ring
      rw [e]; exact (v.map_add _ _).trans (max_le ihx ihy)
    | mul x y hx hy ihx ihy => exact mul ⟨x, hBR hx⟩ ⟨y, hBR hy⟩ ihx ihy
  refine ⟨max θ₀ θ₁, max_lt hθ₀ hθ₁1, fun f => ?_⟩
  have hf : (f : Ω) ∈ centerSubalgebra w B := hR ▸ f.2
  obtain ⟨g, hg, h, hh, h1, e⟩ := mem_centerSubalgebra.1 hf
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have efh : f * ⟨h, hBR hh⟩ = ⟨g, hBR hg⟩ := Subtype.ext (by
    change (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ hh0])
  have hQh : v (Q ⟨h, hBR hh⟩) = 1 := valuation_map_eq_one_of_valuation_eq_one v Q hQ1 _ h1
  have key : (Q f - P f) * Q ⟨h, hBR hh⟩ =
      (Q ⟨g, hBR hg⟩ - P ⟨g, hBR hg⟩) - P f * (Q ⟨h, hBR hh⟩ - P ⟨h, hBR hh⟩) := by
    rw [← efh, map_mul, map_mul]; ring
  have := congrArg v key
  rw [map_mul, hQh, mul_one] at this
  rw [this]
  refine (v.map_sub _ _).trans (max_le (hB g hg) ?_)
  rw [map_mul]
  exact (mul_le_mul' (hP1 f) (hB h hh)).trans (one_mul _).le

theorem isDualDerivations_apply_eq_logNormalizer_mul [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (hS : ChartCoordsSpanPBasis k Ω w) {K : IntermediateField k Ω}
    (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) {d' : C.CoordinateIndex → Derivation ℤ C.R C.R}
    (hd' : DualDerivations.IsDualDerivations (coordInRing C) d') (j : C.CoordinateIndex) (f : C.R) : d j ⟨f, C.mem_of_mem_centerRing f.2⟩ = C.logNormalizer j * (d' j f : Ω) := by
  haveI := charP_centerRing C (ringExpChar Ω)
  let ι : C.R →+* K := (Subalgebra.inclusion (show C.R ≤ K.toSubalgebra from fun f hf => C.mem_of_mem_centerRing hf)).toRingHom
  have hι : ∀ f : C.R, ((ι f : K) : Ω) = f := fun f => rfl
  change d j (ι f) = _
  refine DualDerivations.induction_of_spansByPMonomials (spansByPMonomials_coordInRing hS C) (fun f => d j (ι f) = C.logNormalizer j * (d' j f : Ω)) (by simp) (by simp) ?_ ?_ ?_ ?_ f
  · intro x y hx hy
    simp only [map_add, hx, hy, Subalgebra.coe_add]; ring
  · intro x y hx hy
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, hι, smul_eq_mul, Subalgebra.coe_add,
      Subalgebra.coe_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  · intro i
    rw [hd j i _ rfl, hd' j i]
    split_ifs with h
    · subst h; simp
    · simp
  · intro a
    rw [map_pow, Derivation.leibniz_pow, Derivation.leibniz_pow, nsmul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero,
      CharP.cast_eq_zero]
    simp

theorem existsExtendNearOfLE_of_chartCoordsSpanPBasis (p : ℕ) [Fact p.Prime] [CharP Ω p] (hS : ChartCoordsSpanPBasis k Ω w) (hM : MonomialProperties k Ω w)
    (hD : ExistsUniqueDualDerivations k Ω w) : ExistsExtendNearOfLE k Ω w := by
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  rintro K C C' hle hLE J ⟨e, d, τ, hd, hτ, hJ⟩ F _ _ v hv P Q δ hP hx hN hδ
  obtain rfl : τ = coordInField C := funext fun i => Subtype.ext (hτ i)
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hP f).1
  haveI := charP_centerRing C (ringExpChar Ω)
  haveI := charP_centerRing C' (ringExpChar Ω)
  haveI := charP_field_of_charP (k := k) Ω F (ringExpChar Ω)
  obtain ⟨d', hd'⟩ := DualDerivations.existsDualDerivations (ringExpChar Ω) C'.R (coordInRing C') (isPBasis_coordInRing hS C')
  let φ : C.R →+* C'.R := (Subalgebra.inclusion hle).toRingHom
  let A : Matrix C.CoordinateIndex C.CoordinateIndex C'.R := Matrix.of fun i j =>
    ⟨d (e j) (coordInField C i) / C.logNormalizer i, derivMatrix_entry_mem_centerRing hD C C' hle hLE.2 hd i (e j)⟩
  have hA : A.det = J := by
    apply Subtype.ext
    rw [hJ]
    exact (RingHom.map_det C'.R.val.toRingHom A)
  have hform : ∀ i, ∃ (u : C'.R) (a : Fin C'.r → ℕ), w u = 1 ∧
      φ (coordInRing C (Sum.inl i)) = u * ∏ l, coordInRing C' (Sum.inl l) ^ a l := fun i => exists_eq_mul_prod_pow_of_isMonomial hM C' _ (hLE.2 i)
  have hlog : ∀ i, nuInRing C i = 1 ∨ (nuInRing C i = coordInRing C i ∧ φ (coordInRing C i) ∈ DualDerivations.logMonomialSubmonoid (coordInRing C') (nuInRing C')) := by
    rintro (i | i)
    · refine Or.inr ⟨rfl, ?_⟩
      obtain ⟨u, a, hu, h⟩ := hform i
      rw [h]
      have hl : ∀ l, coordInRing C' (Sum.inl l) ∈ DualDerivations.logMonomialSubmonoid (coordInRing C') (nuInRing C') := fun l =>
        Submonoid.subset_closure (Or.inr ⟨Sum.inl l, rfl, rfl⟩)
      refine mul_mem (Submonoid.subset_closure (Or.inl ?_)) (prod_mem fun l _ => pow_mem (hl l) _)
      have hu0 : (u : Ω) ≠ 0 := by intro h0; rw [h0] at hu; simp at hu
      exact IsUnit.of_mul_eq_one ⟨(u : Ω)⁻¹, C'.inv_mem u.2 hu⟩ (Subtype.ext (mul_inv_cancel₀ hu0))
    · exact Or.inl rfl
  have hAe : ∀ i j, φ (nuInRing C i) * A i j = nuInRing C' (e j) * d' (e j) (φ (coordInRing C i)) := fun i j => by
    apply Subtype.ext
    have h := isDualDerivations_apply_eq_logNormalizer_mul hS C' hd hd' (e j) (φ (coordInRing C i))
    change C.logNormalizer i * (d (e j) (coordInField C i) / C.logNormalizer i) = C'.logNormalizer (e j) * _
    rw [mul_div_cancel₀ _ (logNormalizer_ne_zero C i), ← h]
    rfl
  have hne : ∀ i, P (φ (nuInRing C i)) ≠ 0 := by
    rintro (i | i)
    · obtain ⟨u, a, hu, h⟩ := hform i
      rw [show nuInRing C (Sum.inl i) = coordInRing C (Sum.inl i) from rfl, h, map_mul, map_prod]
      refine mul_ne_zero (fun h0 => ?_) (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
      · have := valuation_map_eq_one_of_valuation_eq_one v P hP1 u hu
        rw [h0] at this; simp at this
      · rw [map_pow]; exact pow_ne_zero _ (hx l _ rfl)
    · rw [show nuInRing C (Sum.inr i) = 1 from rfl, map_one, map_one]; exact one_ne_zero
  have hQ1 := valuation_le_one_of_isUniformlyClose v (P := P.comp (Subalgebra.inclusion hle)) (fun f => hP1 _) hN.1
  obtain ⟨θ, hθ, hU⟩ := hN.1
  have ex : ∃ Q' : C'.R →+* F, Q'.comp φ = (Q : C.R →+* F) ∧ (∀ f, v (Q' f - P f) * v (P J) ≤ δ) ∧
      ∀ j, v (Q' (coordInRing C' j) - P (coordInRing C' j)) * v (P J) ≤ δ * v (P (nuInRing C' j)) := by
    letI := toNormedField v
    haveI := isUltrametricDist_toNormedField v
    haveI := completeSpace_toNormedField v hv
    obtain ⟨Q', h1, -, h3, h4⟩ := DualDerivations.existsLiftInBall (ringExpChar Ω) C.R C'.R F φ (coordInRing C) (nuInRing C) (coordInRing C') (nuInRing C') e d' A
      (spansByPMonomials_coordInRing hS C) (isPBasis_coordInRing hS C') hd' hlog hAe (P : C'.R →+* F) (Q : C.R →+* F) θ δ
      (fun f => by exact_mod_cast (show v (P f) ≤ 1 from hP1 f)) (fun f => by exact_mod_cast (show v (Q f) ≤ 1 from hQ1 f))
      hne (by exact_mod_cast hθ) (fun f => by exact_mod_cast (show v (Q f - P (φ f)) ≤ θ from hU f)) δ.2
      (fun i => by
        exact_mod_cast (show v (Q (coordInRing C i) - P (φ (coordInRing C i))) ≤ δ * v (P (φ (nuInRing C i))) from hN.2 i _ _ rfl rfl))
      (by rw [hA]; exact_mod_cast (show δ < v (P J) ^ 2 from hδ))
    rw [hA] at h3 h4
    refine ⟨Q', h1, fun f => ?_, fun j => ?_⟩
    · exact_mod_cast (show ((v (Q' f - P f) : ℝ≥0) : ℝ) * (v (P J) : ℝ≥0) ≤ δ from h3 f)
    · exact_mod_cast (show ((v (Q' (coordInRing C' j) - P (coordInRing C' j)) : ℝ≥0) : ℝ) * (v (P J) : ℝ≥0) ≤
        δ * (v (P (nuInRing C' j)) : ℝ≥0) from h4 j)
  obtain ⟨Q', h1, h3, h4⟩ := ex
  have hJ0 : 0 < v (P J) := pos_iff_ne_zero.2 fun h0 => by rw [h0] at hδ; simp at hδ
  refine ⟨⟨Q', fun c => ?_⟩, fun f => RingHom.congr_fun h1 f, ⟨δ / v (P J), ?_, fun f => ?_⟩, fun i f n hf hn => ?_⟩
  · exact (RingHom.congr_fun h1 (algebraMap k C.R c)).trans (Q.commutes c)
  · rw [div_lt_one₀ hJ0]
    exact lt_of_lt_of_le hδ ((pow_le_pow_of_le_one zero_le (hP1 J) (by norm_num : 1 ≤ 2)).trans (pow_one _).le)
  · rw [le_div_iff₀ hJ0]; exact h3 f
  · rw [show f = coordInRing C' i from Subtype.ext hf, show n = nuInRing C' i from Subtype.ext hn]; exact h4 i

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
