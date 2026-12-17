import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.SpansUpToUnits
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.RadicalLocalization
universe u

section

open AddMonoidAlgebra

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ} {A : Type u} [CommRing A] [Algebra A K]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Sj : Ideal A) : Ideal W :=
  (Ideal.span {x : W | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (algebraMap A K a)}).radical

end

section

section

variable {B L : Type u} [CommRing B] [Field L] [Algebra B L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.isIntegral_of_mem {T : Subalgebra B L} {x : L} (hx : x ∈ T) : IsIntegral T x :=
  show IsIntegral T (algebraMap T L ⟨x, hx⟩) from isIntegral_algebraMap

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.localization_eq_of_integrally_closed (Xp : Subalgebra B L) (hXp : ∀ x : L, IsIntegral Xp x → x ∈ Xp) {g : L} (hg : g ∈ Xp)
    (hg0 : g ≠ 0) {r : ℕ} (ta ts : Fin r → L) (hts : ∀ D, ts D * ta D = 1)
    (htsm : ∀ D, ts D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp g) :
    ∃ F ∈ Xp, F ≠ 0 ∧ {y : L | IsIntegral (Algebra.adjoin B ((_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp g : Set L) ∪ Set.range ta ∪
      Set.range ts)) y} = (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F : Set L) := by
  classical
  have hb : ∀ D, ∃ b ∈ Xp, ∃ n : ℕ, ts D = b * g⁻¹ ^ n := fun D => (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hg hg0).1 (htsm D)
  choose b hbX n hbn using hb
  have hts0 : ∀ D, ts D ≠ 0 := fun D h => by
    have := hts D; rw [h, zero_mul] at this; exact zero_ne_one this
  have hb0 : ∀ D, b D ≠ 0 := fun D h => hts0 D (by rw [hbn D, h, zero_mul])
  have hta : ∀ D, ta D = (ts D)⁻¹ := fun D => eq_inv_of_mul_eq_one_right (hts D)
  have hP0 : (∏ D, b D) ≠ 0 := Finset.prod_ne_zero_iff.2 fun D _ => hb0 D
  set F := g * ∏ D, b D with hFdef
  have hF0 : F ≠ 0 := mul_ne_zero hg0 hP0
  have hFX : F ∈ Xp := Xp.mul_mem hg (Xp.prod_mem fun D _ => hbX D)
  set Adj := Algebra.adjoin B ((_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp g : Set L) ∪ Set.range ta ∪ Set.range ts) with hAdj
  have hgi : g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F := by
    have e : g⁻¹ = (∏ D, b D) * F⁻¹ := by
      rw [hFdef]; field_simp
    rw [e]; exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv Xp F (Xp.prod_mem fun D _ => hbX D)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv Xp F)
  have hbinv : ∀ D, (b D)⁻¹ = F⁻¹ * (g * ∏ D' ∈ Finset.univ.erase D, b D') := fun D => by
    have e := Finset.mul_prod_erase Finset.univ b (Finset.mem_univ D)
    have hP' : (∏ D' ∈ Finset.univ.erase D, b D') ≠ 0 := Finset.prod_ne_zero_iff.2 fun D' _ => hb0 D'
    have hbD := hb0 D
    rw [hFdef, ← e]; field_simp
  have hle : Adj ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F := by
    refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv Xp F) hgi
    · rintro _ ⟨D, rfl⟩
      rw [hta D, hbn D, mul_inv, inv_pow, inv_inv, hbinv D]
      refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv Xp F) ?_) ?_
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv Xp F (Xp.mul_mem hg (Xp.prod_mem fun D' _ => hbX D'))
      · exact Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv Xp F hg) _
    · rintro _ ⟨D, rfl⟩
      rw [hbn D]; exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv Xp F (hbX D)) (Subalgebra.pow_mem _ hgi _)
  have hge : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F ≤ Adj := by
    have hXA : Xp ≤ Adj := fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv Xp g hx)))
    have hgA : g⁻¹ ∈ Adj := Algebra.subset_adjoin (Or.inl (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv Xp g)))
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le hXA ?_
    have e : F⁻¹ = g⁻¹ * ∏ D, (ta D * g⁻¹ ^ n D) := by
      rw [hFdef, mul_inv, ← Finset.prod_inv_distrib]
      congr 1
      refine Finset.prod_congr rfl fun D _ => ?_
      rw [hta D, hbn D, mul_inv, inv_pow, inv_inv]
      field_simp
    rw [e]
    refine Subalgebra.mul_mem _ hgA (Subalgebra.prod_mem _ fun D _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hgA _))
    exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩))
  refine ⟨F, hFX, hF0, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hXp hFX hF0 y (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall Adj (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F)
      (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.isIntegral_of_mem (hle hx)) hy)
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.isIntegral_of_mem (hge hy)

end

section

variable {A L : Type u} [CommRing A] [Field L] [Algebra A L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.exists_pow_mul_mem_of_mem_map_localization (Xp : Subalgebra A L) {F : L} (hF : F ∈ Xp) (hF0 : F ≠ 0) (Sj : Ideal A)
    (v : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F)
    (hv : v ∈ Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F))) :
    ∃ E : ℕ, ∃ x ∈ Sj.map (algebraMap A Xp), F ^ E * (v : L) = (x : L) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨0, algebraMap A Xp a, Ideal.mem_map_of_mem _ ha, by rw [pow_zero, one_mul]; rfl⟩
  | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨E1, x1, hx1, e1⟩ := hx
    obtain ⟨E2, x2, hx2, e2⟩ := hy
    refine ⟨E1 + E2, ⟨F, hF⟩ ^ E2 * x1 + ⟨F, hF⟩ ^ E1 * x2,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx1) (Ideal.mul_mem_left _ _ hx2), ?_⟩
    push_cast
    rw [← e1, ← e2, pow_add]; ring
  | smul c x _ hx =>
    obtain ⟨E, x1, hx1, e1⟩ := hx
    obtain ⟨y, hy, n, hyn⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hF hF0).1 c.2
    refine ⟨E + n, ⟨y, hy⟩ * x1, Ideal.mul_mem_left _ _ hx1, ?_⟩
    push_cast
    rw [smul_eq_mul, Subalgebra.coe_mul, hyn, ← e1, pow_add, inv_pow]
    field_simp

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.snc_radical_of_localization (Xp : Subalgebra A L) {F : L} (hF : F ∈ Xp) (hF0 : F ≠ 0) (Sj : Ideal A)
    (hSnc : ∀ (P' : Ideal Xp) [P'.IsPrime], Sj.map (algebraMap A Xp) ≤ P' →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime P') (Sj.map (algebraMap A (Localization.AtPrime P')))
        (Fin.elim0 : Fin 0 → Ideal (Localization.AtPrime P')))
    (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F)) [hP : P.IsPrime] :
    ∃ y ∈ (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F))).radical,
      ∀ q ∈ (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F))).radical,
      ∃ s : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F, s ∉ P ∧ s * q ∈ Ideal.span {y} := by
  classical
  let ιT : Xp →ₐ[A] _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F := Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv Xp F)
  set P' : Ideal Xp := P.comap ιT with hP'def
  have : P'.IsPrime := Ideal.comap_isPrime _ _
  have hmapT : (Sj.map (algebraMap A Xp)).map ιT = Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F)) := by
    have hc : (ιT : Xp →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F).comp (algebraMap A Xp) =
        algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F) := ιT.comp_algebraMap
    rw [show Ideal.map ιT (Ideal.map (algebraMap A Xp) Sj) =
      Ideal.map (ιT : Xp →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F) (Ideal.map (algebraMap A Xp) Sj) from rfl,
      Ideal.map_map, hc]
  let Fi : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F := ⟨F⁻¹, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv Xp F⟩
  have hFT : ιT ⟨F, hF⟩ * Fi = 1 := Subtype.ext (by
    show F * F⁻¹ = 1; exact mul_inv_cancel₀ hF0)
  have hFP : (⟨F, hF⟩ : Xp) ∉ P' := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 (hFT ▸ P.mul_mem_right _ h))
  by_cases hle : Sj.map (algebraMap A Xp) ≤ P'
  · obtain ⟨hN, m, z, hz, hdim, S0, σ, hrad, -, -⟩ := hSnc P' hle
    obtain ⟨y, hy⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.exists_lift_up_to_units (P := P') z
    have hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P' y :=
      ⟨by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_range_eq_of_associated hy]; exact hz, hdim⟩
    have : IsRegularLocalRing (Localization.AtPrime P') := by
      refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
      rw [← hz, hdim]
      have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := Localization.AtPrime P') (Set.finite_range z)
      have h2 : (Set.range z).ncard ≤ m := by
        rw [← Set.image_univ]
        refine (Set.ncard_image_le Set.finite_univ).trans ?_
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact_mod_cast h1.trans h2
    set y0 : Xp := ∏ j ∈ S0, y j with hy0
    have hrad' : (Sj.map (algebraMap A (Localization.AtPrime P'))).radical =
        Ideal.span {algebraMap Xp (Localization.AtPrime P') y0} := by
      rw [hrad, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.span_prod_eq_of_associated hy S0, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.radical_span_prod_parameters hrsp S0, hy0,
        map_prod]
    have hmapL : Sj.map (algebraMap A (Localization.AtPrime P')) =
        (Sj.map (algebraMap A Xp)).map (algebraMap Xp (Localization.AtPrime P')) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    have hy0r : algebraMap Xp (Localization.AtPrime P') y0 ∈ (Sj.map (algebraMap A (Localization.AtPrime P'))).radical := by
      rw [hrad']; exact Ideal.mem_span_singleton_self _
    obtain ⟨n, hn⟩ := hy0r
    rw [hmapL, ← map_pow, IsLocalization.mem_map_algebraMap_iff P'.primeCompl] at hn
    obtain ⟨⟨⟨x, hx⟩, ⟨s, hs⟩⟩, hxs⟩ := hn
    simp only at hxs
    rw [← map_mul, IsLocalization.eq_iff_exists P'.primeCompl] at hxs
    obtain ⟨⟨c, hc⟩, hcx⟩ := hxs
    simp only at hcx
    set t : Xp := c * s with ht
    have htP : t ∉ P' := P'.primeCompl.mul_mem hc hs
    have hty : t * y0 ^ n ∈ Sj.map (algebraMap A Xp) := by
      have : t * y0 ^ n = c * x := by rw [ht, ← hcx]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hx
    set Y : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F := ιT (t * y0) with hY
    have hYr : Y ∈ (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F))).radical := by
      refine ⟨n + 1, ?_⟩
      rw [hY, ← map_pow, ← hmapT]
      refine Ideal.mem_map_of_mem _ ?_
      have : (t * y0) ^ (n + 1) = (t ^ n * y0) * (t * y0 ^ n) := by ring
      rw [this]; exact Ideal.mul_mem_left _ _ hty
    refine ⟨Y, hYr, fun q hq => ?_⟩
    obtain ⟨kq, hkq⟩ := hq
    obtain ⟨x0, hx0, e, hx0e⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hF hF0).1 q.2
    have hq_eq : q = ιT ⟨x0, hx0⟩ * Fi ^ e := Subtype.ext (by
      show (q : L) = x0 * (F⁻¹) ^ e
      rw [hx0e])
    have hxT : ιT (⟨x0, hx0⟩ ^ kq) ∈ Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F)) := by
      have : ιT (⟨x0, hx0⟩ ^ kq) = q ^ kq * ιT (⟨F, hF⟩ ^ (e * kq)) := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_inclusion, SubmonoidClass.coe_pow, ιT, hx0e]
        rw [mul_pow, ← pow_mul, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hF0), mul_one]
      rw [this]; exact Ideal.mul_mem_right _ _ hkq
    obtain ⟨E, x1, hx1, hE⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.exists_pow_mul_mem_of_mem_map_localization Xp hF hF0 Sj _ hxT
    have hE' : (⟨F, hF⟩ : Xp) ^ E * ⟨x0, hx0⟩ ^ kq = x1 := Subtype.ext (by
      push_cast; rw [← hE]; rfl)
    have hxL : algebraMap Xp (Localization.AtPrime P') ⟨x0, hx0⟩ ∈
        (Sj.map (algebraMap A (Localization.AtPrime P'))).radical := by
      refine ⟨kq, ?_⟩
      have hu : IsUnit (algebraMap Xp (Localization.AtPrime P') (⟨F, hF⟩ ^ E)) :=
        IsLocalization.map_units (Localization.AtPrime P') (⟨_, P'.primeCompl.pow_mem hFP E⟩ : P'.primeCompl)
      have hmem : algebraMap Xp (Localization.AtPrime P') (⟨F, hF⟩ ^ E) *
          algebraMap Xp (Localization.AtPrime P') ⟨x0, hx0⟩ ^ kq ∈ Sj.map (algebraMap A (Localization.AtPrime P')) := by
        rw [← map_pow, ← map_mul, hE', hmapL]; exact Ideal.mem_map_of_mem _ hx1
      obtain ⟨u, hu'⟩ := hu
      have := Ideal.mul_mem_left _ (↑u⁻¹ : Localization.AtPrime P') hmem
      rwa [← mul_assoc, ← hu', Units.inv_mul, one_mul] at this
    rw [hrad'] at hxL
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hxL
    obtain ⟨⟨a, ⟨s', hs'⟩⟩, rfl⟩ := IsLocalization.mk'_surjective P'.primeCompl w
    set x0' : Xp := ⟨x0, hx0⟩ with hx0'
    have h2 : algebraMap Xp (Localization.AtPrime P') (a * y0) = algebraMap Xp (Localization.AtPrime P') (x0' * s') := by
      calc algebraMap Xp (Localization.AtPrime P') (a * y0)
          = (IsLocalization.mk' (Localization.AtPrime P') a (⟨s', hs'⟩ : P'.primeCompl) *
              algebraMap Xp (Localization.AtPrime P') s') * algebraMap Xp (Localization.AtPrime P') y0 := by
            rw [IsLocalization.mk'_spec, map_mul]
        _ = (IsLocalization.mk' (Localization.AtPrime P') a (⟨s', hs'⟩ : P'.primeCompl) *
              algebraMap Xp (Localization.AtPrime P') y0) * algebraMap Xp (Localization.AtPrime P') s' := by ring
        _ = algebraMap Xp (Localization.AtPrime P') (x0' * s') := by rw [hw, map_mul]
    obtain ⟨⟨c', hc'⟩, hc'e⟩ := (IsLocalization.eq_iff_exists P'.primeCompl (Localization.AtPrime P')).1 h2
    simp only at hc'e
    refine ⟨ιT (c' * s' * t), fun h => (P'.primeCompl.mul_mem (P'.primeCompl.mul_mem hc' hs') htP) h, ?_⟩
    rw [hq_eq, Ideal.mem_span_singleton']
    refine ⟨ιT (c' * a) * Fi ^ e, ?_⟩
    have key : c' * s' * t * x0' = (t * y0) * (c' * a) := by linear_combination (-t) * hc'e
    calc ιT (c' * a) * Fi ^ e * Y = ιT ((t * y0) * (c' * a)) * Fi ^ e := by rw [hY, map_mul (ιT) (t * y0)]; ring
      _ = ιT (c' * s' * t * x0') * Fi ^ e := by rw [key]
      _ = ιT (c' * s' * t) * (ιT x0' * Fi ^ e) := by rw [map_mul]; ring
  · obtain ⟨a, ha, haP⟩ : ∃ a ∈ Sj, algebraMap A Xp a ∉ P' := by
      by_contra h
      push Not at h
      exact hle (Ideal.map_le_iff_le_comap.2 fun a ha => h a ha)
    refine ⟨algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F) a, Ideal.le_radical (Ideal.mem_map_of_mem _ ha), fun q _ =>
      ⟨algebraMap A (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F) a, ?_, ?_⟩⟩
    · intro h
      exact haP (show ιT (algebraMap A Xp a) ∈ P by rwa [AlgHom.commutes])
    · rw [mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end

end

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.radical_localization (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (Sj : Ideal A) (hSnc : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces Sj C)
    (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hPL : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C W τ) (hAW : ∀ a : A, single 0 (algebraMap A (FractionRing A) a) ∈ W) :
    ∀ (P : Ideal W) [P.IsPrime], ∃ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical W Sj, ∀ q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical W Sj, ∃ s : W, s ∉ P ∧ s * q ∈ Ideal.span {y} := by
  classical
  intro P hP
  obtain ⟨i, l, l', g, hg, hgm, hW, ht⟩ := hPL
  set Xp := C.thirdChartAlgebra i l l' with hXpdef
  have hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul
  have hXp : ∀ x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r, IsIntegral Xp x → x ∈ Xp := fun x hx => by
    have h1 : ∀ y ∈ Xp, IsIntegral (Algebra.adjoin A ((C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        (fun n => n * Ring.inverse (C.jetGenerator i l l')) '' Set.range (C.jetGenerator i l))) y := fun y hy => hy
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall Xp _ h1 hx
  have hg0 : g ≠ 0 := by
    obtain ⟨n, c, hc, rfl⟩ := hg
    intro h
    exact hc (by
      have := hinj (h.trans (map_zero _).symm)
      simpa using congrArg (fun f => f.coeff n) this)
  have hts : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) = 1 := fun D => by
    rw [← map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, single_mul_single, neg_add_cancel, inv_mul_cancel₀ (hτ D)]; exact map_one _
  obtain ⟨F, hFX, hF0, hYF⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.localization_eq_of_integrally_closed Xp hXp hgm hg0 (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)))
    (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹)) hts ht
  have hWF : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) := by
    rw [hW, ← hYF]; rfl
  set T := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Xp F
  have hmemT : ∀ w : W, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ T := fun w => by
    have : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := ⟨w, w.2, rfl⟩
    rw [hWF] at this; exact this
  let φ : W →+* T := ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r).comp (algebraMap W (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))).codRestrict T.toSubsemiring hmemT
  have hφinj : Function.Injective φ := fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))
  have hφsurj : Function.Surjective φ := fun t => by
    have : (t : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (W : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by rw [hWF]; exact t.2
    obtain ⟨w, hw, hwt⟩ := this
    exact ⟨⟨w, hw⟩, Subtype.ext hwt⟩
  let e : W ≃+* T := RingEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  have he : ∀ w : W, ((e w : T) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r w := fun _ => rfl
  have heA : ∀ a : A, e ⟨_, hAW a⟩ = algebraMap A T a := fun a => Subtype.ext (by
    rw [he]; show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 (algebraMap A (FractionRing A) a)) = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant, IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)]; rfl)
  have hI : (Ideal.span {x : W | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 (algebraMap A _ a)}).map e =
      Sj.map (algebraMap A T) := by
    rw [Ideal.map_span, Ideal.map]
    congr 1
    ext t
    constructor
    · rintro ⟨x, ⟨a, ha, hxa⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      rw [← heA]; congr 1; exact Subtype.ext hxa.symm
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨_, hAW a⟩, ⟨a, ha, rfl⟩, heA a⟩
  have hrad : ∀ x : W, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical W Sj ↔ e x ∈ (Sj.map (algebraMap A T)).radical := fun x => by
    rw [← hI]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← map_pow]; exact Ideal.mem_map_of_mem e hn⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← Ideal.comap_symm, Ideal.mem_comap, ← map_pow, RingEquiv.symm_apply_apply] at hn
      exact hn
  have hP' : (P.comap e.symm).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨y, hy, hq⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.snc_radical_of_localization Xp hFX hF0 Sj (fun P' _ hle => hSnc i l l' P' hle) (P.comap e.symm)
  refine ⟨e.symm y, (hrad _).2 (by rwa [RingEquiv.apply_symm_apply]), fun q hqW => ?_⟩
  obtain ⟨s, hs, hsq⟩ := hq (e q) ((hrad q).1 hqW)
  refine ⟨e.symm s, fun h => hs (Ideal.mem_comap.2 h), ?_⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hsq
  exact Ideal.mem_span_singleton'.2 ⟨e.symm a, by rw [← map_mul, ha, map_mul, RingEquiv.symm_apply_apply]⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.RadicalLocalization
