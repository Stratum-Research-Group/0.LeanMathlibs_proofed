import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueAlgebraicity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial Ω} [IsAlgClosed Ω]

theorem norm_shiftedPoint_eq_of_norm_sub_le (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {u : Ω} (hu : IsGaussPointOneVar K u r)
    (hle : ∀ g : C.R, ‖shiftedPoint C hS j u g - g‖ ≤ ‖(g : Ω)‖) (g : C.R) :
    ‖shiftedPoint C hS j u g‖ = ‖(g : Ω)‖ := by
  refine le_antisymm ?_ (norm_le_norm_shiftedPoint_of_isGaussPointOneVar hS hstd hr0 hr hu g)
  have := norm_sub_le_max_norm_sub (shiftedPoint C hS j u g) (g : Ω) 0
  simp only [sub_zero] at this
  exact this.trans (max_le (hle g) le_rfl)

theorem exists_isometric_algHom_extend {Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)] Ω} (hQ : ∀ g : C.R, ‖Q g‖ = ‖(g : Ω)‖) :
    ∃ Q' : K →ₐ[k] Ω, (∀ f : C.R, Q' ⟨f, mem_field_of_mem_ring C f.2⟩ = Q f) ∧ ∀ z : K, ‖Q' z‖ = ‖(z : Ω)‖ := by
  have hinj : Function.Injective Q := (injective_iff_map_eq_zero Q).2 fun g hg => by
    have := hQ g; rw [hg, norm_zero] at this
    exact Subtype.ext (by simpa using (norm_eq_zero.1 this.symm))
  obtain ⟨Q', hQ'⟩ := exists_algHom_extend_of_injective C Q hinj
  refine ⟨Q', hQ', fun z => ?_⟩
  obtain ⟨g, h, e⟩ := exists_eq_div C z
  by_cases h0 : (h : Ω) = 0
  · have hz : z = 0 := Subtype.ext (by rw [e, h0, div_zero]; rfl)
    rw [hz, map_zero]; simp
  have hzK : z * ⟨h, mem_field_of_mem_ring C h.2⟩ = ⟨g, mem_field_of_mem_ring C g.2⟩ :=
    Subtype.ext (by change (z : Ω) * h = g; rw [e, div_mul_cancel₀ _ h0])
  have h1 := congrArg Q' hzK
  rw [map_mul, hQ', hQ'] at h1
  have hQh : Q h ≠ 0 := fun e' => h0 (by
    have := hQ h; rw [e', norm_zero] at this; exact norm_eq_zero.1 this.symm)
  have : Q' z = Q g / Q h := by rw [← h1, mul_div_cancel_right₀ _ hQh]
  rw [this, norm_div, hQ, hQ, e, norm_div]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}
  {θ : Ω} {G : Polynomial Ω} [IsAlgClosed Ω]

def residueCoordInField (C : ValuationChart (ValuationAtlases.normValuation Ω) K) (l : Fin C.s) : K := ⟨C.W l, mem_field_of_mem_ring C (C.W_mem l)⟩

theorem norm_shiftedPoint_sub_lt_norm (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω))
    (hstd : C.IsStandardEtalePresentation θ G)
    (hV : PowerNormOneUpToMonomial C) (hRs : ResidueAlgebraicOverResidueCoords C)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {u : Ω} (hu : IsGaussPointOneVar K u r)
    (hle : ∀ g : C.R, ‖shiftedPoint C hS j u g - g‖ ≤ ‖(g : Ω)‖) (f : C.R) (hf : (f : Ω) ≠ 0) :
    ‖shiftedPoint C hS j u f - f‖ < ‖(f : Ω)‖ := by
  by_contra hlt
  have heq : ‖shiftedPoint C hS j u f - f‖ = ‖(f : Ω)‖ := le_antisymm (hle f) (not_lt.1 hlt)
  set Q := shiftedPoint C hS j u with hQdef
  have hiso := norm_shiftedPoint_eq_of_norm_sub_le hS hstd hr0.le hr hu hle
  obtain ⟨Q', hQ', hiso'⟩ := exists_isometric_algHom_extend (C := C) hiso
  have hfix : ∀ i : C.CoordinateIndex, i ≠ Sum.inr (Sum.inl j) → Q' ⟨C.coord i, mem_field_of_mem_ring C (coord_mem_ring C i)⟩ = C.coord i :=
    fun i hi => by
      rw [hQ' ⟨C.coord i, coord_mem_ring C i⟩]
      have := shiftedPoint_coord (hS := hS) (j := j) (hu.1.trans_lt hr) i
      rw [this, shiftedCoord, if_neg hi, add_zero]
  have hfK : (f : Ω) ∈ K := mem_field_of_mem_ring C f.2
  have hfp : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hf
  obtain ⟨m, hm, a, γ, -, ha⟩ := hV f hfK hf
  set e : Ω := algebraMap k Ω γ * (f : Ω) ^ m * ∏ i, C.x i ^ a i with he
  have hxK : ∀ i, C.x i ∈ K := fun i => mem_field_of_mem_ring C (C.x_mem i).1
  have heK : e ∈ K := K.mul_mem (K.mul_mem (K.algebraMap_mem γ) (pow_mem hfK m))
    (prod_mem fun i _ => K.toSubfield.zpow_mem (hxK i) (a i))
  obtain ⟨d, hl, hd, hlA, hlc, hH⟩ := hRs e heK ha
  set z : Ω := Q f / f with hz
  have hQf : ‖Q f‖ = ‖(f : Ω)‖ := hiso f
  have hz1 : ‖z‖ = 1 := by rw [hz, norm_div, hQf, div_self hfp.ne']
  have hQe : Q' ⟨e, heK⟩ = e * z ^ m := by
    have e1 : (⟨e, heK⟩ : K) = algebraMap k K γ * (⟨f, hfK⟩ : K) ^ m * ∏ i, (⟨C.x i, hxK i⟩ : K) ^ a i :=
      Subtype.ext (by push_cast; rfl)
    have hx : ∀ i, Q' ⟨C.x i, hxK i⟩ = C.x i := fun i => hfix (Sum.inl i) (by simp)
    rw [e1, map_mul, map_mul, AlgHom.commutes, map_pow, map_prod]
    simp only [map_zpow₀, hx]
    rw [hQ' f, hz, he, div_pow]
    field_simp
    rw [hQdef]; ring
  have hW1 : ∀ l, ‖C.W l‖ ≤ 1 := fun l => norm_le_one_of_mem_ring C (C.W_mem l)
  have hfixA : ∀ l, ∃ h : hl l ∈ K, ‖hl l‖ ≤ 1 ∧ ‖Q' ⟨hl l, h⟩ - hl l‖ ≤ 0 := fun l =>
    exists_mem_norm_algHom_sub_le_of_mem_adjoin Q' le_rfl zero_le_one (by
      rintro _ ⟨i, rfl⟩
      refine ⟨mem_field_of_mem_ring C (C.W_mem i), hW1 i, ?_⟩
      have := hfix (Sum.inr (Sum.inr i)) (by simp)
      change Q' ⟨C.W i, _⟩ = C.W i at this
      rw [this, sub_self, norm_zero]) (hlA l)
  have hlK : ∀ l, hl l ∈ K := fun l => (hfixA l).1
  have hl1 : ∀ l, ‖hl l‖ ≤ 1 := fun l => (hfixA l).2.1
  have hlQ : ∀ l, Q' ⟨hl l, hlK l⟩ = hl l := fun l => sub_eq_zero.1 (norm_le_zero_iff.1 (hfixA l).2.2)
  have hHQ : ‖∑ l ∈ Finset.range (d + 1), hl l * (e * z ^ m) ^ l‖ < 1 := by
    have e2 : Q' (∑ l ∈ Finset.range (d + 1), (⟨hl l, hlK l⟩ : K) * (⟨e, heK⟩ : K) ^ l) =
        ∑ l ∈ Finset.range (d + 1), hl l * (e * z ^ m) ^ l := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_pow, hlQ, hQe]
    have e3 : ((∑ l ∈ Finset.range (d + 1), (⟨hl l, hlK l⟩ : K) * (⟨e, heK⟩ : K) ^ l : K) : Ω) =
        ∑ l ∈ Finset.range (d + 1), hl l * e ^ l := by push_cast; rfl
    rw [← e2, hiso', e3]
    exact hH
  obtain ⟨p, hp, hp'⟩ := isUniformLimitOfPolynomials_shiftedPoint (j := j) hS hstd hr0.le hr f (‖(f : Ω)‖ / 2) (by positivity)
  set ζ : Polynomial Ω := Polynomial.C (f : Ω)⁻¹ * p with hζ
  have hζK : CoeffsMem (K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω))) ζ :=
    (coeffsMem_C (K.inv_mem hfK)).mul fun i => mem_field_of_mem_ring C (hp i)
  have hζu : ‖ζ.eval u - z‖ ≤ 1 / 2 := by
    have h1 := hp' u hu.1.le
    have : ζ.eval u - z = -((Q f - p.eval u) / f) := by
      rw [hζ, eval_mul, eval_C, hz]; field_simp; ring
    rw [this, norm_neg, norm_div, div_le_iff₀ hfp]; linarith
  have hζ1 : ‖ζ.eval u‖ = 1 := by
    rw [← hz1]; exact norm_eq_of_norm_sub_lt_norm (by rw [hz1]; linarith)
  have hwt : ∀ i, weightedCoeff ζ r i ≤ 1 := fun i => (hu.2 ζ hζK i).trans hζ1.le
  have hex : ∃ i, 1 ≤ i ∧ weightedCoeff ζ r i = 1 := by
    by_contra hno
    push Not at hno
    have h0 : ‖ζ.coeff 0 - 1‖ ≤ 1 / 2 := by
      have h00 := hp' 0 (by simpa using hr0.le)
      simp only [shiftedPoint_zero] at h00
      change ‖(f : Ω) - p.eval 0‖ ≤ _ at h00
      have : ζ.coeff 0 - 1 = -(((f : Ω) - p.eval 0) / f) := by
        rw [hζ, coeff_C_mul, coeff_zero_eq_eval_zero]; field_simp; ring
      rw [this, norm_neg, norm_div, div_le_iff₀ hfp]; linarith
    have hlt1 : ‖(ζ - 1).eval u‖ < 1 := norm_eval_lt_one_of_weightedCoeff_lt_one hr0 (fun i => by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [weightedCoeff, pow_zero, mul_one, coeff_sub, Polynomial.coeff_one_zero]; linarith
      · rw [weightedCoeff, coeff_sub, coeff_one, if_neg (by omega), sub_zero]
        exact lt_of_le_of_ne (hwt i) (hno i hi)) hu.1
    have hz1' : ‖z - 1‖ = 1 := by
      have : z - 1 = (Q f - f) / f := by rw [hz]; field_simp
      rw [this, norm_div, heq, div_self hfp.ne']
    have : ‖(ζ - 1).eval u‖ = 1 := by
      rw [eval_sub, eval_one, ← hz1']
      exact norm_eq_of_norm_sub_lt_norm (by
        rw [hz1', show ζ.eval u - 1 - (z - 1) = ζ.eval u - z by ring]; linarith)
    linarith
  obtain ⟨i₀, hi0, htop⟩ := exists_isTopWeightIndex hwt hex
  have he1 : ‖e‖ = 1 := ha
  set Φ : Polynomial Ω := ∑ l ∈ Finset.range (d + 1),
    Polynomial.C (hl l) * (Polynomial.C e * ζ ^ m) ^ l with hΦ
  have htopΦ : IsTopWeightIndex Φ r (d * (m * i₀)) := isTopWeightIndex_sum_C_mul_pow hr0 htop hi0 he1 hm hl hd
    hl1 hlc
  have hΦK : CoeffsMem (K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω))) Φ := coeffsMem_sum _ fun l _ =>
    (coeffsMem_C (hlK l)).mul (coeffsMem_pow ((coeffsMem_C heK).mul (coeffsMem_pow hζK m)) l)
  have hΦu : 1 ≤ ‖Φ.eval u‖ := by
    have := hu.2 Φ hΦK (d * (m * i₀))
    rw [← htopΦ.2]; exact this
  have hΦeval : Φ.eval u = ∑ l ∈ Finset.range (d + 1), hl l * (e * ζ.eval u ^ m) ^ l := by
    rw [hΦ, eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_pow]
  have hdiff : ‖Φ.eval u - ∑ l ∈ Finset.range (d + 1), hl l * (e * z ^ m) ^ l‖ ≤ 1 / 2 := by
    rw [hΦeval, ← Finset.sum_sub_distrib]
    have hb1 : ‖e * ζ.eval u ^ m‖ ≤ 1 := by rw [norm_mul, norm_pow, he1, hζ1]; simp
    have hb2 : ‖e * z ^ m‖ ≤ 1 := by rw [norm_mul, norm_pow, he1, hz1]; simp
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun l _ => ?_
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hl1 l)).trans ((norm_pow_sub_pow_le hb1 hb2 l).trans ?_)
    rw [← mul_sub, norm_mul, he1, one_mul]
    exact (norm_pow_sub_pow_le hζ1.le hz1.le m).trans hζu
  have : ‖Φ.eval u‖ < 1 := by
    have := norm_sub_le_max_norm_sub (Φ.eval u) (∑ l ∈ Finset.range (d + 1), hl l * (e * z ^ m) ^ l) 0
    rw [sub_zero, sub_zero] at this
    exact this.trans_lt (max_lt (hdiff.trans_lt (by norm_num)) hHQ)
  linarith

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
