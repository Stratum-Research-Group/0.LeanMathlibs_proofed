import Desingularization.SemistableReduction.EquivariantFamilies.ShiftOnDisc
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K}

theorem norm_extension_sub_lt_of_forall_norm_sub_lt {Q : C.R →ₐ[k] Ω} (hgood : ∀ g : C.R, (g : Ω) ≠ 0 → ‖Q g - g‖ < ‖(g : Ω)‖)
    {Q' : K →ₐ[k] Ω} (hQ' : ∀ f : C.R, Q' ⟨f, mem_of_mem_localRing C f.2⟩ = Q f) (z : K) (hz : (z : Ω) ≠ 0) :
    ‖Q' z - z‖ < ‖(z : Ω)‖ := by
  obtain ⟨g, h, e⟩ := exists_eq_div C z
  have h0 : (h : Ω) ≠ 0 := fun h0 => hz (by rw [e, h0, div_zero])
  have g0 : (g : Ω) ≠ 0 := fun g0 => hz (by rw [e, g0, zero_div])
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.2 g0
  have hhp : 0 < ‖(h : Ω)‖ := norm_pos_iff.2 h0
  have hzK : z * ⟨h, mem_of_mem_localRing C h.2⟩ = ⟨g, mem_of_mem_localRing C g.2⟩ :=
    Subtype.ext (by change (z : Ω) * h = g; rw [e, div_mul_cancel₀ _ h0])
  have h1 := congrArg Q' hzK
  rw [map_mul, hQ', hQ'] at h1
  have hQh : Q h ≠ 0 := fun e' => by
    have := hgood h h0; rw [e', zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have hQz : Q' z = Q g / Q h := by rw [← h1, mul_div_cancel_right₀ _ hQh]
  set θ := max (‖Q g - g‖ / ‖(g : Ω)‖) (‖Q h - h‖ / ‖(h : Ω)‖)
  have hθ1 : θ < 1 := max_lt ((div_lt_one hgp).2 (hgood g g0)) ((div_lt_one hhp).2 (hgood h h0))
  have hθ0 : 0 ≤ θ := le_max_of_le_left (by positivity)
  have hg' : ‖Q g - g‖ ≤ θ * ‖(g : Ω)‖ := by
    rw [← div_le_iff₀ hgp]; exact le_max_left _ _
  have hh' : ‖Q h - h‖ ≤ θ * ‖(h : Ω)‖ := by
    rw [← div_le_iff₀ hhp]; exact le_max_right _ _
  rw [hQz, e]
  refine (norm_div_sub_div_le hθ0 hθ1 h0 hg' hh').trans_lt ?_
  have : 0 < ‖(g : Ω) / h‖ := by rw [norm_div]; positivity
  nlinarith

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem norm_symm_apply_of_isometry {j' : Ω ≃ₐ[k] Ω} (hj : ∀ z, ‖j' z‖ = ‖z‖) (x : Ω) : ‖j'.symm x‖ = ‖x‖ := by
  rw [← hj (j'.symm x), AlgEquiv.apply_symm_apply]

theorem isGaussTuple_symm_of_isometry {j' : Ω ≃ₐ[k] Ω} (hj : ∀ z, ‖j' z‖ = ‖z‖) {P : K →ₐ[k] Ω}
    (hP : ∀ z : K, j' z = P z) {b : Ω} {r : ℝ≥0}
    (hG : FormalFlows.IsGaussTuple (FormalFlows.normValuation Ω) P ![b] (fun _ => r)) :
    FormalFlows.IsGaussTuple (FormalFlows.normValuation Ω) K.val ![j'.symm b] (fun _ => r) := by
  have hcomp : ((j' : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (K.val : K →+* Ω) = (P : K →+* Ω) :=
    RingHom.ext fun z => hP z
  have hg : (fun i => j' (![j'.symm b] i)) = ![b] := by
    funext i; fin_cases i; simp
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · fin_cases i
    have := hG.1 0
    simp only [Matrix.cons_val_fin_one] at this ⊢
    rw [← this]
    apply NNReal.coe_injective
    rw [coe_normValuation, coe_normValuation, norm_symm_apply_of_isometry hj]
  · have h1 := hG.2 p d
    have e1 := MvPolynomial.eval₂_comp_left ((j' : Ω →ₐ[k] Ω) : Ω →+* Ω) (K.val : K →+* Ω)
      ![j'.symm b] p
    have hg' : (((j' : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ ![j'.symm b]) = ![b] := hg
    rw [hcomp, hg'] at e1
    have e2 : FormalFlows.normValuation Ω (P (p.coeff d)) = FormalFlows.normValuation Ω (K.val (p.coeff d)) := by
      apply NNReal.coe_injective; rw [coe_normValuation, coe_normValuation, ← hP, hj]; rfl
    have e3 : FormalFlows.normValuation Ω (MvPolynomial.eval₂ (P : K →+* Ω) ![b] p) =
        FormalFlows.normValuation Ω (MvPolynomial.eval₂ (K.val : K →+* Ω) ![j'.symm b] p) := by
      apply NNReal.coe_injective; rw [coe_normValuation, coe_normValuation, ← e1]; exact hj _
    rwa [e2, e3] at h1

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

theorem existsGoodRadius : ExistsGoodRadius.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf K hValuedFunctionField hLocalMonomialization hFull C j
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ImmediateExtensions.IsTrivialOnBase k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) := fun c hc => normValuation_eq_one_iff.2 (norm_algebraMap_realHahnSeries_eq_one c hc)
  have htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (norm_algebraMap_realHahnSeries_eq_one c hc).le
  have hS := Charts.TrivialOnBase.existsUniquePointOfCoordinates_of_isTrivialOnBase hw
  have hEF := Charts.TrivialOnBase.expNegEpsMonotoneTendstoOne_of_isTrivialOnBase hw
  have hCor := Charts.TrivialOnBase.existsLiftOfNearPoint_of_isTrivialOnBase hw
  have hSTD := Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw
  obtain ⟨hind, θ, G, hstd⟩ := hSTD K C
  have hy0 : C.y j ≠ 0 := hind.ne_zero (Sum.inr (Sum.inl j))
  have htr : Algebra.trdeg k K < Cardinal.aleph0 := by
    rw [← C.dim_eq]; exact Cardinal.natCast_lt_aleph0
  have hgauss : ∀ s : ℝ, 0 < s → s < 1 → ∃ u, Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint.IsGaussPoint K u s := fun s hs _ => by
    obtain ⟨b, hb⟩ := exists_isGaussTuple_of_not_isRkFinite hinf K htr 1 (fun _ => ⟨s, hs.le⟩) (fun _ => hs)
    have e : ![b 0] = b := by funext i; fin_cases i; rfl
    rw [← e] at hb
    exact ⟨b 0, isGaussPoint_of_isGaussTuple hb⟩
  have hA := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw K hValuedFunctionField.1 hw
  have hV := exists_norm_pow_mul_monomial_eq_one hA.1 C
  have hRs := exists_residue_polynomial_norm_eval_lt_one htriv hA.2.1 C
  obtain ⟨r, hr0, hr1, hgood, hnn⟩ :=
    exists_shiftMovesLessThanNormOnDisc_not_close_at_gaussPoint (j := j) hS htriv hstd hy0 hEF hCor hSTD hLocalMonomialization hFull hgauss hV hRs
  have hK : C.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_localRing C hf
  refine ⟨⟨r, hr0.le⟩, hr0, hr1, ?_, ?_⟩
  · intro P b hP hb
    have hPn : ∀ z : K, ‖P z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := fun z => congrArg (fun x : ℝ≥0 => (x : ℝ)) (hP z)
    obtain ⟨j', hj', hjP⟩ := exists_isometric_algEquiv_extension_of_trdeg_lt K htr P hPn
    set b' := j'.symm b with hb'def
    have hb' : ‖b'‖ ≤ r := by
      rw [norm_symm_apply_of_isometry hj']; exact_mod_cast hb
    have hb1 : ‖b'‖ < 1 := hb'.trans_lt hr1
    set Q₀ := translatedPoint C hS j b'
    have hgood' : ∀ g : C.R, (g : Desingularization.AbsorbingWords.RealHahnSeries κ) ≠ 0 → ‖Q₀ g - g‖ < ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := fun g hg => hgood b' hb' g hg
    have hinj : Function.Injective Q₀ := (injective_iff_map_eq_zero Q₀).2 fun g hg0 => by
      by_contra hne
      have h1 := hgood' g fun h => hne (Subtype.ext h)
      rw [hg0, zero_sub, norm_neg] at h1
      exact lt_irrefl _ h1
    obtain ⟨Q₀', hQ₀'⟩ := exists_extension_of_injective C Q₀ hinj
    refine ⟨(j' : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q₀', ⟨fun f hf => ?_, fun i f hf => ?_⟩, fun f hf => ?_⟩
    · change ‖j' (Q₀' f) - P f‖ < 1
      rw [← hjP f, ← map_sub, hj']
      have := hQ₀' ⟨f, hf⟩
      rw [this]
      exact norm_translatedPoint_sub_lt_one hb1 _
    · change j' (Q₀' f) = P f + _
      have hfR : (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ C.R := by rw [hf]; exact coordinates_mem_localRing C i
      have := hQ₀' ⟨f, hfR⟩
      rw [this, (isTranslatedPoint_translatedPoint hb1).1 i ⟨f, hfR⟩ hf, translatedCoordinates, map_add, ← hjP f, hf]
      split_ifs <;> (try simp [b'])
    · change ‖j' (Q₀' f) - P f‖ < ‖P f‖
      rw [← hjP f, ← map_sub, hj', hj']
      exact norm_extension_sub_lt_of_forall_norm_sub_lt hgood' hQ₀' f (fun h => hf (Subtype.ext h))
  · intro P b Q hP hG hShift hNear
    have hPn : ∀ z : K, ‖P z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := fun z => congrArg (fun x : ℝ≥0 => (x : ℝ)) (hP z)
    obtain ⟨j', hj', hjP⟩ := exists_isometric_algEquiv_extension_of_trdeg_lt K htr P hPn
    set b' := j'.symm b with hb'def
    have hu : Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint.IsGaussPoint K b' r := isGaussPoint_of_isGaussTuple (isGaussTuple_symm_of_isometry hj' hjP hG)
    have hb1 : ‖b'‖ < 1 := by rw [hu.1]; exact hr1
    let Q₁ : C.R →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := ((j'.symm : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp
      (Q.comp (Subalgebra.inclusion hK))
    have hsymm : ∀ f : C.R, j'.symm (P ⟨f, mem_of_mem_localRing C f.2⟩) = f := fun f => by
      rw [← hjP, AlgEquiv.symm_apply_apply]
    have hQ₁ : IsTranslatedPoint C j b' Q₁ := by
      refine ⟨fun i f hf => ?_, fun f => ?_⟩
      · change j'.symm (Q ⟨f, mem_of_mem_localRing C f.2⟩) = translatedCoordinates C j b' i
        rw [hShift.2 i ⟨f, mem_of_mem_localRing C f.2⟩ hf, map_add, hsymm, translatedCoordinates, hf]
        split_ifs <;> (try simp [b'])
      · change ‖j'.symm (Q ⟨f, mem_of_mem_localRing C f.2⟩) - f‖ < 1
        have e : ‖j'.symm (Q ⟨f, mem_of_mem_localRing C f.2⟩) - f‖ = ‖Q ⟨f, mem_of_mem_localRing C f.2⟩ - P ⟨f, mem_of_mem_localRing C f.2⟩‖ := by
          rw [← norm_symm_apply_of_isometry hj' (Q ⟨f, mem_of_mem_localRing C f.2⟩ - P ⟨f, mem_of_mem_localRing C f.2⟩), map_sub, hsymm f]
        rw [e]
        exact hShift.1 ⟨f, mem_of_mem_localRing C f.2⟩ f.2
    have hQ₁eq := eq_translatedPoint_of_isTranslatedPoint (hS := hS) hb1 hQ₁
    obtain ⟨θ₀, hθ₀, hθb⟩ := hNear
    refine hnn b' hu θ₀ hθ₀ fun n => ?_
    rw [← hQ₁eq]
    change ‖j'.symm (Q ⟨n, mem_of_mem_localRing C n.2⟩) - n‖ ≤ θ₀ * ‖(n : Desingularization.AbsorbingWords.RealHahnSeries κ)‖
    have e : ‖j'.symm (Q ⟨n, mem_of_mem_localRing C n.2⟩) - n‖ = ‖Q ⟨n, mem_of_mem_localRing C n.2⟩ - P ⟨n, mem_of_mem_localRing C n.2⟩‖ := by
      rw [← norm_symm_apply_of_isometry hj' (Q ⟨n, mem_of_mem_localRing C n.2⟩ - P ⟨n, mem_of_mem_localRing C n.2⟩), map_sub, hsymm n]
    rw [e, ← hPn ⟨n, mem_of_mem_localRing C n.2⟩]
    exact hθb _

end Desingularization.SemistableReduction.EquivariantActions
