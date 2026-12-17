import Foliation.Curves.GlobalStep.BoundaryValuationSpaceCompact
import Foliation.Curves.GlobalStep.KakutaniStoneRational

namespace Foliation.Curves.GlobalStep.FrameOfVariety
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

section frame
variable {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β)
include hW hβ

theorem isFrameSupportedIdeal_oneIdeal : IsFrameSupportedIdeal W β oneIdeal :=
  ⟨((ChartProperties.idealSheafAxioms k).ops hβ hβ).2.2.2.2, fun R hR f hf =>
    ⟨isCoherentIdeal_subset hW hβ hR hf, 1, by rw [pow_one]; exact Submodule.subset_span (isCoherentIdeal_subset hW hβ hR hf)⟩⟩

omit hβ in
theorem isFrameSupportedIdeal_mulIdeal {I J : IdealSheaf k K} (hI : IsFrameSupportedIdeal W β I) (hJ : IsFrameSupportedIdeal W β J) : IsFrameSupportedIdeal W β (mulIdeal I J) :=
  ⟨((ChartProperties.idealSheafAxioms k).ops hI.1 hJ.1).1, ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hW) hI.1 hJ.1 hI.2).1 hJ.2⟩

omit hβ in
theorem isFrameSupportedIdeal_addIdeal {I J : IdealSheaf k K} (hI : IsFrameSupportedIdeal W β I) (hJ : IsFrameSupportedIdeal W β J) : IsFrameSupportedIdeal W β (addIdeal I J) :=
  ⟨((ChartProperties.idealSheafAxioms k).ops hI.1 hJ.1).2.1, ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hW) hI.1 hJ.1 hI.2).2.1⟩

omit hβ in
theorem isFrameSupportedIdeal_powIdeal {I : IdealSheaf k K} (hI : IsFrameSupportedIdeal W β I) (n : ℕ) : IsFrameSupportedIdeal W β (powIdeal I n) :=
  ⟨((ChartProperties.idealSheafAxioms k).ops hI.1 hI.1).2.2.1 n, ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hW) hI.1 hI.1 hI.2).2.2.2.1 n⟩

theorem negLogIdealNorm_mulIdeal {I J : IdealSheaf k K} (hI : IsFrameSupportedIdeal W β I) (hJ : IsFrameSupportedIdeal W β J) (w : AnalyticFrameLocus W β) :
    negLogIdealNorm W (mulIdeal I J) w.pt = negLogIdealNorm W I w.pt + negLogIdealNorm W J w.pt := by
  unfold negLogIdealNorm
  rw [((ChartProperties.valuationPointAxioms k).norm_ops hW hI.1 hJ.1 (exists_centre_on_model hW hβ (isModel_ofVariety_self hW hβ) w)).1,
    Real.log_mul (inorm_pos_of_isFrameSupportedIdeal hW hβ hI w).ne' (inorm_pos_of_isFrameSupportedIdeal hW hβ hJ w).ne']
  ring

theorem negLogIdealNorm_powIdeal {I : IdealSheaf k K} (hI : IsFrameSupportedIdeal W β I) (n : ℕ) (w : AnalyticFrameLocus W β) :
    negLogIdealNorm W (powIdeal I n) w.pt = n * negLogIdealNorm W I w.pt := by
  unfold negLogIdealNorm
  rw [((ChartProperties.valuationPointAxioms k).norm_ops hW hI.1 hI.1 (exists_centre_on_model hW hβ (isModel_ofVariety_self hW hβ) w)).2.2.1 n, Real.log_pow]
  ring

theorem negLogIdealNorm_addIdeal {I J : IdealSheaf k K} (hI : IsFrameSupportedIdeal W β I) (hJ : IsFrameSupportedIdeal W β J) (w : AnalyticFrameLocus W β) :
    negLogIdealNorm W (addIdeal I J) w.pt = min (negLogIdealNorm W I w.pt) (negLogIdealNorm W J w.pt) := by
  unfold negLogIdealNorm
  rw [((ChartProperties.valuationPointAxioms k).norm_ops hW hI.1 hJ.1 (exists_centre_on_model hW hβ (isModel_ofVariety_self hW hβ) w)).2.1]
  rcases le_total (idealNorm W I w.pt) (idealNorm W J w.pt) with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg (Real.log_le_log (inorm_pos_of_isFrameSupportedIdeal hW hβ hI w) h))]
  · rw [max_eq_left h, min_eq_left (neg_le_neg (Real.log_le_log (inorm_pos_of_isFrameSupportedIdeal hW hβ hJ w) h))]

theorem negLogIdealNorm_oneIdeal (w : AnalyticFrameLocus W β) : negLogIdealNorm W oneIdeal w.pt = 0 := by
  obtain ⟨R0, hR0, hc0⟩ := exists_centre_on_model hW hβ (isModel_ofVariety_self hW hβ) w
  have h1 := FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ
  have := ((ChartProperties.valuationPointAxioms k).norm_ops hW h1.1 h1.1 ⟨R0, hR0, hc0⟩).2.2.2.2.2.2 R0 hR0 hc0
  unfold negLogIdealNorm
  rw [this.2 R0.one_mem, Real.log_one, neg_zero]

theorem mem_rationalIdealFunctions_iff (ψ : AnalyticFrameLocus W β → ℝ) : ψ ∈ rationalIdealFunctions W β ↔ ∃ p : IdealQuotientPresentation k K, p.IsFrameSupported W β ∧ ψ = p.toFun W β := by
  constructor
  · intro h
    unfold rationalIdealFunctions at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨J, hJ, rfl⟩ := hx
      refine ⟨⟨J, oneIdeal, 1⟩, ⟨hJ, FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ, one_pos⟩, ?_⟩
      funext w
      simp only [IdealQuotientPresentation.toFun, negLogIdealNormOnLocus, negLogIdealNorm_oneIdeal hW hβ w]; simp
    | zero =>
      refine ⟨⟨β, β, 1⟩, ⟨FrameOfVariety.isFrameSupportedIdeal_self hW hβ, FrameOfVariety.isFrameSupportedIdeal_self hW hβ, one_pos⟩, ?_⟩
      funext w; simp [IdealQuotientPresentation.toFun]
    | add x y _ _ hx hy =>
      obtain ⟨p, ⟨h1, h2, hN⟩, rfl⟩ := hx
      obtain ⟨p', ⟨h1', h2', hN'⟩, rfl⟩ := hy
      refine ⟨⟨mulIdeal (powIdeal p.J₁ p'.N) (powIdeal p'.J₁ p.N), mulIdeal (powIdeal p.J₂ p'.N) (powIdeal p'.J₂ p.N), p.N * p'.N⟩,
        ⟨isFrameSupportedIdeal_mulIdeal hW (isFrameSupportedIdeal_powIdeal hW h1 _) (isFrameSupportedIdeal_powIdeal hW h1' _), isFrameSupportedIdeal_mulIdeal hW (isFrameSupportedIdeal_powIdeal hW h2 _) (isFrameSupportedIdeal_powIdeal hW h2' _),
          Nat.mul_pos hN hN'⟩, ?_⟩
      funext w
      have hNr : (p.N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hNr' : (p'.N : ℝ) ≠ 0 := by exact_mod_cast hN'.ne'
      simp only [IdealQuotientPresentation.toFun, Pi.add_apply]
      rw [negLogIdealNorm_mulIdeal hW hβ (isFrameSupportedIdeal_powIdeal hW h1 _) (isFrameSupportedIdeal_powIdeal hW h1' _), negLogIdealNorm_mulIdeal hW hβ (isFrameSupportedIdeal_powIdeal hW h2 _) (isFrameSupportedIdeal_powIdeal hW h2' _),
        negLogIdealNorm_powIdeal hW hβ h1, negLogIdealNorm_powIdeal hW hβ h1', negLogIdealNorm_powIdeal hW hβ h2, negLogIdealNorm_powIdeal hW hβ h2']
      push_cast
      field_simp
      ring
    | smul q x _ hx =>
      obtain ⟨p, ⟨h1, h2, hN⟩, rfl⟩ := hx
      have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      have hNr : (p.N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hq : (q : ℝ) = q.num / q.den := Rat.cast_def q
      rcases le_total 0 q.num with hn | hn
      · refine ⟨⟨powIdeal p.J₁ q.num.toNat, powIdeal p.J₂ q.num.toNat, p.N * q.den⟩,
          ⟨isFrameSupportedIdeal_powIdeal hW h1 _, isFrameSupportedIdeal_powIdeal hW h2 _, Nat.mul_pos hN q.den_pos⟩, ?_⟩
        funext w
        have hcast : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
        simp only [IdealQuotientPresentation.toFun, Pi.smul_apply, Rat.smul_def]
        rw [negLogIdealNorm_powIdeal hW hβ h1, negLogIdealNorm_powIdeal hW hβ h2, hcast, hq]
        push_cast
        field_simp
      · refine ⟨⟨powIdeal p.J₂ (-q.num).toNat, powIdeal p.J₁ (-q.num).toNat, p.N * q.den⟩,
          ⟨isFrameSupportedIdeal_powIdeal hW h2 _, isFrameSupportedIdeal_powIdeal hW h1 _, Nat.mul_pos hN q.den_pos⟩, ?_⟩
        funext w
        have hcast : (((-q.num).toNat : ℕ) : ℝ) = -(q.num : ℝ) := by
          have : (((-q.num).toNat : ℕ) : ℤ) = -q.num := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        simp only [IdealQuotientPresentation.toFun, Pi.smul_apply, Rat.smul_def]
        rw [negLogIdealNorm_powIdeal hW hβ h1, negLogIdealNorm_powIdeal hW hβ h2, hcast, hq]
        push_cast
        field_simp; ring
  · rintro ⟨p, ⟨h1, h2, hN⟩, rfl⟩
    have : p.toFun W β = ((1 / p.N : ℚ)) • negLogIdealNormOnLocus W β W p.J₁ - ((1 / p.N : ℚ)) • negLogIdealNormOnLocus W β W p.J₂ := by
      funext w
      simp only [IdealQuotientPresentation.toFun, Pi.sub_apply, Pi.smul_apply, negLogIdealNormOnLocus, Rat.smul_def]
      push_cast
      ring
    rw [this]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2, rfl⟩))

theorem minPair_isFrameSupported_fn {p p' : IdealQuotientPresentation k K} (hp : p.IsFrameSupported W β) (hp' : p'.IsFrameSupported W β) (hN : p.N = p'.N) :
    (IdealQuotientPresentation.minPair p p').IsFrameSupported W β ∧ (IdealQuotientPresentation.minPair p p').toFun W β = fun w => min (p.toFun W β w) (p'.toFun W β w) := by
  obtain ⟨h1, h2, hN0⟩ := hp
  obtain ⟨h1', h2', -⟩ := hp'
  refine ⟨⟨isFrameSupportedIdeal_addIdeal hW (isFrameSupportedIdeal_mulIdeal hW h1 h2') (isFrameSupportedIdeal_mulIdeal hW h2 h1'), isFrameSupportedIdeal_mulIdeal hW h2 h2', hN0⟩, ?_⟩
  funext w
  simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.minPair]
  rw [negLogIdealNorm_addIdeal hW hβ (isFrameSupportedIdeal_mulIdeal hW h1 h2') (isFrameSupportedIdeal_mulIdeal hW h2 h1'), negLogIdealNorm_mulIdeal hW hβ h1 h2', negLogIdealNorm_mulIdeal hW hβ h2 h1',
    negLogIdealNorm_mulIdeal hW hβ h2 h2', hN]
  have hNr : (0 : ℝ) ≤ p'.N := by positivity
  rw [min_div_div_right hNr]
  congr 1
  rw [← min_sub_sub_right]
  congr 1 <;> ring

theorem exists_idealQuotientPresentation_common_denominator {p p' : IdealQuotientPresentation k K} (hp : p.IsFrameSupported W β) (hp' : p'.IsFrameSupported W β) :
    ∃ q q' : IdealQuotientPresentation k K, q.IsFrameSupported W β ∧ q'.IsFrameSupported W β ∧ q.N = q'.N ∧ q.toFun W β = p.toFun W β ∧ q'.toFun W β = p'.toFun W β := by
  obtain ⟨h1, h2, hN⟩ := hp
  obtain ⟨h1', h2', hN'⟩ := hp'
  have hNr : (p.N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr' : (p'.N : ℝ) ≠ 0 := by exact_mod_cast hN'.ne'
  refine ⟨⟨powIdeal p.J₁ p'.N, powIdeal p.J₂ p'.N, p.N * p'.N⟩, ⟨powIdeal p'.J₁ p.N, powIdeal p'.J₂ p.N, p.N * p'.N⟩,
    ⟨isFrameSupportedIdeal_powIdeal hW h1 _, isFrameSupportedIdeal_powIdeal hW h2 _, Nat.mul_pos hN hN'⟩, ⟨isFrameSupportedIdeal_powIdeal hW h1' _, isFrameSupportedIdeal_powIdeal hW h2' _, Nat.mul_pos hN hN'⟩,
    rfl, ?_, ?_⟩
  · funext w
    simp only [IdealQuotientPresentation.toFun]
    rw [negLogIdealNorm_powIdeal hW hβ h1, negLogIdealNorm_powIdeal hW hβ h2]
    push_cast; field_simp
  · funext w
    simp only [IdealQuotientPresentation.toFun]
    rw [negLogIdealNorm_powIdeal hW hβ h1', negLogIdealNorm_powIdeal hW hβ h2']
    push_cast; field_simp

theorem inf_mem_rationalIdealFunctions {ψ ψ' : AnalyticFrameLocus W β → ℝ} (h : ψ ∈ rationalIdealFunctions W β) (h' : ψ' ∈ rationalIdealFunctions W β) : ψ ⊓ ψ' ∈ rationalIdealFunctions W β := by
  obtain ⟨p, hp, rfl⟩ := (mem_rationalIdealFunctions_iff hW hβ ψ).1 h
  obtain ⟨p', hp', rfl⟩ := (mem_rationalIdealFunctions_iff hW hβ ψ').1 h'
  obtain ⟨q, q', hq, hq', hN, e, e'⟩ := exists_idealQuotientPresentation_common_denominator hW hβ hp hp'
  obtain ⟨hm, hmf⟩ := minPair_isFrameSupported_fn hW hβ hq hq' hN
  refine (mem_rationalIdealFunctions_iff hW hβ _).2 ⟨_, hm, ?_⟩
  rw [hmf, e, e']
  funext w; simp

theorem sup_mem_rationalIdealFunctions {ψ ψ' : AnalyticFrameLocus W β → ℝ} (h : ψ ∈ rationalIdealFunctions W β) (h' : ψ' ∈ rationalIdealFunctions W β) : ψ ⊔ ψ' ∈ rationalIdealFunctions W β := by
  have e : ψ ⊔ ψ' = ψ + ψ' - ψ ⊓ ψ' := by
    funext w
    simp only [Pi.sup_apply, Pi.inf_apply, Pi.add_apply, Pi.sub_apply]
    have := min_add_max (ψ w) (ψ' w)
    linarith
  rw [e]
  exact Submodule.sub_mem _ (Submodule.add_mem _ h h') (inf_mem_rationalIdealFunctions hW hβ h h')

theorem exists_mem_rationalIdealFunctions_separating {w w' : AnalyticFrameLocus W β} (hne : w ≠ w') : ∃ ψ ∈ rationalIdealFunctions W β, ψ w ≠ ψ w' := by
  obtain ⟨J, hJ, hne'⟩ := exists_isFrameSupportedIdeal_separating hW hβ hne
  refine ⟨negLogIdealNormOnLocus W β W J, Submodule.subset_span ⟨J, hJ, rfl⟩, fun h => hne' ?_⟩
  have h' : Real.log (idealNorm W J w.pt) = Real.log (idealNorm W J w'.pt) := by
    have : -Real.log (idealNorm W J w.pt) = -Real.log (idealNorm W J w'.pt) := h
    linarith
  rw [← Real.exp_log (inorm_pos_of_isFrameSupportedIdeal hW hβ hJ w), ← Real.exp_log (inorm_pos_of_isFrameSupportedIdeal hW hβ hJ w'), h']

theorem exists_mem_rationalIdealFunctions_approx (f : AnalyticFrameLocus W β → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ ∈ rationalIdealFunctions W β, ∀ w, |f w - ψ w| < ε := by
  have := compactSpace_LT hW hβ
  have := t2Space_LT hW hβ
  let Q : Set C(AnalyticFrameLocus W β, ℝ) := {g | ⇑g ∈ rationalIdealFunctions W β}
  have hD : Dense Q := by
    refine kakutaniStoneDensity (AnalyticFrameLocus W β) Q (fun f hf g hg => ?_) (fun q f hf => ?_) (fun q => const_mem_rationalIdealFunctions hW hβ q)
      (fun f hf g hg => ?_) (fun x y hxy => ?_)
    · show ⇑(f + g) ∈ rationalIdealFunctions W β
      rw [ContinuousMap.coe_add]; exact Submodule.add_mem _ hf hg
    · show ⇑((q : ℝ) • f) ∈ rationalIdealFunctions W β
      have e : ⇑((q : ℝ) • f) = q • ⇑f := by funext w; simp [Rat.smul_def]
      rw [e]; exact Submodule.smul_mem _ q hf
    · show ⇑(f ⊓ g) ∈ rationalIdealFunctions W β
      have e : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := by funext w; simp
      rw [e]; exact inf_mem_rationalIdealFunctions hW hβ hf hg
    · obtain ⟨ψ, hψ, hne⟩ := exists_mem_rationalIdealFunctions_separating hW hβ hxy
      exact ⟨⟨ψ, continuous_of_mem_rationalIdealFunctions hW hβ hψ⟩, hψ, hne⟩
  obtain ⟨g, hg, hd⟩ := hD.exists_dist_lt (⟨f, hf⟩ : C(AnalyticFrameLocus W β, ℝ)) hε
  refine ⟨⇑g, hg, fun w => ?_⟩
  have := ContinuousMap.dist_apply_le_dist (f := (⟨f, hf⟩ : C(AnalyticFrameLocus W β, ℝ))) (g := g) w
  rw [Real.dist_eq] at this
  exact lt_of_le_of_lt this hd

end frame

end

theorem rationalFunctionLatticeDense : RationalFunctionLatticeDense.{u} := by
  intro k K _ _ _ _ D X W β hX hF
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  exact ⟨mem_rationalIdealFunctions_iff hW hβ, fun ψ h ψ' h' => ⟨inf_mem_rationalIdealFunctions hW hβ h h', sup_mem_rationalIdealFunctions hW hβ h h'⟩,
    fun p p' hp hp' hN => minPair_isFrameSupported_fn hW hβ hp hp' hN, fun w w' hne => exists_mem_rationalIdealFunctions_separating hW hβ hne,
    fun f hf ε hε => exists_mem_rationalIdealFunctions_approx hW hβ f hf ε hε⟩

end Foliation.Curves.GlobalStep.FrameOfVariety
