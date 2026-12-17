import Foliation.AllRanks.Local.Slicing.SliceExponentialMap
import Foliation.AllRanks.Local.Slicing.SliceListLift
import Foliation.CodimOne.Local.DerivationFlowApproximation

universe u

open IsLocalRing MvPowerSeries Foliation.Curves.Local.Derivations Foliation.Statement.RationalCharts Foliation.AllRanks.Local.Slicing Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

section Helpers

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

open Slicing in

theorem isHenselizationAtOrigin_of_isHenselizationAtOrigin' {C : RationalChart D} (hH : IsHenselizationAtOrigin C.κ C.R C.vars) :
    @Statement.IsHenselizationAtOrigin C.κ C.R _ _ (coefficientFieldHom C hH.1).toAlgebra _ C.vars := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  letI : Algebra C.κ C.R := (coefficientFieldHom C hk).toAlgebra
  refine ⟨hHL, hy, hspan, ?_⟩
  intro B _ _ _ b hb
  obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
  refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
  intro ψ' hψ'
  have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
    have e : (⟨(c : E), h⟩ : C.R) = algebraMap C.κ C.R c := Subtype.ext rfl
    rw [e]; exact ψ'.commutes c, hψ'⟩
  ext z; exact congrArg (fun g : C.R →+* B => g z) this

theorem norm_map_le_pow_of_mem_span_pow {R : Type*} [CommRing R] (φ : R →+* Ω) (h1 : ∀ a, ‖φ a‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r)
    (S : Set R) (hS : ∀ x ∈ S, ‖φ x‖ ≤ r) : ∀ (N : ℕ), ∀ z ∈ Ideal.span S ^ N, ‖φ z‖ ≤ r ^ N := by
  let J : ℕ → Ideal R := fun N =>
    { carrier := {z | ‖φ z‖ ≤ r ^ N}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha hb)
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, norm_zero]; exact pow_nonneg hr0 N
      smul_mem' := fun c {z} hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
        calc ‖φ c‖ * ‖φ z‖ ≤ 1 * r ^ N := mul_le_mul (h1 c) hz (norm_nonneg _) zero_le_one
          _ = r ^ N := _root_.one_mul _ }
  have hJ1 : Ideal.span S ≤ J 1 := by
    rw [Ideal.span_le]; intro x hx; show ‖φ x‖ ≤ r ^ 1; rw [pow_one]; exact hS x hx
  have hJmul : ∀ a b, J a * J b ≤ J (a + b) := by
    intro a b
    rw [Ideal.mul_le]
    intro x hx y hy
    show ‖φ (x * y)‖ ≤ r ^ (a + b)
    rw [map_mul, norm_mul, pow_add]
    exact mul_le_mul hx hy (norm_nonneg _) (pow_nonneg hr0 a)
  intro N
  induction N with
  | zero => intro z _; rw [pow_zero]; exact h1 z
  | succ N ih =>
    intro z hz
    rw [pow_succ] at hz
    have hle : Ideal.span S ^ N * Ideal.span S ≤ J (N + 1) :=
      le_trans (Ideal.mul_mono (fun x hx => ih x hx) hJ1) (hJmul N 1)
    exact hle hz

theorem negLogNorm_prod_pow {ι : Type*} [Fintype ι] (a : ι → Ω) (ha : ∀ i, a i ≠ 0) (b : ι → ℕ) :
    addValReal (∏ i, a i ^ b i) = ∑ i, (b i : ℝ) * addValReal (a i) := by
  unfold addValReal
  rw [norm_prod, Real.log_prod (fun i _ => by rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (ha i)))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [norm_pow, Real.log_pow]; ring

end Helpers

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SliceChartMonomialAndEmbedding : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
  ∀ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (e : ℝ), P.SliceListsAdmissible jH uth epsh qA ρH ups MonH PosH e →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).IsValidWithoutDensity (n - 1) (ρ - 1) →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).StandingConventions →
  ∀ CH : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅), CH.IsOfRationalType → CH.IsFreeStronglyGood →
    ∃ CH₂ : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅),
      IsFiniteResidueEnlargement CH CH₂ ∧ CH₂.IsOfRationalType ∧ CH₂.IsFreeStronglyGood ∧

      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℕ, (∀ j, 1 ≤ b j) ∧ P.sliceScaledBoundary jH (.inl i) = (w : EH) * CH₂.monomial b) ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, ups i = (w : EH) * CH₂.laurentMonomial b) ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, P.sliceScaledBoundary jH (.inr i) = (w : EH) * CH₂.laurentMonomial b * CH₂.boundaryParam i) ∧

      (∀ z ∈ IntermediateField.adjoin (P.sliceField jH)
          ({ζ : EH | ζ ^ P.gradingExponent = 1} ∪ Set.range (P.sliceScaledBoundary jH) ∪ Set.range n'), IsInFractionField CH₂.R z) ∧
      ∃ g : EH ≃ₐ[P.sliceField jH] EH,
        (∀ w ∈ P.sliceScaledNormalization jH, g w ∈ CH₂.R ∧ CH₂.epsExtended (g w) = P.slicePoint jH cmp Vh uth epsh w) ∧
        (∀ i, ∃ ζ : EH, ζ ^ P.gradingExponent = 1 ∧ g (n' i) = ζ * n' i) ∧
        (∀ w, IsInMaximalIdeal (P.sliceScaledNormalization jH) w → IsInMaximalIdeal CH₂.R (g w)) ∧
        (∀ c ∈ P.sliceCoefficientField jH, ∃ c'' ∈ CH₂.κ, ∃ h : c'' ∈ CH₂.R,
          ‖CH₂.toAmbient ⟨c'', h⟩ - P.slicePoint jH cmp Vh uth epsh c‖ < 1) ∧
        (∃! ψ : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ) ∧
        ∀ ψ : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ →
          Function.Injective ψ ∧ (∀ w : P.sliceRing jH, CH₂.toAmbient (ψ w) = P.slicePoint jH cmp Vh uth epsh w)

def SliceChartSmallnessClause : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
  ∀ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (e : ℝ), P.SliceListsAdmissible jH uth epsh qA ρH ups MonH PosH e →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).IsValidWithoutDensity (n - 1) (ρ - 1) →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).StandingConventions →
  ∀ CH₂ : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅), CH₂.IsOfRationalType →
  ∀ (g : EH ≃ₐ[P.sliceField jH] EH) (ψ : P.sliceRing jH →ₐ[k] CH₂.R), P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ →
    (∀ w : P.sliceRing jH, CH₂.toAmbient (ψ w) = P.slicePoint jH cmp Vh uth epsh w) →
          (∃ be : Fin CH₂.r → ℕ, (∀ j, 1 ≤ be j) ∧ addValReal (CH₂.toAmbient (sliceScaleMonomial CH₂ be)) = e) ∧
          ∀ (be : Fin CH₂.r → ℕ), addValReal (CH₂.toAmbient (sliceScaleMonomial CH₂ be)) = e →
          ∀ cmpH : CH₂.R →+* ChartCompletion CH₂, IsCompletionMap CH₂ cmpH → ∀ incl : ChartCompletion CH₂ →+* SliceCompletionWithVariable CH₂, IsSliceCompletionInclusion CH₂ incl →
            (∃! βb : ChartCompletion P.chart →+* SliceCompletionWithVariable CH₂, IsAdicContinuous βb ∧
              (∀ z : P.chart.R, βb (completionFlow Vh uth (cmp z)) = incl (cmpH (ψ ⟨jH z, jH.mem_range_self z⟩))) ∧
              βb uth = incl (cmpH (sliceScaleMonomial CH₂ be)) * MvPowerSeries.X none) ∧
            (∃! epsb : SliceCompletionWithVariable CH₂ →+* Ω, IsAdicContinuousToAmbient epsb ∧ (∀ z, epsb (incl (cmpH z)) = CH₂.toAmbient z) ∧
              epsb (MvPowerSeries.X none) = epsh uth / CH₂.toAmbient (sliceScaleMonomial CH₂ be)) ∧
            ∀ βb : ChartCompletion P.chart →+* SliceCompletionWithVariable CH₂, IsAdicContinuous βb →
              (∀ z : P.chart.R, βb (completionFlow Vh uth (cmp z)) = incl (cmpH (ψ ⟨jH z, jH.mem_range_self z⟩))) →
              βb uth = incl (cmpH (sliceScaleMonomial CH₂ be)) * MvPowerSeries.X none →
              (∀ epsb : SliceCompletionWithVariable CH₂ →+* Ω, IsAdicContinuousToAmbient epsb → (∀ z, epsb (incl (cmpH z)) = CH₂.toAmbient z) →
                epsb (MvPowerSeries.X none) = epsh uth / CH₂.toAmbient (sliceScaleMonomial CH₂ be) →
                (∀ f, ‖epsb f‖ < 1 ↔ f ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars CH₂)) CH₂.κ) ∧ ∀ f, epsb (βb f) = epsh f) ∧
              ∀ (N : ℕ) (f : P.chart.R) (h : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R),
                βb (cmp ⟨truncatedFlow P.normalizedDerivation P.sliceElement N f, h⟩) - incl (cmpH (ψ ⟨jH f, jH.mem_range_self f⟩)) ∈
                  Ideal.span {incl (cmpH (sliceScaleMonomial CH₂ be))} ^ (N + 1)

theorem sliceChartLift_of_parts (h12 : SliceChartMonomialAndEmbedding k Ω) (h3 : SliceChartSmallnessClause k Ω) : LowerRankChartMonomialForm k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hSl cmp hcmp Vh hVh uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e hMP hVal
    hConv CH hRat hGGH
  obtain ⟨CH₂, hE, hRat₂, hGG₂, h1a, h1b, h1c, h2f, g, hg1, hg2, hg3, hg4, hψu, hψ⟩ :=
    h12 n ρ E D P hP hGG EH jH hSl cmp hcmp Vh hVh uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e hMP hVal hConv
      CH hRat hGGH
  refine ⟨CH₂, hE, hRat₂, hGG₂, h1a, h1b, h1c, h2f, g, hg1, hg2, hg3, hg4, hψu, fun ψ hψg => ?_⟩
  obtain ⟨hinj, hepsψ⟩ := hψ ψ hψg
  exact ⟨hinj, hepsψ, h3 n ρ E D P hP hGG EH jH hSl cmp hcmp Vh hVh uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e
    hMP hVal hConv CH₂ hRat₂ g ψ hψg hepsψ⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
open Slicing in

theorem sliceChartSmallnessClause : SliceChartSmallnessClause k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hSl cmp hcmp Vh hVh uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e hMP hVal
    hConv CH₂ hRat g ψ hPsi hepsψ
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have hchar : CharZero P.chart.κ := charZero_coefficientField
  have hchar₂ : CharZero CH₂.κ := charZero_coefficientField
  haveI : CompleteSpace Ω := hVal.completeSpace

  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  obtain ⟨-, h4⟩ := h5.2.2.2 cmp hcmp
  obtain ⟨⟨hΦadd, hΦmul, hΦone, hΦpow, hVΦ, hΦsub, hΦker, hΦzero, hΦcmp0, hΦdense⟩, ⟨hTay, hTayU, hVu⟩, hlog, htrunc⟩ :=
    h4 Vh hVh uth huth

  have hH : IsHenselizationAtOrigin P.chart.κ P.chart.R P.chart.vars := hS.isOfRationalType.1.isHenselizationAtOrigin
  obtain ⟨hk, hHL, hy, hspan, -⟩ := hH
  haveI := hHL
  obtain ⟨w, ⟨hwR, -, -⟩, hw⟩ := hSlE.2.2.1
  have hutR : P.sliceElement ∈ P.chart.R := by
    rw [show P.sliceElement = w * ((P.chart.u P.sliceCoordinate : P.chart.R) : E) from hw]; exact P.chart.R.mul_mem hwR (P.chart.u P.sliceCoordinate).2
  have hutm : (⟨P.sliceElement, hutR⟩ : P.chart.R) ∈ maximalIdeal P.chart.R := by
    have e1 : (⟨P.sliceElement, hutR⟩ : P.chart.R) = ⟨w, hwR⟩ * P.chart.u P.sliceCoordinate := Subtype.ext hw
    rw [e1]; exact Ideal.mul_mem_left _ _ (hy (.inr (.inr P.sliceCoordinate)))
  obtain ⟨hut', huthe⟩ := huth
  have huthe' : cmp ⟨P.sliceElement, hutR⟩ = uth := huthe
  have huthm : uth ∈ varsIdeal (ChartVars P.chart) P.chart.κ := by
    have h1 := chartMaximalIdeal_pow_le_comap_isCompletionMap hcmp 1 (by rw [pow_one, chartMaximalIdeal, hspan]; exact hutm)
    rw [Ideal.mem_comap, pow_one] at h1
    rw [← huthe']; exact h1
  have hdense : ∀ (f : ChartCompletion P.chart) (M : ℕ), ∃ s ∈ Set.range cmp, f - s ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ M := by
    intro f M
    refine ⟨cmp (truncationEval P.chart hk M f), ⟨_, rfl⟩, ?_⟩
    rw [isCompletionMap_map_truncationEval hcmp hk]
    have := CodimOne.PowerSeries.sub_truncTotal_mem_pow M f
    rwa [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
  have hF : IsSliceFlow (completionFlow Vh uth) Vh uth (Set.range cmp) :=
    ⟨hΦadd, fun N f hf => hΦpow N f hf, hΦker, hTay, huthm, hdense⟩
  have hepsH : ∀ z : P.chart.R, P.slicePoint jH cmp Vh uth epsh (jH z) = epsh (completionFlow Vh uth (cmp z)) := by
    intro z
    have hex : ∃ z' : P.chart.R, jH z' = jH z := ⟨z, rfl⟩
    unfold SliceChoices.slicePoint
    rw [dif_pos hex]
    congr 1
    have hj : jH (hex.choose - z) = 0 := by rw [map_sub, hex.choose_spec, sub_self]
    obtain ⟨w', hw'R, hw'⟩ := (hSl.2.1 (hex.choose - z)).mp hj
    have e1 : hex.choose = z + ⟨P.sliceElement, hutR⟩ * ⟨w', hw'R⟩ := by
      apply Subtype.ext
      have := hw'
      simp only [Subalgebra.coe_sub] at this
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
      linear_combination this
    rw [e1, map_add, hΦadd, map_mul, hΦmul, huthe', (hΦzero uth).mpr (Ideal.mem_span_singleton_self _), MulZeroClass.zero_mul,
      add_zero]

  obtain ⟨hC₂, hA₂, -, -, -⟩ := hRat
  obtain ⟨hk₂, hHL₂, hy₂, hspan₂, -⟩ := hC₂.isHenselizationAtOrigin
  haveI := hHL₂
  refine ⟨?_, fun be hbe cmpH hcmpH incl hincl => ?_⟩
  ·
    obtain ⟨c, hc1, hce⟩ := hA₂.2.2.2.2.2.2.1 e hMP.2.2.2.2.2.2.1
    refine ⟨fun i => (c i).toNat, fun i => by show 1 ≤ (c i).toNat; have := hc1 i; omega, ?_⟩
    unfold sliceScaleMonomial
    rw [map_prod]
    simp only [map_pow]
    rw [negLogNorm_prod_pow _ (fun i => hA₂.2.2.2.1 i) _, hce]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h0 : ((c i).toNat : ℤ) = c i := Int.toNat_of_nonneg (by have := hc1 i; omega)
    have h1 : (((c i).toNat : ℕ) : ℝ) = ((c i : ℤ) : ℝ) := by exact_mod_cast h0
    rw [h1]; rfl

  have he0 : 0 < e := hMP.2.2.2.2.2.2.2.2.1
  let psiH : P.chart.R →+* SliceCompletionWithVariable CH₂ := incl.comp (cmpH.comp (ψ.toRingHom.comp jH.rangeRestrict.toRingHom))
  have hpsiH : ∀ z, psiH z = incl (cmpH (ψ ⟨jH z, jH.mem_range_self z⟩)) := fun z => rfl
  have hmax₂ : ∀ z : CH₂.R, z ∈ maximalIdeal CH₂.R → incl (cmpH z) ∈ varsIdeal (Option (ChartVars CH₂)) CH₂.κ := by
    intro z hz
    rw [← hspan₂] at hz
    have h1 : Ideal.span (Set.range CH₂.vars) ≤
        Ideal.comap (incl.comp cmpH) (varsIdeal (Option (ChartVars CH₂)) CH₂.κ) := by
      rw [Ideal.span_le]; rintro _ ⟨v, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      show incl (cmpH (CH₂.vars v)) ∈ _
      rw [hcmpH.2, hincl.1]; exact X_mem_varsIdeal _
    exact h1 hz
  have hψm : ∀ z : P.chart.R, z ∈ maximalIdeal P.chart.R → psiH z ∈ varsIdeal (Option (ChartVars CH₂)) CH₂.κ := by
    intro z hz
    apply hmax₂
    show ψ (jH.rangeRestrict z) ∈ maximalIdeal CH₂.R
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    haveI := hPsi.1
    obtain ⟨u, hu'⟩ := isUnit_of_map_unit ψ _ hu
    obtain ⟨z', hz'⟩ : ∃ z', jH.rangeRestrict z' = ((u⁻¹ : (P.sliceRing jH)ˣ) : P.sliceRing jH) :=
      AlgHom.rangeRestrict_surjective jH _
    have hj : jH (z * z' - 1) = 0 := by
      have h1 : (jH.rangeRestrict z) * jH.rangeRestrict z' = 1 := by rw [← hu', hz']; exact u.mul_inv
      have h2 := congrArg Subtype.val h1
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h2
      rw [map_sub, map_mul, map_one]
      exact sub_eq_zero.mpr h2
    obtain ⟨w', hw'R, hw'⟩ := (hSl.2.1 (z * z' - 1)).mp hj
    have e1 : (1 : P.chart.R) = z * z' - ⟨P.sliceElement, hutR⟩ * ⟨w', hw'R⟩ := by
      apply Subtype.ext
      have := hw'
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one] at this ⊢
      linear_combination -this
    have : (1 : P.chart.R) ∈ maximalIdeal P.chart.R := by
      rw [e1]; exact sub_mem (Ideal.mul_mem_right _ _ hz) (Ideal.mul_mem_right _ _ hutm)
    exact (maximalIdeal.isMaximal P.chart.R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have hψut : psiH ⟨P.sliceElement, hutR⟩ = 0 := by
    have hj : jH ⟨P.sliceElement, hutR⟩ = 0 := (hSl.2.1 _).mpr ⟨1, P.chart.R.one_mem, by rw [_root_.mul_one]⟩
    have h0 : jH.rangeRestrict ⟨P.sliceElement, hutR⟩ = 0 := Subtype.ext hj
    have h1 : ψ (jH.rangeRestrict ⟨P.sliceElement, hutR⟩) = 0 := by rw [h0]; exact map_zero ψ
    show incl (cmpH (ψ (jH.rangeRestrict ⟨P.sliceElement, hutR⟩))) = 0
    rw [h1, map_zero, map_zero]

  have hb : ∀ v, psiH (P.chart.vars v) ∈ varsIdeal (Option (ChartVars CH₂)) CH₂.κ := fun v => hψm _ (hy v)
  let ext : ChartCompletion P.chart →+* SliceCompletionWithVariable CH₂ := powerSeriesSubstHom (psiH.comp (coefficientFieldHom P.chart hk)) hb
  have hext_cmp : ext.comp cmp = psiH := by
    letI : Algebra P.chart.κ P.chart.R := (coefficientFieldHom P.chart hk).toAlgebra
    haveI := mvPowerSeries_henselian (Option (ChartVars CH₂)) CH₂.κ
    refine isHenselizationAtOrigin_factorization_unique (isHenselizationAtOrigin_of_isHenselizationAtOrigin' ⟨hk, hHL, hy, hspan, hS.isOfRationalType.1.isHenselizationAtOrigin.2.2.2.2⟩) (SliceCompletionWithVariable CH₂) _ _ ?_ ?_ ?_
    · ext1 c
      show ext (cmp (coefficientFieldHom P.chart hk c)) = psiH (coefficientFieldHom P.chart hk c)
      rw [isCompletionMap_map_coefficientFieldHom hcmp hk, powerSeriesSubstHom_C]; rfl
    · intro v
      show ext (cmp (P.chart.vars v)) = psiH (P.chart.vars v)
      rw [hcmp.2, powerSeriesSubstHom_X]
    · intro v
      show ext (cmp (P.chart.vars v)) ∈ maximalIdeal _
      rw [hcmp.2, powerSeriesSubstHom_X, ← varsIdeal_eq_maximalIdeal]; exact hb v
  have hext_z : ∀ z, ext (cmp z) = psiH z := fun z => congrArg (fun φ : P.chart.R →+* SliceCompletionWithVariable CH₂ => φ z) hext_cmp
  have hext_pow : ∀ (N : ℕ) f, f ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ N → ext f ∈ varsIdeal (Option (ChartVars CH₂)) CH₂.κ ^ N :=
    fun N f hf => powerSeriesSubst_mem_pow _ hb N hf
  have hext_uth : ext uth = 0 := by rw [← huthe', hext_z, hψut]

  have hs : incl (cmpH (sliceScaleMonomial CH₂ be)) * X none ∈ varsIdeal (Option (ChartVars CH₂)) CH₂.κ := Ideal.mul_mem_left _ _ (X_mem_varsIdeal none)
  let βb0 : ChartCompletion P.chart →+* SliceCompletionWithVariable CH₂ := expFlowHom Vh ext hs
  have hβc : IsAdicContinuous βb0 := fun N => ⟨N, fun f hf => expFlow_mem_pow hs hext_pow N hf⟩
  have hβΦ : ∀ z : P.chart.R, βb0 (completionFlow Vh uth (cmp z)) = incl (cmpH (ψ ⟨jH z, jH.mem_range_self z⟩)) := by
    intro z
    rw [expFlowHom_apply, expFlow_of_eq_zero hs (hVΦ _)]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hΦsub (cmp z))
    have e1 : completionFlow Vh uth (cmp z) = cmp z + a * uth := by rw [ha]; ring
    rw [e1, map_add, map_mul, hext_uth, MulZeroClass.mul_zero, add_zero, hext_z]
    rfl
  have hβu : βb0 uth = incl (cmpH (sliceScaleMonomial CH₂ be)) * X none := by
    rw [expFlowHom_apply, expFlow_of_derivation_eq_one hs hVu, hext_uth, zero_add]

  let ce : CH₂.κ →+* Ω := CH₂.toAmbient.toRingHom.comp (coefficientFieldHom CH₂ hk₂)
  have hce : ∀ c, ‖ce c‖ ≤ 1 := fun c => hC₂.norm_toAmbient_le_one _
  have hem0 : CH₂.toAmbient (sliceScaleMonomial CH₂ be) ≠ 0 := by
    intro h0
    have h1 : addValReal (CH₂.toAmbient (sliceScaleMonomial CH₂ be)) = 0 := by rw [h0]; simp [addValReal]
    linarith
  have hemn : ‖CH₂.toAmbient (sliceScaleMonomial CH₂ be)‖ = Real.exp (-e) := by
    have hpos : 0 < ‖CH₂.toAmbient (sliceScaleMonomial CH₂ be)‖ := norm_pos_iff.mpr hem0
    unfold addValReal at hbe
    rw [← Real.exp_log hpos]; congr 1; linarith
  let y : Option (ChartVars CH₂) → Ω := fun o => o.elim (epsh uth / CH₂.toAmbient (sliceScaleMonomial CH₂ be)) (fun v => CH₂.toAmbient (CH₂.vars v))
  have hy1 : ∀ o, ‖y o‖ < 1 := by
    intro o
    cases o with
    | none =>
      show ‖epsh uth / CH₂.toAmbient (sliceScaleMonomial CH₂ be)‖ < 1
      rw [norm_div, hemn, div_lt_one (Real.exp_pos _)]
      exact hMP.2.2.2.2.2.2.2.2.2.1
    | some v =>
      show ‖CH₂.toAmbient (CH₂.vars v)‖ < 1
      exact (hC₂.not_isUnit_iff_norm_toAmbient_lt_one _).mp (hy₂ v)
  let r : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun o => ‖y o‖)
  have hyr : ∀ o, ‖y o‖ ≤ r := fun o => Finset.le_sup' (fun o => ‖y o‖) (Finset.mem_univ o)
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) (hyr none)
  have hr1 : r < 1 := (Finset.sup'_lt_iff _).mpr (fun o _ => hy1 o)
  let epsb0 : SliceCompletionWithVariable CH₂ →+* Ω := powerSeriesEvalHom hce hr0 hr1 hyr
  have hεc : IsAdicContinuousToAmbient epsb0 := powerSeriesEvalHom_continuous hce hr0 hr1 hyr
  have hεX : epsb0 (X none) = epsh uth / CH₂.toAmbient (sliceScaleMonomial CH₂ be) := powerSeriesEval_X hce hr0 hr1 hyr none
  have hinclC : ∀ c : CH₂.κ, incl (cmpH (coefficientFieldHom CH₂ hk₂ c)) = C c := fun c => by
    rw [isCompletionMap_map_coefficientFieldHom hcmpH hk₂, hincl.2.1]
  have hinclX : ∀ v, incl (cmpH (CH₂.vars v)) = X (some v) := fun v => by rw [hcmpH.2, hincl.1]
  have hεR : ∀ z, epsb0 (incl (cmpH z)) = CH₂.toAmbient z := by
    let A : CH₂.R →+* Ω := epsb0.comp (incl.comp cmpH)
    let B : CH₂.R →+* Ω := CH₂.toAmbient.toRingHom
    have hA1 : ∀ a, ‖A a‖ ≤ 1 := fun a => by
      have := norm_powerSeriesEval_le_of_mem hce hr0 hr1 hyr 0 (f := incl (cmpH a)) (by rw [pow_zero, Ideal.one_eq_top]; trivial)
      rwa [pow_zero] at this
    have hAv : ∀ v, A (CH₂.vars v) = CH₂.toAmbient (CH₂.vars v) := fun v => by
      show epsb0 (incl (cmpH (CH₂.vars v))) = _
      rw [hinclX]; exact powerSeriesEval_X hce hr0 hr1 hyr (some v)
    have hAk : ∀ c, A (coefficientFieldHom CH₂ hk₂ c) = CH₂.toAmbient (coefficientFieldHom CH₂ hk₂ c) := fun c => by
      show epsb0 (incl (cmpH (coefficientFieldHom CH₂ hk₂ c))) = _
      rw [hinclC]; exact powerSeriesEval_C hce hr0 hr1 hyr c
    have hpoly : ∀ Pl : MvPolynomial (ChartVars CH₂) CH₂.κ,
        A (MvPolynomial.eval₂ (coefficientFieldHom CH₂ hk₂) CH₂.vars Pl) = B (MvPolynomial.eval₂ (coefficientFieldHom CH₂ hk₂) CH₂.vars Pl) := by
      intro Pl
      induction Pl using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.eval₂_C]; exact hAk a
      | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, map_add, hp, hq]
      | mul_X p v hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, hp, hAv]; rfl
    intro z
    refine eq_of_forall_norm_sub_lt _ _ (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr1
    set lf := truncationEval CH₂ hk₂ N (cmpH z)
    have hm : z - lf ∈ chartMaximalIdeal CH₂ ^ N := by
      refine (isCompletionMap_reflects_mem_of_isHenselizationAtOrigin hC₂.isHenselizationAtOrigin hcmpH).1 _ N ?_
      rw [map_sub, isCompletionMap_map_truncationEval hcmpH hk₂]
      have := CodimOne.PowerSeries.sub_truncTotal_mem_pow N (cmpH z)
      rwa [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
    have h1 := norm_map_le_pow_of_mem_span_pow A hA1 hr0 (Set.range CH₂.vars)
      (by rintro _ ⟨v, rfl⟩; rw [hAv]; exact hyr (some v)) N _ hm
    have h2 := norm_map_le_pow_of_mem_span_pow B (fun a => hC₂.norm_toAmbient_le_one a) hr0 (Set.range CH₂.vars)
      (by rintro _ ⟨v, rfl⟩; exact hyr (some v)) N _ hm
    have hl : A lf = B lf := hpoly _
    have e1 : epsb0 (incl (cmpH z)) - CH₂.toAmbient z = A (z - lf) - B (z - lf) := by
      rw [map_sub, map_sub, hl]; show A z - B z = _; ring
    rw [e1]
    exact norm_sub_lt_of_norm_lt (lt_of_le_of_lt h1 hN) (lt_of_le_of_lt h2 hN)
  have huniqε : ∀ φ : SliceCompletionWithVariable CH₂ →+* Ω, IsAdicContinuousToAmbient φ → (∀ z, φ (incl (cmpH z)) = CH₂.toAmbient z) →
      φ (X none) = epsh uth / CH₂.toAmbient (sliceScaleMonomial CH₂ be) → φ = epsb0 := by
    intro φ h1 h2 h3
    refine eq_powerSeriesEvalHom hce hr0 hr1 hyr φ h1 (fun c => ?_) (fun o => ?_)
    · rw [← hinclC, h2]; rfl
    · cases o with
      | none => exact h3
      | some v => rw [← hinclX, h2]; rfl
  refine ⟨⟨βb0, ⟨hβc, hβΦ, hβu⟩, fun β' ⟨h1, h2, h3⟩ => ringHom_eq_of_isSliceFlow hF β' βb0 h1 hβc
      (by rintro _ ⟨z, rfl⟩; rw [h2, hβΦ]) (by rw [h3, hβu])⟩,
    ⟨epsb0, ⟨hεc, hεR, hεX⟩, fun φ ⟨h1, h2, h3⟩ => huniqε φ h1 h2 h3⟩, ?_⟩
  intro β' hβ'c hβ'Φ hβ'u
  refine ⟨fun φ hφc hφR hφX => ⟨fun f => ?_, fun f => ?_⟩, fun N f h => ?_⟩
  · rw [huniqε φ hφc hφR hφX]
    show ‖powerSeriesEval ce y f‖ < 1 ↔ _
    constructor
    · intro hlt
      by_contra hf
      have hc0 : constantCoeff f ≠ 0 := by
        intro h0; exact hf (mvPowerSeries_mem_span_X_of_constantCoeff_eq_zero f h0)
      have hf1 : f - C (constantCoeff f) ∈ varsIdeal (Option (ChartVars CH₂)) CH₂.κ :=
        mvPowerSeries_mem_span_X_of_constantCoeff_eq_zero _ (by rw [map_sub, constantCoeff_C, sub_self])
      have hn1 : ‖powerSeriesEval ce y (f - C (constantCoeff f))‖ < 1 :=
        lt_of_le_of_lt (by simpa using norm_powerSeriesEval_le_of_mem hce hr0 hr1 hyr 1 (by rw [pow_one]; exact hf1)) hr1
      have hcn : ‖ce (constantCoeff f)‖ = 1 := by
        refine le_antisymm (hce _) (not_lt.mp (fun hlt' => ?_))
        have hu : IsUnit (coefficientFieldHom CH₂ hk₂ (constantCoeff f)) := (isUnit_iff_ne_zero.mpr hc0).map _
        exact ((hC₂.not_isUnit_iff_norm_toAmbient_lt_one _).mpr hlt') hu
      have e1 : powerSeriesEval ce y f = ce (constantCoeff f) + powerSeriesEval ce y (f - C (constantCoeff f)) := by
        rw [← powerSeriesEval_C hce hr0 hr1 hyr, ← powerSeriesEvalHom_apply hce hr0 hr1 hyr, ← powerSeriesEvalHom_apply hce hr0 hr1 hyr,
          ← powerSeriesEvalHom_apply hce hr0 hr1 hyr, ← map_add, add_sub_cancel]
      rw [e1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hcn]; exact hn1.ne'), hcn] at hlt
      exact lt_irrefl _ (lt_of_le_of_lt (le_max_left _ _) hlt)
    · intro hf
      exact lt_of_le_of_lt (by simpa using norm_powerSeriesEval_le_of_mem hce hr0 hr1 hyr 1 (by rw [pow_one]; exact hf)) hr1
  · have hcomp : IsAdicContinuousToAmbient (φ.comp β') := by
      intro ε hε
      obtain ⟨N, hN⟩ := hφc ε hε
      obtain ⟨M, hM⟩ := hβ'c N
      exact ⟨M, fun f hf => hN _ (hM f hf)⟩
    have hepshc : IsAdicContinuousToAmbient epsh := fun ε hε => hepsh.2 ε hε
    have := ringHom_eq_of_isSliceFlow_field hF (φ.comp β') epsh hcomp hepshc
      (by rintro _ ⟨z, rfl⟩
          rw [RingHom.comp_apply, hβ'Φ z, hφR, hepsψ ⟨jH z, jH.mem_range_self z⟩]
          exact hepsH z)
      (by rw [RingHom.comp_apply, hβ'u, map_mul, hφR, hφX]; field_simp)
    exact congrArg (fun φ' : ChartCompletion P.chart →+* Ω => φ' f) this
  · have ht := htrunc N f (cmp ⟨_, h⟩) ⟨h, rfl⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ht
    obtain ⟨a, ha⟩ := ht
    have e1 : cmp ⟨truncatedFlow P.normalizedDerivation P.sliceElement N f, h⟩ = completionFlow Vh uth (cmp f) + a * uth ^ (N + 1) := by rw [ha]; ring
    rw [e1, map_add, hβ'Φ f, map_mul, map_pow, hβ'u, add_sub_cancel_left, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact ⟨β' a * X none ^ (N + 1), by ring⟩

end Foliation.AllRanks.Local.Slicing
