import Foliation.AllRanks.Local.Slicing.Statements
import Foliation.CodimOne.Local.DerivationExponentialFlowTaylor
import Foliation.CodimOne.PowerSeries.OrderFiltration

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

section

section Basic

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]

theorem localizationAt_mono (S : Subalgebra k E) {M M' : Ideal S} (h : ∀ b : S, b ∉ M → b ∉ M') :
    localizationAt S M ≤ localizationAt S M' := by
  apply Algebra.adjoin_mono
  rintro z ⟨a, b, hb, rfl⟩
  exact ⟨a, b, h b hb, rfl⟩

theorem mem_localizationAt_of_mem (S : Subalgebra k E) {M : Ideal S} (hM : M.IsPrime) (a : S) : (a : E) ∈ localizationAt S M := by
  apply Algebra.subset_adjoin
  refine ⟨a, 1, ?_, by simp⟩
  exact fun h => hM.ne_top ((Ideal.eq_top_iff_one M).mpr h)

theorem laurentMonomial_nsmul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → E) (b : ι) (N : ℕ) :
    laurentMonomial z (N • Pi.single b (1 : ℤ)) = z b ^ N := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · simp

def fractionIntermediateField (S : Subalgebra k E) : IntermediateField k E where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, S.mul_mem ha hc, b * d, S.mul_mem hb hd, mul_ne_zero hb0 hd0, by field_simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), b * d, S.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by field_simp⟩
  algebraMap_mem' c := ⟨algebraMap k E c, S.algebraMap_mem c, 1, S.one_mem, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

end Basic

section LocAt

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E] (A : Subalgebra k E) (q : Ideal A)

theorem coe_ne_zero_of_not_mem_prime {b : A} (hq : q.IsPrime) (hb : b ∉ q) : (b : E) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]
  exact q.zero_mem

def localizationSubalgebra (hq : q.IsPrime) : Subalgebra k E where
  carrier := {x | ∃ a b : A, b ∉ q ∧ x = (a : E) / (b : E)}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * c, b * d, fun h => (hq.mem_or_mem h).elim hb hd, ?_⟩
    push_cast
    rw [mul_div_mul_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * d + b * c, b * d, fun h => (hq.mem_or_mem h).elim hb hd, ?_⟩
    have hb0 := coe_ne_zero_of_not_mem_prime A q hq hb
    have hd0 := coe_ne_zero_of_not_mem_prime A q hq hd
    push_cast
    field_simp
  algebraMap_mem' c := by
    refine ⟨algebraMap k A c, 1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h), ?_⟩
    simp

theorem mem_localizationAt_iff (hq : q.IsPrime) (x : E) : x ∈ localizationAt A q ↔ ∃ a b : A, b ∉ q ∧ x = (a : E) / (b : E) := by
  constructor
  · intro hx
    have : localizationAt A q ≤ localizationSubalgebra A q hq := Algebra.adjoin_le (fun z hz => hz)
    exact this hx
  · intro hx
    exact Algebra.subset_adjoin hx

theorem le_localizationAt (hq : q.IsPrime) : A ≤ localizationAt A q := fun a ha => mem_localizationAt_of_mem A hq ⟨a, ha⟩

theorem isLocalization_localizationAt (hq : q.IsPrime) :
    letI := (Subalgebra.inclusion (le_localizationAt A q hq)).toRingHom.toAlgebra
    IsLocalization.AtPrime (localizationAt A q) q := by
  letI := (Subalgebra.inclusion (le_localizationAt A q hq)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb' : b ∉ q := hb
    have hb0 := coe_ne_zero_of_not_mem_prime A q hq hb'
    have hinv : (b : E)⁻¹ ∈ localizationAt A q := (mem_localizationAt_iff A q hq _).mpr ⟨1, b, hb', by simp⟩
    have h1 : (algebraMap A (localizationAt A q) b) * ⟨(b : E)⁻¹, hinv⟩ = 1 := by
      apply Subtype.ext
      show (b : E) * (b : E)⁻¹ = 1
      exact mul_inv_cancel₀ hb0
    exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff A q hq _).mp hz
    refine ⟨(a, ⟨b, hb⟩), ?_⟩
    apply Subtype.ext
    show (a : E) / (b : E) * (b : E) = (a : E)
    exact div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_prime A q hq hb)
  · intro x y h
    refine ⟨1, ?_⟩
    have : x = y := Subalgebra.inclusion_injective _ h
    rw [this]

theorem isLocalRing_localizationAt (hq : q.IsPrime) : IsLocalRing (localizationAt A q) := by
  letI := (Subalgebra.inclusion (le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt A q hq
  exact IsLocalization.AtPrime.isLocalRing (localizationAt A q) q

theorem isNoetherianRing_localizationAt (hq : q.IsPrime) (hfg : A.FG) : IsNoetherianRing (localizationAt A q) := by
  letI := (Subalgebra.inclusion (le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt A q hq
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
  exact IsLocalization.isNoetherianRing q.primeCompl (localizationAt A q) (Algebra.FiniteType.isNoetherianRing k A)

theorem isIntegrallyClosed_localizationAt (hq : q.IsPrime) (hA : IsIntegrallyClosed A) : IsIntegrallyClosed (localizationAt A q) := by
  letI := (Subalgebra.inclusion (le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt A q hq
  refine isIntegrallyClosed_of_isLocalization (localizationAt A q) q.primeCompl ?_
  intro b hb
  exact mem_nonZeroDivisors_of_ne_zero (fun h => hb (h ▸ q.zero_mem))

end LocAt

section Eps

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D)
variable {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

noncomputable def phiLRingEnd (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (uth : ChartCompletion P.chart)
    (hadd : ∀ f g, completionFlow Vh uth (f + g) = completionFlow Vh uth f + completionFlow Vh uth g)
    (hmul : ∀ f g, completionFlow Vh uth (f * g) = completionFlow Vh uth f * completionFlow Vh uth g) (hone : completionFlow Vh uth 1 = 1) :
    ChartCompletion P.chart →+* ChartCompletion P.chart where
  toFun := completionFlow Vh uth
  map_one' := hone
  map_mul' := hmul
  map_zero' := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' := hadd

noncomputable def twistedEvalAlgHom (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (uth : ChartCompletion P.chart)
    (epsh : ChartCompletion P.chart →+* Ω)
    (hadd : ∀ f g, completionFlow Vh uth (f + g) = completionFlow Vh uth f + completionFlow Vh uth g)
    (hmul : ∀ f g, completionFlow Vh uth (f * g) = completionFlow Vh uth f * completionFlow Vh uth g) (hone : completionFlow Vh uth 1 = 1)
    (hk : ∀ c : k, epsh (completionFlow Vh uth (cmp (algebraMap k P.chart.R c))) = algebraMap k Ω c) : P.chart.R →ₐ[k] Ω :=
  { epsh.comp ((phiLRingEnd P Vh uth hadd hmul hone).comp cmp) with commutes' := hk }

theorem twistedEvalAlgHom_apply (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (uth : ChartCompletion P.chart)
    (epsh : ChartCompletion P.chart →+* Ω) (hadd hmul hone hk) (z : P.chart.R) :
    twistedEvalAlgHom P cmp Vh uth epsh hadd hmul hone hk z = epsh (completionFlow Vh uth (cmp z)) := rfl

theorem algHom_eq_zero_on_ker_rangeRestrict (f : P.chart.R →ₐ[k] Ω) (hf : ∀ z, jH z = 0 → f z = 0) :
    ∀ a ∈ RingHom.ker jH.rangeRestrict, f a = 0 := by
  intro a ha
  apply hf
  have : jH.rangeRestrict a = 0 := ha
  exact congrArg Subtype.val this

noncomputable def sliceEval (f : P.chart.R →ₐ[k] Ω) (hf : ∀ z, jH z = 0 → f z = 0) : jH.range →ₐ[k] Ω :=
  (Ideal.Quotient.liftₐ (RingHom.ker jH.rangeRestrict) f (algHom_eq_zero_on_ker_rangeRestrict P jH f hf)).comp
    (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective jH)).symm.toAlgHom

theorem sliceEval_apply (f : P.chart.R →ₐ[k] Ω) (hf : ∀ z, jH z = 0 → f z = 0) (z : P.chart.R) (h : jH z ∈ jH.range) :
    sliceEval P jH f hf ⟨jH z, h⟩ = f z := by
  have e : (⟨jH z, h⟩ : jH.range) = jH.rangeRestrict z := rfl
  have h1 : (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective jH)).symm
      (jH.rangeRestrict z) = Ideal.Quotient.mk _ z := (AlgEquiv.symm_apply_eq _).mpr rfl
  rw [e]
  show Ideal.Quotient.liftₐ _ f (algHom_eq_zero_on_ker_rangeRestrict P jH f hf) ((Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective jH)).symm
    (jH.rangeRestrict z)) = f z
  rw [h1]
  rfl

theorem norm_epsh_le_one (hch : P.chart.IsChart) (cmp : P.chart.R →+* ChartCompletion P.chart) (hcmp : IsCompletionMap P.chart cmp)
    (epsh : ChartCompletion P.chart →+* Ω) (heps : P.IsContinuousPointExtension cmp epsh) (g : ChartCompletion P.chart) : ‖epsh g‖ ≤ 1 := by
  classical
  obtain ⟨N, hN⟩ := heps.2 1 one_pos
  have h1 := CodimOne.PowerSeries.sub_truncTotal_mem_pow N g
  rw [← CodimOne.Local.varsIdeal_eq_maximalIdeal] at h1
  have h2 : ‖epsh (g - (MvPowerSeries.truncTotal N g : ChartCompletion P.chart))‖ < 1 := hN _ h1
  have hpoly : ∀ p : MvPolynomial (ChartVars P.chart) P.chart.κ, ∃ z : P.chart.R, cmp z = (p : ChartCompletion P.chart) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨⟨a, hch.isHenselizationAtOrigin.1 a a.2⟩, by rw [hcmp.1]; simp⟩
    | add p q hp hq =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨w, hw⟩ := hq
      exact ⟨z + w, by rw [map_add, hz, hw, MvPolynomial.coe_add]⟩
    | mul_X p v hp =>
      obtain ⟨z, hz⟩ := hp
      exact ⟨z * P.chart.vars v, by rw [map_mul, hz, hcmp.2, MvPolynomial.coe_mul, MvPolynomial.coe_X]⟩
  obtain ⟨z, hz⟩ := hpoly (MvPowerSeries.truncTotal N g)
  have h4 : ‖epsh (MvPowerSeries.truncTotal N g : ChartCompletion P.chart)‖ ≤ 1 := by
    rw [← hz, heps.1]
    exact hch.norm_toAmbient_le_one _
  have e : g = (MvPowerSeries.truncTotal N g : ChartCompletion P.chart) + (g - MvPowerSeries.truncTotal N g) := by ring
  rw [e, map_add]
  exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h4 h2.le)

end Eps

section Open

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SliceDataHypotheses {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (n ρ : ℕ) (P : SliceChoices D) {EH : Type u} [Field EH]
    [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (uth : ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω) : Prop :=
  P.IsAdmissible n ρ ∧ IsFreeStronglyGoodAtCentreLocalization P.chart ∧ P.IsSliceMap jH ∧ IsCompletionMap P.chart cmp ∧ IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh ∧ IsCompletionImage P.chart cmp P.sliceElement uth ∧
    P.IsContinuousPointExtension cmp epsh

variable {k Ω} in

def PrimeAndResidueOnSliceAlgebra {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH]
    [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (uth : ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω) (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) : Prop :=
  qA.IsPrime ∧ (∀ a : P.sliceAffineRing jH, a ∈ qA ↔ P.IsSlicePointValue jH cmp Vh uth epsh a 0) ∧
    ∀ a : P.sliceAffineRing jH, P.IsSlicePointValue jH cmp Vh uth epsh a (ρH a)

def SliceLocalizationIsWeaklyVeryGood : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (EH : Type u) [Field EH]
    [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (uth : ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω) (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω),
    SliceDataHypotheses k Ω n ρ P jH cmp Vh uth epsh → PrimeAndResidueOnSliceAlgebra P jH cmp Vh uth epsh qA ρH →
    (∀ M : Ideal (Statement.RationalCharts.kummerNormalization (P.sliceField jH) (localizationAt (P.sliceAffineRing jH) qA) (fun i => P.sliceScaledBoundary jH (.inr i)) P.gradingExponent), M.IsMaximal →
      ∃ _ : IsRegularLocalRing (localizationAt (Statement.RationalCharts.kummerNormalization (P.sliceField jH) (localizationAt (P.sliceAffineRing jH) qA) (fun i => P.sliceScaledBoundary jH (.inr i)) P.gradingExponent) M),
      ∃ nb : Fin D.numBoundary → localizationAt (Statement.RationalCharts.kummerNormalization (P.sliceField jH) (localizationAt (P.sliceAffineRing jH) qA) (fun i => P.sliceScaledBoundary jH (.inr i)) P.gradingExponent) M,
        (∀ i, (nb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb) ∧
    IsFreeStronglyGoodAfterKummer (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceAffineRing jH) qA) (fun i => P.sliceScaledBoundary jH (.inr i)) P.gradingExponent

def ExistsNormalizedWeakKummerData : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (K : IntermediateField k E) (A : Subalgebra k E) (q : Ideal A),
    IsAlgClosed E → Algebra.IsAlgebraic K E → (A : Set E) ⊆ K → A.FG → IsIntegrallyClosed A →
    (∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) → q.IsPrime →
    ∀ (r m : ℕ) (G n : Fin r → E), IsWeakKummerData K (localizationAt A q) G n m →
    ∃ ups n' : Fin r → E, (∀ i, n' i = ups i * n i) ∧ (∀ i, IsUnitIn (localizationAt A q) (ups i ^ m)) ∧
      IsWeakKummerData K (localizationAt A q) (fun i => n' i ^ m) n' m ∧
      let Osh' : Subalgebra k E := (integralClosure (localizationAt A q) E).restrictScalars k ⊓
        ((IntermediateField.adjoin K (Set.range n')).restrictScalars k).toSubalgebra
      ∃ _ : IsLocalRing Osh', ∀ z : Osh', ∃ a : Osh', (a : E) ∈ localizationAt A q ∧ z - a ∈ maximalIdeal Osh'

def FreeStronglyGoodOfUnitRescaling : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (A : Subalgebra k E) (q : Ideal A), IsAlgClosed E → Algebra.IsAlgebraic K E → (A : Set E) ⊆ K → A.FG →
    IsIntegrallyClosed A → (∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) → q.IsPrime →
    ∀ (r m : ℕ) (G n ups n' : Fin r → E), IsWeaklyVeryGood K F (localizationAt A q) G n m → (∀ i, n' i = ups i * n i) →
      (∀ i, IsUnitIn (localizationAt A q) (ups i ^ m)) → IsWeakKummerData K (localizationAt A q) (fun i => n' i ^ m) n' m →
      IsFreeStronglyGoodAfterKummer K F (localizationAt A q) n' m

def SliceValuationNontrivial : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (EH : Type u) [Field EH]
    [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (uth : ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω) (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω),
    SliceDataHypotheses k Ω n ρ P jH cmp Vh uth epsh → PrimeAndResidueOnSliceAlgebra P jH cmp Vh uth epsh qA ρH →
    let KTH : IntermediateField k Ω := IntermediateField.adjoin k (Set.range ρH)
    (∃ a ∈ KTH, a ≠ 0 ∧ ‖a‖ ≠ 1) ∧ divisibleValueGroup KTH = divisibleValueGroup D.residueField ∧
      ∀ z ∈ relAlgClosure D.residueField, ‖z‖ ≤ 1 → ∃ a ∈ relAlgClosure KTH, ‖z - a‖ < 1

end Open

section Main

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem lowerRankData_of_sliceStatements (h5 : SliceFieldTruncatedFlow k Ω) (h6 : SliceProperties k Ω) (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hR : ExistsNormalizedWeakKummerData.{u} k)
    (hGG : FreeStronglyGoodOfUnitRescaling.{u} k) (hV : SliceValuationNontrivial k Ω) : ThirdGradingLowerRankData k Ω := by
  intro n ρ E _ _ D P hP hGG' EH _ _ jH hS cmp hcmp Vh hVh uth huth epsh heps
  classical
  obtain ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩ := hP
  have h5' := h5 n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hSH hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSl
  dsimp only at h5'
  obtain ⟨-, -, -, h54⟩ := h5'
  obtain ⟨⟨hadd, hmul, hone, -, -, -, hfix, -, hker, -⟩, -⟩ := (h54 cmp hcmp).2 Vh hVh uth huth
  have hk : ∀ c : k, epsh (completionFlow Vh uth (cmp (algebraMap k P.chart.R c))) = algebraMap k Ω c := by
    intro c
    have e0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) = 0 := P.normalizedDerivation.map_algebraMap c
    have h0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) ∈ P.chart.R := e0 ▸ P.chart.R.zero_mem
    have hV0 : Vh (cmp (algebraMap k P.chart.R c)) = 0 := by
      rw [hVh _ h0]
      have : (⟨P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E), h0⟩ : P.chart.R) = 0 := Subtype.ext e0
      rw [this, map_zero]
    rw [hfix _ hV0, heps.1]
    exact P.chart.toAmbient.commutes c
  let f := twistedEvalAlgHom P cmp Vh uth epsh hadd hmul hone hk
  have hf : ∀ z, jH z = 0 → f z = 0 := by
    intro z hz
    rw [twistedEvalAlgHom_apply, (hker z).mpr ((hS.2.1 z).mp hz), map_zero]
  have hP' : P.IsAdmissible n ρ := ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩
  obtain ⟨⟨-, -, -, -, -, hKfg, htr, -, -, -, hAfg, hAn, ⟨M, hMp, hMiff, hOH⟩, -, -⟩, -, ⟨-, hFinv, hFrank, -⟩, -⟩ :=
    (h6 n ρ E D P hP' hGG').2 EH jH hS
  have hAO : ∀ a : P.sliceAffineRing jH, (a : EH) ∈ P.sliceBaseRing jH := fun a => by rw [hOH]; exact mem_localizationAt_of_mem _ hMp a
  have hOR : ∀ w ∈ P.sliceBaseRing jH, w ∈ jH.range := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := Subalgebra.mem_map.mp hw
    exact ⟨z, rfl⟩
  have hAR : P.sliceAffineRing jH ≤ jH.range := fun a ha => hOR _ (hAO ⟨a, ha⟩)
  let ρR := sliceEval P jH f hf
  let ρH : P.sliceAffineRing jH →ₐ[k] Ω := ρR.comp (Subalgebra.inclusion hAR)
  have hρ : ∀ (a : P.sliceAffineRing jH) (z : P.chart.R), jH z = a → ρH a = f z := by
    intro a z hz
    change ρR (Subalgebra.inclusion hAR a) = f z
    have e : Subalgebra.inclusion hAR a = ⟨jH z, ⟨z, rfl⟩⟩ := Subtype.ext hz.symm
    rw [e]
    exact sliceEval_apply P jH f hf z _
  have hrel : ∀ a : P.sliceAffineRing jH, P.IsSlicePointValue jH cmp Vh uth epsh a (ρH a) := by
    intro a
    obtain ⟨z, hz⟩ := (hAR a.2)
    exact ⟨z, hz, (hρ a z hz).symm⟩
  let qA : Ideal (P.sliceAffineRing jH) := RingHom.ker ρH
  have hq : ∀ a : P.sliceAffineRing jH, a ∈ qA ↔ P.IsSlicePointValue jH cmp Vh uth epsh a 0 := by
    intro a
    constructor
    · intro h
      obtain ⟨z, hz⟩ := (hAR a.2)
      refine ⟨z, hz, ?_⟩
      have h' : ρH a = 0 := h
      rw [hρ a z hz] at h'
      exact h'
    · rintro ⟨z, hz, h0⟩
      show ρH a = 0
      rw [hρ a z hz]
      exact h0
  have hqM : ∀ b : P.sliceAffineRing jH, b ∉ M → b ∉ qA := by
    intro b hb hbq
    have hu : IsUnitIn (P.sliceBaseRing jH) b := by
      by_contra h
      exact hb ((hMiff b).mpr ⟨hAO b, h⟩)
    obtain ⟨-, hb0, hbinv⟩ := hu
    obtain ⟨z, hz⟩ := (hOR _ hbinv)
    obtain ⟨z0, hz0⟩ := (hAR b.2)
    replace hz : jH z = (b : EH)⁻¹ := hz
    replace hz0 : jH z0 = (b : EH) := hz0
    have h1 : jH (z0 * z - 1) = 0 := by rw [map_sub, map_mul, hz0, hz, mul_inv_cancel₀ hb0, map_one, sub_self]
    have h2 := hf _ h1
    rw [map_sub, map_one, sub_eq_zero, map_mul, ← hρ b z0 hz0] at h2
    have h3 : ρH b = 0 := hbq
    rw [h3, zero_mul] at h2
    exact zero_ne_one h2
  have hloc : P.sliceBaseRing jH ≤ localizationAt (P.sliceAffineRing jH) qA := by rw [hOH]; exact localizationAt_mono _ hqM

  have hzpow : ∀ b, P.sliceScaledBoundary jH b ^ P.gradingExponent ∈ localizationAt (P.sliceAffineRing jH) qA := by
    intro b
    apply hloc
    obtain ⟨-, hNM, -, -, hKiff, -, -, hRSP, hOsh, -⟩ := hR1
    obtain ⟨-, fb, hfb, -⟩ := hRSP
    obtain ⟨hle, -⟩ := hR1R.2.2.1
    have hzO : scaledBoundary P.chart P.boundaryScale b ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hfb b ▸ (fb b).2
    have hzR : scaledBoundary P.chart P.boundaryScale b ∈ P.chart.R := hle hzO
    have hpow : scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent ∈ chartIntersectBase P.chart := by
      apply (hOsh _).mp
      refine ⟨pow_mem hzO _, ?_⟩
      rw [← laurentMonomial_nsmul_single]
      exact (hKiff _).mpr (hNM _)
    have e : P.sliceScaledBoundary jH b ^ P.gradingExponent = jH ⟨scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent, pow_mem hzR _⟩ := by
      simp only [SliceChoices.sliceScaledBoundary, SliceChoices.sliceMapExtendByZero, dif_pos hzR]
      rw [← map_pow]
      rfl
    rw [e]
    exact Subalgebra.mem_map.mpr ⟨_, hpow, rfl⟩

  have hfrac : ∀ x ∈ P.sliceField jH, ∃ a ∈ P.sliceAffineRing jH, ∃ b ∈ P.sliceAffineRing jH, b ≠ 0 ∧ x = a / b := by
    have hle : P.sliceField jH ≤ fractionIntermediateField (P.sliceAffineRing jH) := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro w hw
      have hw' : w ∈ localizationAt (P.sliceAffineRing jH) M := by rw [← hOH]; exact hw
      have hl : localizationAt (P.sliceAffineRing jH) M ≤ (fractionIntermediateField (P.sliceAffineRing jH)).toSubalgebra := by
        apply Algebra.adjoin_le
        rintro _ ⟨a, b, hb, rfl⟩
        refine ⟨a, a.2, b, b.2, ?_, rfl⟩
        intro h0
        apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]
        exact M.zero_mem
      exact hl hw'
    intro x hx
    exact hle hx

  have hC : SliceDataHypotheses k Ω n ρ P jH cmp Vh uth epsh := ⟨hP', hGG', hS, hcmp, hVh, huth, heps⟩
  have hQ : PrimeAndResidueOnSliceAlgebra P jH cmp Vh uth epsh qA ρH := ⟨RingHom.ker_isPrime _, hq, hrel⟩
  obtain ⟨hMx, hGGt⟩ := hVG n ρ E D P EH jH cmp Vh uth epsh qA ρH hC hQ
  have hVGw : IsWeaklyVeryGood (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceAffineRing jH) qA) (fun i => P.sliceScaledBoundary jH (.inr i) ^ P.gradingExponent)
      (fun i => P.sliceScaledBoundary jH (.inr i)) P.gradingExponent := ⟨⟨hR1.1, fun i => hzpow (.inr i), fun _ => rfl, hMx⟩, hGGt⟩
  have hAK : ((P.sliceAffineRing jH : Subalgebra k EH) : Set EH) ⊆ P.sliceField jH := fun x hx => hx.2
  obtain ⟨ups, n', hn', hups, hW, hNorm⟩ :=
    hR EH (P.sliceField jH) (P.sliceAffineRing jH) qA hS.1 hS.2.2 hAK hAfg hAn hfrac hQ.1 D.numBoundary P.gradingExponent _ _ hVGw.1
  have hGGn := hGG EH (P.sliceField jH) (P.sliceFoliation jH) (P.sliceAffineRing jH) qA hS.1 hS.2.2 hAK hAfg hAn hfrac hQ.1 D.numBoundary P.gradingExponent _ _ ups n'
    hVGw hn' hups hW
  have hVal := hV n ρ E D P EH jH cmp Vh uth epsh qA ρH hC hQ
  dsimp only at hVal
  obtain ⟨hnt, hGam, hres⟩ := hVal
  have hint : ∀ a, ‖ρH a‖ ≤ 1 := by
    intro a
    obtain ⟨z, -, he⟩ := hrel a
    rw [← he]
    exact norm_epsh_le_one P hSH.isOfRationalType.1 cmp hcmp epsh heps _
  have hvD : D.IsValidWithoutDensity n ρ := hSH.satisfiesConditionsWithoutDensity
  refine ⟨qA, ρH, hQ.1, hq, hrel, fun i => hzpow (.inl i), hVGw, ups, n', hn', hups, ?_⟩
  intro Mon Pos Div hMon hPos hDiv
  refine ⟨{ toIsValidWithoutGoodOrDensity := ?_, isFreeStronglyGoodAfterKummer := hGGn }, hGam, hres⟩
  exact
    { isAlgClosed := hS.1
      isAlgebraic := hS.2.2
      K_fg := hKfg
      trdeg_eq := htr
      finrank_F := hFrank
      F_lie_closed := hFinv
      A_subset_K := fun x hx => hx.2
      A_fg := hAfg
      K_eq_fractions := hfrac
      A_isIntegrallyClosed := hAn
      supportPrime_isPrime := hQ.1
      isWeakKummerData := hW
      isNormalized := hNorm
      ker_ρ := rfl
      norm_le_one := hint
      norm_algebraMap_eq_one := hvD.norm_algebraMap_eq_one
      exists_norm_ne_one := hnt
      algClosedΩ := hvD.algClosedΩ
      completeSpace := hvD.completeSpace
      monomials_not_mem_supportPrime := hMon
      positiveValues_mem_divisibleValueGroup := fun γ hγ => ⟨hGam ▸ (hPos γ hγ).1, (hPos γ hγ).2⟩
      divisorEquations_mem_supportPrime := hDiv }

end Main

end

end Foliation.AllRanks.Local.Slicing
