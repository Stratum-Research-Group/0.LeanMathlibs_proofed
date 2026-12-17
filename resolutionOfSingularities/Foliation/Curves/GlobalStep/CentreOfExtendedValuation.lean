import Foliation.Curves.GlobalStep.HeightOneValuationExtension
import Foliation.Curves.GlobalStep.BlowupInequalityAtDivisor

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem mem_of_isIntegral_of_normal {O : Subalgebra k L} (hN : IsNormal O) {R : Type u} [CommRing R] [Algebra R L] (φ : R →+* O)
    (hφ : ∀ r, (φ r : L) = algebraMap R L r) {x : L} (hx : IsIntegral R x) : x ∈ O :=
  hN x (isIntegral_of_ringHom_compatible φ hφ hx)

def posValueIdeal' (A : Subalgebra k L) (μ : AddValuation L (WithTop ℤ)) (hA : ∀ a : A, 0 ≤ μ (a : L)) : Ideal A where
  carrier := {y | 0 < μ (y : L)}
  add_mem' := fun {a b} ha hb => lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add μ _ _)
  zero_mem' := by
    show 0 < μ ((0 : A) : L); rw [Subalgebra.coe_zero, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
  smul_mem' := fun c {y} hy => by
    show 0 < μ ((c * y : A) : L)
    rw [Subalgebra.coe_mul, AddValuation.map_mul]
    exact lt_of_lt_of_le hy (le_add_of_nonneg_left (hA c))

theorem posValueIdeal'_isPrime (A : Subalgebra k L) (μ : AddValuation L (WithTop ℤ)) (hA : ∀ a : A, 0 ≤ μ (a : L)) :
    (posValueIdeal' A μ hA).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · intro h
    have : (1 : A) ∈ posValueIdeal' A μ hA := by rw [h]; trivial
    change 0 < μ ((1 : A) : L) at this
    rw [Subalgebra.coe_one, AddValuation.map_one] at this
    exact lt_irrefl _ this
  · change 0 < μ ((a * b : A) : L) at hab
    rw [Subalgebra.coe_mul, AddValuation.map_mul] at hab
    by_contra hne
    push Not at hne
    obtain ⟨ha, hb⟩ := hne
    change ¬ 0 < μ (a : L) at ha
    change ¬ 0 < μ (b : L) at hb
    rw [not_lt] at ha hb
    have ha0 := le_antisymm ha (hA a)
    have hb0 := le_antisymm hb (hA b)
    rw [ha0, hb0, add_zero] at hab
    exact lt_irrefl _ hab

theorem inv_mem_localizationAt_of_valuation_eq_zero {A : Subalgebra k L} {P : Ideal A} (hP : P.IsPrime) (μ : AddValuation L (WithTop ℤ))
    (hPμ : ∀ a : A, a ∈ P ↔ 0 < μ (a : L)) (hA : ∀ a : A, 0 ≤ μ (a : L)) {b : L} (hb : b ∈ localizationAt A P)
    (hb0 : μ b = 0) : b⁻¹ ∈ localizationAt A P := by
  obtain ⟨a2, b2, hb2, rfl⟩ := (mem_localizationAt_iff_exists_div hP _).1 hb
  have hb2v : μ (b2 : L) = 0 := le_antisymm (not_lt.1 (fun h => hb2 ((hPμ b2).2 h))) (hA b2)
  have hb20 := coe_ne_zero_of_not_mem_prime hb2
  have e1 : (a2 : L) / b2 * b2 = a2 := div_mul_cancel₀ _ hb20
  have hav : μ (a2 : L) = 0 := by
    have := congrArg μ e1; rw [AddValuation.map_mul, hb0, hb2v, add_zero] at this; exact this.symm
  have ha2 : a2 ∉ P := by rw [hPμ, hav]; exact lt_irrefl 0
  rw [mem_localizationAt_iff_exists_div hP]; exact ⟨b2, a2, ha2, by rw [inv_div]⟩

theorem mem_normalize_iff_isIntegral {B : Subalgebra k L} {x : L} : x ∈ normalization B ↔ IsIntegral B x := by
  constructor
  · intro h
    exact (Algebra.adjoin_le (S := (integralClosure B L).restrictScalars k) (fun y hy => hy)) h
  · intro h; exact Algebra.subset_adjoin h

theorem mem_normalize_of_mem {B : Subalgebra k L} {x : L} (h : x ∈ B) : x ∈ normalization B :=
  mem_normalize_iff_isIntegral.2 (isIntegral_algebraMap (R := B) (A := L) (x := ⟨x, h⟩))

end

end

theorem chartIdealCentreExtends : ChartIdealCentreExtends.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV c hc L _ _ _ _ ch c' hsame E hE hEV hAE ν hν
  have hIP : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k

  have hgint : ∀ x ∈ insert ch.g (Set.range ch.t), IsIntegral K x := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.g_pow]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.t_pow]; exact isIntegral_algebraMap)
  haveI : FiniteDimensional K L := by
    have h := IntermediateField.finiteDimensional_adjoin hgint
    rw [ch.adjoin_eq_top] at h
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hA'c : IsAffineChart ch.A' := isChart_integralClosure_of_finite ch.A ch.isChart (insert ch.g (Set.range ch.t))
    ((Set.finite_range _).insert _) (fun z hz => (hgint z hz).isAlgebraic) ch.adjoin_eq_top ch.A' ch.A'_eq
  have hmemA' : ∀ x, x ∈ ch.A' ↔ IsIntegral ch.A x := fun x => by rw [← SetLike.mem_coe, ch.A'_eq]; rfl
  have hAA' : ∀ a ∈ ch.A, algebraMap K L a ∈ ch.A' := fun a ha =>
    (hmemA' _).2 (isIntegral_algebraMap (R := ch.A) (A := L) (x := ⟨a, ha⟩))

  obtain ⟨J, hJ, -, hWJ, -⟩ := hW
  have hWv : IsNormalVariety W := by rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hX.1 hJ).1
  have hVv : IsNormalVariety V := (isVarietyOfIsOpen k) K V W hWv hV.1 ⟨⊤, ch.spec_subset (hb.top ch.isChart.2.1)⟩

  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hc.1 ch.A ch.isChart ch.spec_subset
  have hgen : IsGeneratedOn ch.A c S := ⟨hSA, hSgen⟩
  obtain ⟨s, hsS, hs0, hEC⟩ := ((ChartProperties.normalizedBlowupChartDescription k).charts hVv ch.spec_subset hgen).1 ⟨hEV, hAE⟩
  have hCc : IsAffineChart (normalizedBlowupChart ch.A S s) := ((ChartProperties.normalizedBlowupChartDescription k).blc_chart ch.isChart hSfin).1
  obtain ⟨q, hq, rfl⟩ := hEC
  have hq1 : q.height = 1 := by
    letI : Algebra (normalizedBlowupChart ch.A S s) (localizationAt (normalizedBlowupChart ch.A S s) q) :=
      (Subalgebra.inclusion (le_localizationAt (normalizedBlowupChart ch.A S s) q)).toRingHom.toAlgebra
    have hl := Localizations.isLocalizationAtPrime_localizationAt hq (le_localizationAt (normalizedBlowupChart ch.A S s) q)
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height q (localizationAt (normalizedBlowupChart ch.A S s) q)
    rw [hE.2] at h1
    exact_mod_cast h1.symm
  have hadjC : Algebra.adjoin k ((ch.A : Set K) ∪ (fun f => f / s) '' S) ≤ normalizedBlowupChart ch.A S s :=
    fun y hy => mem_normalize_of_mem hy
  have hAC : ch.A ≤ normalizedBlowupChart ch.A S s := fun a ha => hadjC (Algebra.subset_adjoin (Or.inl ha))
  have hCE : normalizedBlowupChart ch.A S s ≤ localizationAt (normalizedBlowupChart ch.A S s) q := le_localizationAt _ q

  obtain ⟨μ, n, hn, hres, hC'⟩ := exists_extension_heightOne_prime_normalisation (L := L) (normalizedBlowupChart ch.A S s) hCc q hq1 ν hν
  let C'' : Subalgebra k L := (integralClosure (normalizedBlowupChart ch.A S s) L).restrictScalars k
  obtain ⟨hC''c, P1, hP1, hP11, hP1mem, hμ⟩ := hC' C'' rfl
  have hO : ∀ x, x ∈ localizationAt C'' P1 ↔ 0 ≤ μ x := fun x => by rw [← SetLike.mem_coe, ← hμ.1]; rfl
  obtain ⟨-, hON, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint (⟨C'', hC''c, P1, hP1, rfl⟩ : IsPoint (localizationAt C'' P1))
  have hCC'' : ∀ y ∈ normalizedBlowupChart ch.A S s, algebraMap K L y ∈ C'' := fun y hy =>
    isIntegral_algebraMap (R := normalizedBlowupChart ch.A S s) (A := L) (x := ⟨y, hy⟩)

  have hAO : ∀ x ∈ ch.A', 0 ≤ μ x := by
    intro x hx
    let φA : ch.A →+* localizationAt C'' P1 := RingHom.codRestrict ((algebraMap K L).comp ch.A.val.toRingHom)
      (localizationAt C'' P1) (fun a => le_localizationAt C'' P1 (hCC'' _ (hAC a.2)))
    exact (hO x).1 (mem_of_isIntegral_of_normal hON φA (fun r => rfl) ((hmemA' x).1 hx))
  refine ⟨μ, n, hn, hres, hAO, ?_⟩
  intro e he he0 hmin
  have heA' : e ∈ ch.A' := by obtain ⟨y, -, rfl⟩ := he; exact y.2
  obtain ⟨te, hte⟩ := exists_int_val_eq_of_ne_zero μ he0

  set Bq := Algebra.adjoin k ((ch.A' : Set L) ∪ {y | ∃ x ∈ idealCarrier c', y = x / e}) with hBq
  have hA'Bq : ch.A' ≤ Bq := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hdivBq : ∀ x ∈ idealCarrier c', x / e ∈ Bq := fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hBqO : Bq ≤ localizationAt C'' P1 := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact (hO y).2 (hAO y hy)
    · refine (hO _).2 ?_
      by_cases hx0 : x = 0
      · rw [hx0, zero_div, AddValuation.map_zero]; exact le_top
      obtain ⟨tx, htx⟩ := exists_int_val_eq_of_ne_zero μ hx0
      obtain ⟨w, hw⟩ := exists_int_val_eq_of_ne_zero μ (div_ne_zero hx0 he0)
      have e1 : x / e * e = x := div_mul_cancel₀ _ he0
      have := congrArg μ e1
      rw [AddValuation.map_mul, hw, hte, htx, ← WithTop.coe_add, WithTop.coe_inj] at this
      have h2 := hmin x hx
      rw [hte, htx, WithTop.coe_le_coe] at h2
      rw [hw]; exact_mod_cast (show (0 : ℤ) ≤ w by omega)

  obtain ⟨hA'n, -, -, -⟩ := Localizations.isNoetherian_isNormal_finiteType_of_isChart hA'c
  haveI := hA'n
  have hA'fg := hA'c.1
  have hA'fr := hA'c.2.1
  obtain ⟨t, ht⟩ := hA'fg
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian c' : c'.FG)
  set Gs : Set L := (t : Set L) ∪ (fun x : ch.A' => (x : L) / e) '' (T : Set ch.A') with hGs
  have hGfin : Gs.Finite := (Finset.finite_toSet t).union ((Finset.finite_toSet T).image _)
  have hBqeq : Bq = Algebra.adjoin k Gs := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨x, ⟨z, hz, rfl⟩, rfl⟩)
      · rw [← ht] at hy
        exact Algebra.adjoin_mono (Set.subset_union_left) hy
      · rw [← hT] at hz
        refine Submodule.span_induction (p := fun (z : ch.A') _ => (z : L) / e ∈ Algebra.adjoin k Gs)
          ?_ ?_ ?_ ?_ hz
        · intro z hz; exact Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩)
        · simp
        · intro a b _ _ ha hb; rw [Subalgebra.coe_add, add_div]; exact Subalgebra.add_mem _ ha hb
        · intro r a _ ha
          rw [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc]
          refine Subalgebra.mul_mem _ ?_ ha
          have hr : (r : L) ∈ Algebra.adjoin k (t : Set L) := by rw [ht]; exact r.2
          exact Algebra.adjoin_mono (Set.subset_union_left) hr
    · refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨x, hx, rfl⟩)
      · have : y ∈ Algebra.adjoin k (t : Set L) := Algebra.subset_adjoin hy
        rw [ht] at this; exact hA'Bq this
      · exact hdivBq _ ⟨x, (hT ▸ Ideal.subset_span hx : x ∈ c'), rfl⟩
  have hBqFG : Bq.FG := ⟨hGfin.toFinset, by rw [hGfin.coe_toFinset, hBqeq]⟩
  have hBqFrac : ∀ x : L, ∃ a ∈ Bq, ∃ b ∈ Bq, b ≠ 0 ∧ x = a / b := by
    intro x; obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hA'fr x; exact ⟨a, hA'Bq ha, b, hA'Bq hb', hb0, rfl⟩
  refine ⟨hBqFG, hBqFrac, fun A'' hA'' => ?_⟩
  have hmemA'' : ∀ x, x ∈ A'' ↔ IsIntegral Bq x := fun x => by rw [← SetLike.mem_coe, hA'']; rfl
  have hA''O : ∀ z : A'', 0 ≤ μ (z : L) := fun z =>
    (hO _).1 (mem_of_isIntegral_of_normal hON (Subalgebra.inclusion hBqO) (fun r => rfl) ((hmemA'' _).1 z.2))
  have hBqA'' : ∀ y ∈ Bq, y ∈ A'' := fun y hy => (hmemA'' y).2 (isIntegral_algebraMap (R := Bq) (A := L) (x := ⟨y, hy⟩))
  set P := posValueIdeal' A'' μ hA''O with hPdef
  have hP : P.IsPrime := posValueIdeal'_isPrime A'' μ hA''O
  have hPmem : ∀ a : A'', a ∈ P ↔ 0 < μ (a : L) := fun a => Iff.rfl
  have hA''c : IsAffineChart A'' := by
    have h := ((ChartProperties.normalizationFinite k) hBqFG hBqFrac).1
    have heq : normalization Bq = A'' := SetLike.ext (fun x => by rw [mem_normalize_iff_isIntegral, hmemA''])
    rwa [heq] at h
  obtain ⟨-, hO2N, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint (⟨A'', hA''c, P, hP, rfl⟩ : IsPoint (localizationAt A'' P))
  have hO2O : localizationAt A'' P ≤ localizationAt C'' P1 := by
    intro y hy
    obtain ⟨a, b, hb', rfl⟩ := (mem_localizationAt_iff_exists_div hP _).1 hy
    have hb0 : μ (b : L) = 0 := le_antisymm (not_lt.1 hb') (hA''O b)
    have hbne := coe_ne_zero_of_not_mem_prime hb'
    refine (hO _).2 ?_
    have e1 : (a : L) / b * b = a := div_mul_cancel₀ _ hbne
    have := congrArg μ e1
    rw [AddValuation.map_mul, hb0, add_zero] at this
    rw [this]; exact hA''O a

  have divE : ∀ x ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier c'), x / e ∈ A'' := by
    intro x hx
    refine (hmemA'' _).2 ((Localizations.isIntegral_iff_forall_isValuationSubalgebra k).2 (fun O' hO' hBO' => ?_))
    have hA'O' : ch.A' ≤ O' := le_trans hA'Bq hBO'
    have hx' := ((ChartProperties.integralClosureAxioms k).val).1 hx O' hO' hA'O'
    refine Submodule.span_induction (p := fun y _ => y / e ∈ O') ?_ ?_ ?_ ?_ hx'
    · intro y hy; exact hBO' (hdivBq y hy)
    · simp
    · intro a b _ _ ha hb; rw [add_div]; exact O'.add_mem ha hb
    · intro r y _ hy
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact O'.mul_mem r.2 hy

  have hsec : ∀ x ∈ S, x ∈ sections ch.A c := fun x hx =>
    ⟨hSA hx, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hx⟩
  have hS_icl : ∀ x ∈ S, algebraMap K L x ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier c') := by
    intro x hx
    have h2 : algebraMap K L x ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.extendIdeal c)) :=
      (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span ⟨⟨_, hAA' x (hSA hx)⟩, Ideal.subset_span ⟨x, hsec x hx, rfl⟩, rfl⟩)
    unfold PowSameIntegralClosure at hsame; rw [← hsame, pow_one] at h2; exact h2
  have hfs : ∀ f ∈ sections ch.A c, f / s ∈ localizationAt (normalizedBlowupChart ch.A S s) q := by
    intro f hf
    have hfS : f ∈ spanIn ch.A S := hb.span_local.2 (fun R hR => by rw [← hSgen R hR]; exact hf.2 R hR)
    refine Submodule.span_induction (p := fun y _ => y / s ∈ localizationAt (normalizedBlowupChart ch.A S s) q) ?_ ?_ ?_ ?_ hfS
    · intro y hy; exact hCE (hadjC (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
    · simp
    · intro a b _ _ ha hb; rw [add_div]; exact Subalgebra.add_mem _ ha hb
    · intro r y _ hy
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact Subalgebra.mul_mem _ (hCE (hAC r.2)) hy
  have hsA' := hAA' s (hSA hsS)
  have hs0L : algebraMap K L s ≠ 0 := (map_ne_zero _).2 hs0
  obtain ⟨ts, hts⟩ := exists_int_val_eq_of_ne_zero μ hs0L
  have hts0 : (0 : ℤ) ≤ ts := by have := hAO _ hsA'; rw [hts] at this; exact_mod_cast this
  have hfval : ∀ f ∈ sections ch.A c, (ts : WithTop ℤ) ≤ μ (algebraMap K L f) := by
    intro f hf
    have e1 : f = f / s * s := (div_mul_cancel₀ _ hs0).symm
    rw [e1, map_mul, AddValuation.map_mul, ← hts]
    have h0 : 0 ≤ μ (algebraMap K L (f / s)) := by
      rw [hres]; exact nsmul_nonneg ((mem_iff_val_nonneg hν _).1 (hfs f hf)) n
    exact le_add_of_nonneg_left h0
  have hext : ∀ x ∈ idealCarrier (ch.extendIdeal c), (ts : WithTop ℤ) ≤ μ x := by
    rintro x ⟨y, hy, rfl⟩
    unfold KummerChart.extendIdeal at hy
    refine Submodule.span_induction (p := fun (y : ch.A') _ => (ts : WithTop ℤ) ≤ μ (y : L)) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨f, hf, hz⟩; rw [hz]; exact hfval f hf
    · simp
    · intro a b _ _ ha hb
      simp only [Subalgebra.coe_add]
      exact le_trans (le_min ha hb) (AddValuation.map_add μ _ _)
    · intro r a _ ha
      rw [smul_eq_mul, Subalgebra.coe_mul, AddValuation.map_mul]
      exact le_add_of_nonneg_of_le (hAO _ r.2) ha
  have hse : μ (algebraMap K L s) ≤ μ e := by
    have h1 : e ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier c') := (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span he)
    have h2 : e ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.extendIdeal c)) := by
      unfold PowSameIntegralClosure at hsame; rw [← hsame, pow_one]; exact h1
    rw [hts]
    exact le_val_of_mem_icl μ hAO hts0 hext e h2

  have hsE : algebraMap K L s / e ∈ A'' := divE _ (hS_icl s hsS)
  have hsEv : μ (algebraMap K L s / e) = 0 := by
    obtain ⟨w, hw⟩ := exists_int_val_eq_of_ne_zero μ (div_ne_zero hs0L he0)
    have e1 : algebraMap K L s / e * e = algebraMap K L s := div_mul_cancel₀ _ he0
    have := congrArg μ e1
    rw [AddValuation.map_mul, hw, hte, hts, ← WithTop.coe_add, WithTop.coe_inj] at this
    have h2 := hse
    rw [hte, hts, WithTop.coe_le_coe] at h2
    have h3 := hA''O ⟨_, hsE⟩
    simp only at h3
    rw [hw] at h3 ⊢
    have : (0 : ℤ) ≤ w := by exact_mod_cast h3
    exact_mod_cast (show w = 0 by omega)
  have hes : e / algebraMap K L s ∈ localizationAt A'' P := by
    have := inv_mem_localizationAt_of_valuation_eq_zero hP μ hPmem hA''O (le_localizationAt A'' P hsE) hsEv
    rwa [inv_div] at this
  have hxs : ∀ x ∈ S, algebraMap K L x / algebraMap K L s ∈ localizationAt A'' P := by
    intro x hx
    have e1 : algebraMap K L x / algebraMap K L s = algebraMap K L x / e * (e / algebraMap K L s) := by
      field_simp
    rw [e1]
    exact Subalgebra.mul_mem _ (le_localizationAt A'' P (divE _ (hS_icl x hx))) hes

  have hadjO2 : ∀ y ∈ Algebra.adjoin k ((ch.A : Set K) ∪ (fun f => f / s) '' S), algebraMap K L y ∈ localizationAt A'' P := by
    intro y hy
    have hle : Algebra.adjoin k ((ch.A : Set K) ∪ (fun f => f / s) '' S) ≤
        (localizationAt A'' P).comap (IsScalarTower.toAlgHom k K L) := by
      refine Algebra.adjoin_le ?_
      rintro z (hz | ⟨x, hx, rfl⟩)
      · show algebraMap K L z ∈ localizationAt A'' P
        exact le_localizationAt A'' P (hBqA'' _ (hA'Bq (hAA' z hz)))
      · show algebraMap K L (x / s) ∈ localizationAt A'' P
        rw [map_div₀]; exact hxs x hx
    exact hle hy
  have hCO2 : ∀ y ∈ normalizedBlowupChart ch.A S s, algebraMap K L y ∈ localizationAt A'' P := by
    intro y hy
    have hint := mem_normalize_iff_isIntegral.1 hy
    let adj := Algebra.adjoin k ((ch.A : Set K) ∪ (fun f => f / s) '' S)
    let φ : adj →+* localizationAt A'' P := RingHom.codRestrict ((algebraMap K L).comp adj.val.toRingHom) (localizationAt A'' P)
      (fun a => hadjO2 a a.2)
    have h2 : IsIntegral (localizationAt A'' P) (algebraMap K L y) :=
      IsIntegral.map_of_comp_eq φ (algebraMap K L) (RingHom.ext (fun r => rfl)) hint
    exact hO2N _ h2
  have hC''O2 : ∀ z ∈ C'', z ∈ localizationAt A'' P := by
    intro z hz
    let φ : normalizedBlowupChart ch.A S s →+* localizationAt A'' P := RingHom.codRestrict ((algebraMap K L).comp (normalizedBlowupChart ch.A S s).val.toRingHom)
      (localizationAt A'' P) (fun a => hCO2 a a.2)
    exact mem_of_isIntegral_of_normal hO2N φ (fun r => rfl) hz
  have hOO2 : localizationAt C'' P1 ≤ localizationAt A'' P := by
    intro y hy
    obtain ⟨a, b, hb', rfl⟩ := (mem_localizationAt_iff_exists_div hP1 _).1 hy
    have hbv : μ (b : L) = 0 := normalisedVal_eq_zero_of_not_mem_prime hP1 hμ hb'
    have hbO2 := hC''O2 b b.2
    have hbi := inv_mem_localizationAt_of_valuation_eq_zero hP μ hPmem hA''O hbO2 hbv
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (hC''O2 a a.2) hbi
  have heq : localizationAt A'' P = localizationAt C'' P1 := le_antisymm hO2O hOO2

  have hPh : P.height = 1 := by
    letI : Algebra A'' (localizationAt A'' P) := (Subalgebra.inclusion (le_localizationAt A'' P)).toRingHom.toAlgebra
    have hl := Localizations.isLocalizationAtPrime_localizationAt hP (le_localizationAt A'' P)
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height P (localizationAt A'' P)
    letI : Algebra C'' (localizationAt C'' P1) := (Subalgebra.inclusion (le_localizationAt C'' P1)).toRingHom.toAlgebra
    have hl' := Localizations.isLocalizationAtPrime_localizationAt hP1 (le_localizationAt C'' P1)
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height P1 (localizationAt C'' P1)
    rw [hP11] at h2
    have h3 : ringKrullDim (localizationAt A'' P) = 1 := by rw [heq]; exact_mod_cast h2
    rw [h3] at h1
    exact_mod_cast h1.symm
  refine ⟨P, hP, hPh, hPmem, ?_⟩
  rw [localizationSet_eq_localizationAt hP]
  refine ⟨?_, hμ.2⟩
  rw [hμ.1, heq]

end Foliation.Curves.GlobalStep
