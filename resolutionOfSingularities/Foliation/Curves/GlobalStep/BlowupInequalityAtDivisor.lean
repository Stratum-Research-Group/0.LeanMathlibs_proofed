import Foliation.Curves.GlobalStep.IdealClosureToModel
import Foliation.Curves.GlobalStep.DerivationStableIdeals
import Foliation.Curves.GlobalStep.DivisorialOrdersAndGenerators
import Foliation.Curves.GlobalStep.PhiNonnegOnNormalisation
import Foliation.Curves.GlobalStep.PreGoodStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

def ChartIdealCentreExtends : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ c : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V c →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
      (c' : Ideal ch.A'), PowSameIntegralClosure ch.A' 1 c' (ch.extendIdeal c) →
    ∀ E : Subalgebra k K, IsPrimeDivisorPoint (normalizedBlowup W (extendByClosure V c)) E → E ∈ normalizedBlowup V c → ch.A ≤ E →
    ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
      ∃ (μ : AddValuation L (WithTop ℤ)) (n : ℕ), 0 < n ∧ (∀ f : K, μ (algebraMap K L f) = n • ν f) ∧
        (∀ x ∈ ch.A', 0 ≤ μ x) ∧
        ∀ e ∈ idealCarrier c', e ≠ 0 → (∀ x ∈ idealCarrier c', μ e ≤ μ x) →
          (Algebra.adjoin k ((ch.A' : Set L) ∪ {y | ∃ x ∈ idealCarrier c', y = x / e})).FG ∧
          (∀ x : L, ∃ a ∈ Algebra.adjoin k ((ch.A' : Set L) ∪ {y | ∃ x ∈ idealCarrier c', y = x / e}),
            ∃ b ∈ Algebra.adjoin k ((ch.A' : Set L) ∪ {y | ∃ x ∈ idealCarrier c', y = x / e}), b ≠ 0 ∧ x = a / b) ∧
          ∀ A'' : Subalgebra k L,
            (A'' : Set L) = {x | IsIntegral (Algebra.adjoin k ((ch.A' : Set L) ∪ {y | ∃ x ∈ idealCarrier c', y = x / e})) x} →
            ∃ P : Ideal A'', P.IsPrime ∧ P.height = 1 ∧ (∀ a : A'', a ∈ P ↔ 0 < μ (a : L)) ∧
              IsNormalizedValuationOf μ (localizationSet k A'' P)

def LocalEquationsDifferByUnit : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → ∀ R ∈ W, ∀ (m m' : ℕ) (G G' : K), 0 < m → 0 < m' →
      IsDeltaLocalEquation D X W m R G → IsDeltaLocalEquation D X W m' R G' → IsUnitIn R (G ^ m' / G' ^ m)

theorem le_nsmul_of_nonneg {a : WithTop ℤ} (h : 0 ≤ a) {n : ℕ} (hn : 0 < n) : a ≤ n • a := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [succ_nsmul]
  calc a = 0 + a := (zero_add a).symm
    _ ≤ n' • a + a := add_le_add (nsmul_nonneg h n') le_rfl

theorem derivation_mem_adjoin_quotients {k L : Type u} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L) (A' : Subalgebra k L)
    (I : Set L) {e : L} (he0 : e ≠ 0) (heI : e ∈ I) (hA : ∀ x ∈ A', δ x ∈ A') (hI : ∀ x ∈ I, δ x ∈ I) :
    ∀ b ∈ Algebra.adjoin k ((A' : Set L) ∪ {y | ∃ x ∈ I, y = x / e}),
      δ b ∈ Algebra.adjoin k ((A' : Set L) ∪ {y | ∃ x ∈ I, y = x / e}) := by
  have he_mem : ∀ x ∈ I, x / e ∈ Algebra.adjoin k ((A' : Set L) ∪ {y | ∃ x ∈ I, y = x / e}) :=
    fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hA_mem : ∀ x ∈ A', x ∈ Algebra.adjoin k ((A' : Set L) ∪ {y | ∃ x ∈ I, y = x / e}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨x, hx, rfl⟩
    · exact hA_mem _ (hA x hx)
    · have hq : δ (x / e) = δ x / e - (x / e) * (δ e / e) := by
        rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
      rw [hq]
      exact Subalgebra.sub_mem _ (he_mem _ (hI x hx)) (Subalgebra.mul_mem _ (he_mem x hx) (he_mem _ (hI e heI)))
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

theorem chart_phi_inequality_at_blowupDivisor (hCE : ChartIdealCentreExtends.{u}) (hL1 : RootScaledDerivationPreservesKummerNormalisation.{u})
    {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
    (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {c : IdealSheaf k K} (hc : IsCosupportedInNonGoodLocus D X V c)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
    (c' : Ideal ch.A') (hst : IsDerivationStable ch.δ c') (hsame : PowSameIntegralClosure ch.A' 1 c' (ch.extendIdeal c))
    {E : Subalgebra k K} (hE : IsPrimeDivisorPoint (normalizedBlowup W (extendByClosure V c)) E) (hEV : E ∈ normalizedBlowup V c)
    {R1 : Subalgebra k K} (hR1 : R1 ∈ spec ch.A) (hER1 : Dominates E R1) (h1 : (1 : K) ∉ c R1)
    {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) :
    ∀ f : K, f ≠ 0 → ch.m • ν f + ν ch.G ≤ ch.m • ν (ch.l * D f) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hAR1 : ch.A ≤ R1 := (hb.spec_iff.1 hR1).2.1
  have hAE : ch.A ≤ E := le_trans hAR1 hER1.1
  obtain ⟨μ, n, hn, hμν, hμA', hBq⟩ := hCE k K D X W V hX hW hV c hc L ch c' hsame E hE hEV hAE ν hν
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.1.2 R hR⟩
  have hR1V : R1 ∈ V := ch.spec_subset hR1
  obtain ⟨hcsub, hcspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hVV hc.1 hR1V

  have hνc : ∀ f ∈ c R1, (1 : WithTop ℤ) ≤ ν f := by
    intro f hf
    have hfR : f ∈ R1 := hcsub hf
    have hfE : f ∈ E := hER1.1 hfR
    by_cases hf0 : f = 0
    · rw [hf0, AddValuation.map_zero]; exact le_top
    have hnu : f ∈ nonUnits R1 := by
      refine ⟨hfR, fun hu => h1 ?_⟩
      obtain ⟨-, -, hfi⟩ := hu
      rw [← hcspan]
      have e1 : (1 : K) = (⟨f⁻¹, hfi⟩ : R1) • f := by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hf0).symm
      rw [e1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
    have hnuE := hER1.2 hnu
    have h0 : 0 ≤ ν f := (mem_iff_val_nonneg hν f).1 hfE
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hf0
    rw [ha] at h0 ⊢
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hnuE.2
      refine ⟨hfE, hf0, (mem_iff_val_nonneg hν _).2 ?_⟩
      rw [val_inv_eq_neg_intCast ν ha]; simp
    have : (0:ℤ) ≤ a := by exact_mod_cast h0
    exact_mod_cast (show (1:ℤ) ≤ a by omega)

  have hext : ∀ x ∈ idealCarrier (ch.extendIdeal c), ((1 : ℤ) : WithTop ℤ) ≤ μ x := by
    rintro x ⟨y, hy, rfl⟩
    unfold KummerChart.extendIdeal at hy
    refine Submodule.span_induction (p := fun (y : ch.A') _ => ((1 : ℤ) : WithTop ℤ) ≤ μ (y : L)) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨f, hf, hz⟩
      rw [hz, hμν]
      have h2 := hνc f (hf.2 R1 hR1)
      have h3 : 0 ≤ ν f := le_trans (by norm_num) h2
      rw [WithTop.coe_one]
      exact le_trans h2 (le_nsmul_of_nonneg h3 hn)
    · simp
    · intro a b _ _ ha hb
      simp only [Subalgebra.coe_add]
      exact le_trans (le_min ha hb) (AddValuation.map_add μ _ _)
    · intro r a _ ha
      rw [smul_eq_mul, Subalgebra.coe_mul, AddValuation.map_mul]
      calc ((1:ℤ) : WithTop ℤ) = 0 + ((1:ℤ) : WithTop ℤ) := by simp
        _ ≤ μ r + μ a := add_le_add (hμA' _ r.2) ha
  have hcicl : ∀ x ∈ idealCarrier c', x ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.extendIdeal c)) := by
    intro x hx
    have h2 : x ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (c' ^ 1)) := by
      rw [pow_one]; exact (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span hx)
    unfold PowSameIntegralClosure at hsame; rwa [hsame] at h2
  have hc'pos : ∀ x ∈ idealCarrier c', ((1:ℤ) : WithTop ℤ) ≤ μ x := fun x hx =>
    le_val_of_mem_icl μ hμA' (by norm_num) hext x (hcicl x hx)

  obtain ⟨S, -, hSA, ⟨s, hsS, hs0⟩, hSgen⟩ := hc.1 ch.A ch.isChart ch.spec_subset
  have hs_sec : s ∈ sections ch.A c := ⟨hSA hsS, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hsS⟩
  have hsA' : algebraMap K L s ∈ ch.A' := by
    rw [← SetLike.mem_coe, ch.A'_eq]
    exact (isIntegral_algebraMap (R := ch.A) (A := L) (x := ⟨s, hSA hsS⟩))
  have hex : ∃ x ∈ idealCarrier c', x ≠ 0 := by
    by_contra hne
    push Not at hne
    have hsicl : algebraMap K L s ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier c') := by
      have h2 : algebraMap K L s ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.extendIdeal c)) :=
        (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span ⟨⟨_, hsA'⟩, Ideal.subset_span ⟨s, hs_sec, rfl⟩, rfl⟩)
      unfold PowSameIntegralClosure at hsame; rw [← hsame, pow_one] at h2; exact h2
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hs0
    have ha0 : 0 ≤ a := by
      have := (mem_iff_val_nonneg hν s).1 (hAE (hSA hsS)); rw [ha] at this; exact_mod_cast this
    have := le_val_of_mem_icl μ hμA' (t := n * a + 1) (by positivity)
      (fun x hx => by rw [hne x hx, AddValuation.map_zero]; exact le_top) _ hsicl
    rw [hμν, ha, nsmul_intCast_eq_mul, WithTop.coe_le_coe] at this
    omega

  classical
  have hvals : ∃ v : ℕ, ∃ x ∈ idealCarrier c', x ≠ 0 ∧ μ x = (((v : ℕ) : ℤ) : WithTop ℤ) := by
    obtain ⟨x, hx, hx0⟩ := hex
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ hx0
    have h2 := hc'pos x hx
    rw [ha, WithTop.coe_le_coe] at h2
    exact ⟨a.toNat, x, hx, hx0, by rw [ha, Int.toNat_of_nonneg (show (0:ℤ) ≤ a by omega)]⟩
  obtain ⟨e, he, he0, hev⟩ := Nat.find_spec hvals
  have hmin : ∀ x ∈ idealCarrier c', μ e ≤ μ x := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, AddValuation.map_zero]; exact le_top
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ hx0
    have h2 := hc'pos x hx
    rw [ha, WithTop.coe_le_coe] at h2
    have h3 := Nat.find_min' hvals ⟨x, hx, hx0, by rw [ha, Int.toNat_of_nonneg (show (0:ℤ) ≤ a by omega)]⟩
    rw [hev, ha, WithTop.coe_le_coe]
    have : ((Nat.find hvals : ℕ) : ℤ) ≤ (a.toNat : ℤ) := by exact_mod_cast h3
    rw [Int.toNat_of_nonneg (show (0:ℤ) ≤ a by omega)] at this
    exact this
  obtain ⟨hFG, hfrac, hcen⟩ := hBq e he he0 hmin
  obtain ⟨P, hP, hPh, hPiff, hnorm⟩ := hcen ((integralClosure
    (Algebra.adjoin k ((ch.A' : Set L) ∪ {y | ∃ x ∈ idealCarrier c', y = x / e})) L).restrictScalars k) rfl

  have hδA' := (hL1 k K D X W V hX.1 hX.2.2.1 hW hV ch.A ch.isChart ch.spec_subset ch.l ch.isGeneratorAt ch.m ch.G ch.m_pos ch.isDeltaLocalEquation
    ch.r ch.T ch.T_ne_zero ch.T_isUnit_off_nonGoodLocus L ch.g ch.t ch.g_pow ch.t_pow ch.adjoin_eq_top ch.δ ch.δ_eq ch.A' ch.A'_eq).1
  have hδc : ∀ x ∈ idealCarrier c', ch.δ x ∈ idealCarrier c' := by
    rintro x ⟨y, hy, rfl⟩; obtain ⟨z, hz, hz'⟩ := hst y hy; exact ⟨z, hz, hz'⟩
  have heA' : e ∈ ch.A' := by obtain ⟨y, -, rfl⟩ := he; exact y.2
  have hδBq := derivation_mem_adjoin_quotients ch.δ ch.A' (idealCarrier c') he0 he hδA' hδc
  have he_mem : ∀ x ∈ idealCarrier c', x / e ∈ Algebra.adjoin k ((ch.A' : Set L) ∪ {y | ∃ x ∈ idealCarrier c', y = x / e}) :=
    fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hL3 := derivationOrderNonnegAtHeightOnePrimes k L _ hFG hfrac e (Algebra.subset_adjoin (Or.inl heA')) he0 ch.δ hδBq
    ⟨ch.δ e / e, he_mem _ (hδc e he), by field_simp⟩ _ rfl P hP hPh
    (fun a ha => (hPiff a).2 (by rw [ha]; exact lt_of_lt_of_le (by norm_num) (hc'pos e he))) μ
    (by unfold Statement.ProjectiveCoordinates.IsNormalizedValuationOf Statement.ProjectiveCoordinates.localizationSet
        unfold IsNormalizedValuationOf localizationSet at hnorm
        exact hnorm)

  intro f hf0
  have hm := ch.m_pos
  have hG0 : ch.G ≠ 0 := (ch.isDeltaLocalEquation R1 hR1).1
  have hg0 : ch.g ≠ 0 := by
    intro h
    have h2 := ch.g_pow
    rw [h, zero_pow hm.ne'] at h2
    exact hG0 ((map_eq_zero (algebraMap K L)).1 h2.symm)
  by_cases hD : ch.l * D f = 0
  · rw [hD, AddValuation.map_zero, nsmul_top_of_pos hm]; exact le_top
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hf0
  obtain ⟨b, hbv⟩ := exists_int_val_eq_of_ne_zero ν hD
  obtain ⟨d, hd⟩ := exists_int_val_eq_of_ne_zero ν hG0
  obtain ⟨γ, hγ⟩ := exists_int_val_eq_of_ne_zero μ hg0
  have hmain := hL3 (algebraMap K L f) ((map_ne_zero _).2 hf0)
  rw [ch.δ_eq f, AddValuation.map_mul, val_inv_eq_neg_intCast μ hγ, hμν, hμν, ha, hbv, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul,
    ← WithTop.coe_add, WithTop.coe_le_coe] at hmain
  have hgm : ch.m • μ ch.g = n • ν ch.G := by rw [← AddValuation.map_pow, ch.g_pow, hμν]
  rw [hγ, hd, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, WithTop.coe_inj] at hgm
  rw [ha, hd, hbv, nsmul_intCast_add_intCast, nsmul_intCast_eq_mul, WithTop.coe_le_coe]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hm' : (0 : ℤ) ≤ ch.m := by positivity
  have h3 : (n : ℤ) * (ch.m * a + d) ≤ n * (ch.m * b) := by nlinarith
  exact le_of_mul_le_mul_left h3 hn'

end Foliation.Curves.GlobalStep
