import Foliation.Curves.GlobalStep.NormalisedBlowupPreGood
import Foliation.Curves.GlobalStep.KummerChartStatements
import Foliation.Curves.GlobalStep.LocalEquationUnits
import Foliation.Curves.GlobalStep.KummerCoverDerivation
import Foliation.Curves.GlobalStep.PreGoodOpenSets

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem localEquationsDifferByUnit : LocalEquationsDifferByUnit.{u} := by
  intro k K _ _ _ _ D X W hX hW R hR m m' G G' hm hm' hG hG'
  have h1 : IsDeltaLocalEquation D X W (m' * m) R (G ^ m') := isDeltaLocalEquation_pow_index_mul hm hG
  have h2 : IsDeltaLocalEquation D X W (m' * m) R (G' ^ m) := by rw [mul_comm]; exact isDeltaLocalEquation_pow_index_mul hm' hG'
  obtain ⟨ha, hb⟩ := isDeltaLocalEquation_ratio_isUnit hX hW (Nat.mul_pos hm' hm) hR h1 h2
  refine ⟨ha, div_ne_zero (pow_ne_zero _ hG.1) (pow_ne_zero _ hG'.1), ?_⟩
  rw [inv_div]; exact hb

theorem blowupOfInvariantIdealPreGood_of_chartIdealCentreExtends (hCE : ChartIdealCentreExtends.{u}) : BlowupOfInvariantIdealPreGood.{u} :=
  blowupOfInvariantIdealPreGood_of_rootScaledDerivationPreservesKummerNormalisation_of_preGoodOfOrderBoundsOnDivisor hCE rootScaledDerivationPreservesKummerNormalisation localEquationsDifferByUnit preGoodOfOrderBoundsOnDivisor

def ExistsChartInNeighborhood : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ R ∈ V, ∀ U : Model k K, IsOpenSubspace U W → R ∈ U → U ⊆ V →
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
        (ch : KummerChart D X W V L), R ∈ spec ch.A ∧ spec ch.A ⊆ U

theorem existsChartInNeighborhood_of_spread (hSp : ChartsWithGeneratorCover.{u}) (hEx : KummerChartExists.{u}) : ExistsChartInNeighborhood.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV R hR U hU hRU hUV
  obtain ⟨-, m0, hm0, hEq0, hLV⟩ := hV
  have hVU : IsPreGood D X W U := ⟨hU, m0, hm0, fun R h => hEq0 R (hUV h),
    fun μ hμ R h => hLV μ hμ R (hUV h)⟩
  obtain ⟨A, hA, hRA, hAU, ⟨l, hl⟩, G, hG⟩ :=
    hSp k K D X W U hX hW hVU m0 hm0 (fun R h => hEq0 R (hUV h)) R hRU
  obtain ⟨L, i1, i2, i3, i4, ch, hchA, -⟩ := hEx k K D X W V A hA (hAU.trans hUV) l hl m0 hm0 G hG 0
    (fun i => i.elim0) (fun i => i.elim0) (fun _ _ _ _ i => i.elim0)
  exact ⟨L, i1, i2, i3, i4, ch, hchA ▸ hRA, hchA ▸ hAU⟩

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem mem_nonUnits_localizationAt_iff {A : Subalgebra k L} {q : Ideal A} (hq : q.IsPrime) (a : A) :
    (a : L) ∈ nonUnits (localizationAt A q) ↔ a ∈ q := by
  have haR : (a : L) ∈ localizationAt A q := le_localizationAt A q a.2
  constructor
  · intro h
    by_contra ha
    apply h.2
    have ha0 : (a : L) ≠ 0 := by
      intro h0; apply ha; rw [show a = 0 from Subtype.ext h0]; exact q.zero_mem
    exact ⟨haR, ha0, Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)⟩
  · intro ha
    refine ⟨haR, fun hu => ?_⟩
    obtain ⟨-, ha0, hinv⟩ := hu
    rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hq] at hinv
    obtain ⟨x, s, hs, hxs⟩ := hinv
    have hs0 : (s : L) ≠ 0 := by
      intro h0; apply hs; rw [show s = 0 from Subtype.ext h0]; exact q.zero_mem
    have e1 : (a : L)⁻¹ * s = x := by rw [hxs, div_mul_cancel₀ _ hs0]
    have e2 : (s : L) = a * x := by rw [← e1, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    have : s = a * x := Subtype.ext (by rw [Subalgebra.coe_mul]; exact e2)
    exact hs (this ▸ q.mul_mem_right x ha)

end

theorem isInvariant_of_principal (hCh : ExistsChartInNeighborhood.{u}) {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    {D : Derivation k K K} {X W V : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    {c : IdealSheaf k K} (hc : IsCosupportedInNonGoodLocus D X V c) (hp : ∀ R ∈ V, IsPrincipalAt c R) : IsInvariantIdeal D X W V c := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  rw [isInvariant_iff_isInvariantIdealExponentOne]
  intro R hR

  obtain ⟨A0, hA0, hRA0, hA0V⟩ := hV.1.2 R hR
  obtain ⟨S, hSfin, hSA, ⟨s0, hs0S, hs00⟩, hSgen⟩ := hc.1 A0 hA0 hA0V
  obtain ⟨g, hg⟩ := hp R hR
  have hRloc : IsLocalSubalgebra R := (hb.spec_iff.1 hRA0).1
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 : s0 ∈ c R := by rw [hSgen R hRA0]; exact Submodule.subset_span hs0S
    rw [hg] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    rw [smul_zero] at ha; exact hs00 ha.symm
  obtain ⟨f, hfS, hf0, hfspan⟩ := hb.gen_of_princ hRloc hg0 (by rw [← hSgen R hRA0, hg])
  have hr : ∀ s ∈ S, ∃ r ∈ R, s = r * f := by
    intro s hs
    have h1 : s ∈ spanIn R {f} := by rw [← hfspan]; exact Submodule.subset_span hs
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨r, r.2, by rw [← hr, Subalgebra.smul_def, smul_eq_mul]⟩
  choose! r hrR hrs using hr
  obtain ⟨h0, hhA, hhU, hT⟩ := hb.spread hRA0 (hSfin.image r) (by rintro _ ⟨s, hs, rfl⟩; exact hrR s hs)
  obtain ⟨hAc, hspecA⟩ := hb.away_chart hA0 hhA hhU.2.1
  have hRA : R ∈ spec (away A0 h0) := by rw [hspecA]; exact ⟨hRA0, hhU⟩
  have hAsub : spec (away A0 h0) ⊆ spec A0 := by rw [hspecA]; exact fun R' h => h.1
  have hUopen : IsOpenSubspace (spec (away A0 h0)) W :=
    ⟨fun R' h => hV.1.1 (hA0V (hAsub h)), fun R' h => ⟨away A0 h0, hAc, h, subset_rfl⟩⟩
  have hA0le : A0 ≤ away A0 h0 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hcf : ∀ R' ∈ spec (away A0 h0), c R' = spanIn R' {f} := by
    intro R' hR'
    rw [hSgen R' (hAsub hR')]
    have hAR' : away A0 h0 ≤ R' := (hb.spec_iff.1 hR').2.1
    have e : Submodule.span R' S = Submodule.span R' {f} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro s hs
        rw [hrs s hs]
        have hrs' : r s ∈ R' := hAR' (hT ⟨s, hs, rfl⟩)
        have : r s * f = (⟨r s, hrs'⟩ : R') • f := by rw [Subalgebra.smul_def, smul_eq_mul]
        rw [SetLike.mem_coe, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact Submodule.span_mono (Set.singleton_subset_iff.2 hfS)
    unfold spanIn; rw [e]

  obtain ⟨L, _, _, _, _, ch, hRch, hchA⟩ :=
    hCh k K D X W V hX hW hV R hR (spec (away A0 h0)) hUopen hRA (fun R' h => hA0V (hAsub h))
  have hchf : ∀ R' ∈ spec ch.A, c R' = spanIn R' {f} := fun R' h => hcf R' (hchA h)
  have hfch : f ∈ ch.A := hb.mem_local.2 (fun R' hR' =>
    (hb.spec_iff.1 (hchA hR')).2.1 (hA0le (hSA hfS)))
  have hL := rootScaledDerivationPreservesKummerNormalisation k K D X W V hX.1 hX.2.2.1 hW hV ch.A ch.isChart ch.spec_subset ch.l ch.isGeneratorAt ch.m ch.G ch.m_pos ch.isDeltaLocalEquation
    ch.r ch.T ch.T_ne_zero ch.T_isUnit_off_nonGoodLocus L ch.g ch.t ch.g_pow ch.t_pow ch.adjoin_eq_top ch.δ ch.δ_eq ch.A' ch.A'_eq
  have hint : ∀ a : ch.A, algebraMap ch.A L a ∈ ch.A' := by
    intro a; rw [← SetLike.mem_coe, ch.A'_eq]; exact isIntegral_algebraMap
  have hintK : ∀ a ∈ ch.A, algebraMap K L a ∈ ch.A' := fun a ha => hint ⟨a, ha⟩
  let φ : ch.A →+* ch.A' := (algebraMap ch.A L).codRestrict ch.A' hint
  have hφ : ∀ a : ch.A, ((φ a : ch.A') : L) = algebraMap K L a := fun a => rfl

  have hF0 : algebraMap K L f ≠ 0 := (map_ne_zero _).2 hf0
  have hδf := hL.2 (algebraMap K L f) hF0 (by
    intro P hP _ hZ
    haveI := hP
    let q : Ideal ch.A := P.comap φ
    have hq : q.IsPrime := Ideal.comap_isPrime φ P
    have hR0 : localizationAt ch.A q ∈ spec ch.A := ⟨q, hq, rfl⟩
    have hcond : ∀ a : ch.A, (a : K) ∈ nonUnits (localizationAt ch.A q) ↔ ∃ b : ch.A', (b : L) = algebraMap K L a ∧ b ∈ P := by
      intro a
      rw [mem_nonUnits_localizationAt_iff hq a]
      constructor
      · intro ha; exact ⟨φ a, rfl, ha⟩
      · rintro ⟨b, hb, hbP⟩
        have : b = φ a := Subtype.ext hb
        show φ a ∈ P
        rw [← this]; exact hbP
    have hnZ := hZ _ hR0 hcond
    have hR0V : localizationAt ch.A q ∈ V := ch.spec_subset hR0
    have hR0W : localizationAt ch.A q ∈ W := hV.1.1 hR0V
    obtain ⟨R00, hR00, hd⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hR0W
    have hlc : InLogCanonicalLocus k D R00 := by
      by_contra hn; exact hnZ ⟨hR0W, R00, hR00, hd, hn⟩
    have hπ : (1 : K) ∈ nonGoodLocusIdeal D X R00 := by
      by_contra hn; exact ((hX.2.2.1 R00 hR00).2 hn) hlc
    have hpw : (1 : K) ∈ nonGoodIdealPullback D X (localizationAt ch.A q) := Submodule.subset_span ⟨R00, hR00, hd, hπ⟩
    have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.1.2 R hR⟩
    obtain ⟨-, hcspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hVV hc.1 hR0V
    obtain ⟨-, n, hn⟩ := hc.2 _ hR0V hpw
    rw [one_pow, hcspan, hchf _ hR0] at hn
    obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 hn
    rw [Subalgebra.smul_def, smul_eq_mul] at hρ
    have hfinv : f⁻¹ ∈ localizationAt ch.A q := by
      have : f⁻¹ = ρ := (eq_inv_of_mul_eq_one_left hρ).symm
      rw [this]; exact ρ.2
    rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hq] at hfinv
    obtain ⟨x, s, hs, hxs⟩ := hfinv
    refine ⟨le_localizationAt ch.A' P (hintK f hfch), ?_⟩
    have hsP : φ s ∉ P := hs
    have e : (algebraMap K L f)⁻¹ = algebraMap K L x * ((φ s : ch.A') : L)⁻¹ := by
      rw [hφ, ← map_inv₀, hxs, map_div₀, div_eq_mul_inv]
    rw [e]
    exact Subalgebra.mul_mem _ (le_localizationAt ch.A' P (hintK x x.2))
      (Algebra.subset_adjoin (Or.inr ⟨φ s, hsP, rfl⟩)))

  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ch, hRch, ch.extendIdeal c, ?_, by unfold PowSameIntegralClosure; rw [pow_one]⟩
  have hfsec : f ∈ sections ch.A c := ⟨hfch, fun R' hR' => by rw [hchf R' hR']; exact Submodule.subset_span rfl⟩
  have hFmem : (⟨algebraMap K L f, hintK f hfch⟩ : ch.A') ∈ ch.extendIdeal c := Ideal.subset_span ⟨f, hfsec, rfl⟩
  have hform : ∀ z ∈ ch.extendIdeal c, ∃ w ∈ ch.A', (z : L) = algebraMap K L f * w := by
    intro z hz
    refine Submodule.span_induction (p := fun (z : ch.A') _ => ∃ w ∈ ch.A', (z : L) = algebraMap K L f * w) ?_ ?_ ?_ ?_ hz
    · rintro y ⟨x, hx, hy⟩
      have hxf : x / f ∈ ch.A := hb.mem_local.2 (fun R' hR' => by
        have h1 := hx.2 R' hR'
        rw [hchf R' hR'] at h1
        obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 h1
        rw [Subalgebra.smul_def, smul_eq_mul] at hρ
        rw [← hρ, mul_div_assoc, div_self hf0, mul_one]; exact ρ.2)
      refine ⟨algebraMap K L (x / f), hintK _ hxf, ?_⟩
      rw [hy, ← map_mul, mul_div_cancel₀ _ hf0]
    · exact ⟨0, ch.A'.zero_mem, by simp⟩
    · rintro a b - - ⟨w1, hw1, e1⟩ ⟨w2, hw2, e2⟩
      exact ⟨w1 + w2, ch.A'.add_mem hw1 hw2, by rw [Subalgebra.coe_add, e1, e2]; ring⟩
    · rintro a b - ⟨w, hw, e⟩
      exact ⟨a * w, ch.A'.mul_mem a.2 hw, by rw [smul_eq_mul, Subalgebra.coe_mul, e]; ring⟩
  intro z hz
  obtain ⟨w, hw, e⟩ := hform z hz
  set F := algebraMap K L f
  have hy : w * (ch.δ F / F) + ch.δ w ∈ ch.A' := ch.A'.add_mem (ch.A'.mul_mem hw hδf) (hL.1 w hw)
  refine ⟨⟨F, hintK f hfch⟩ * ⟨_, hy⟩, Ideal.mul_mem_right _ _ hFmem, ?_⟩
  rw [e, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end Foliation.Curves.GlobalStep
