import Foliation.Curves.GlobalStep.JoinValuationInequalityOnRootCover
import Foliation.Curves.GlobalStep.RootCoverDerivation
import Foliation.Curves.GlobalStep.JoinChartsAtPrimeDivisor

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

namespace JoinDatum
section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (d : JoinDatum k K)

omit [CharZero k] in

theorem val_eq_of_div_mem_of_div_mem {ν : AddValuation K (WithTop ℤ)} {E : Set K} (hν : IsNormalizedValuationOf ν E) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h1 : a / b ∈ E) (h2 : b / a ∈ E) : ν a = ν b := by
  obtain ⟨x, hx⟩ := exists_int_val_eq_of_ne_zero ν ha
  obtain ⟨y, hy⟩ := exists_int_val_eq_of_ne_zero ν hb
  have e1 := (mem_iff_val_nonneg hν _).1 h1
  have e2 := (mem_iff_val_nonneg hν _).1 h2
  rw [div_eq_mul_inv, AddValuation.map_mul, hx, val_inv_eq_neg_intCast ν hy] at e1
  rw [div_eq_mul_inv, AddValuation.map_mul, hy, val_inv_eq_neg_intCast ν hx] at e2
  rw [hx, hy]
  have e1' : (0 : ℤ) ≤ x + -y := by exact_mod_cast e1
  have e2' : (0 : ℤ) ≤ y + -x := by exact_mod_cast e2
  exact_mod_cast (show x = y by omega)

theorem nsmul_val_add_val_localEq₀_le (hDvr : DvrExtendsToIntegralClosure.{u}) (hSp : ChartsWithGeneratorCover.{u}) {E : Subalgebra k K} (hEpt : IsPoint E)
    (hE1 : ringKrullDim E = 1) (h₀ : ∃ R₀ ∈ d.V₀, Dominates E R₀) (h₁ : ∃ R₁ ∈ d.V₁, Dominates E R₁)
    (hZ : ∃ OX ∈ d.X, Dominates E OX ∧ ¬ InLogCanonicalLocus k d.D OX) (hq : d.localEq₁ E / d.localEq₀ E ∈ E)
    (hspec : ∀ (A₀ A₁ : Subalgebra k K), IsAffineChart A₀ → spec A₀ ⊆ d.V₀ → IsAffineChart A₁ → spec A₁ ⊆ d.V₁ →
      ∀ G₀ G₁ : K, (∀ R ∈ spec A₀, IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R G₀) →
        (∀ R ∈ spec A₁, IsDeltaLocalEquation d.D d.X d.blowup₁ d.m R G₁) → A₀ ≤ E → A₁ ≤ E → G₁ / G₀ ∈ E →
        E ∈ spec (normalization (Algebra.adjoin k ((A₀ : Set K) ∪ (A₁ : Set K) ∪ {G₁ / G₀}))))
    {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) {OX : Subalgebra k K} (hOX : OX ∈ d.X)
    (hνOX : ValuationDominates ν (OX : Set K)) {l : K} (hl : IsLocalGeneratorAt k d.D OX l) :
    ∀ f : K, f ≠ 0 → d.m • ν f + ν (d.localEq₀ E) ≤ d.m • ν (l * d.D f) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hEl : IsLocalSubalgebra E := ((ChartProperties.subalgebraSpectrumProperties k).pt hEpt).1
  have hEOX : Dominates E OX := dominates_of_valuationDominates hν hνOX
  obtain ⟨A₀, A₁, G₀, G₁, lc, fπ, hA₀, hA₀V, hrA₀, hG₀, hA₁, hA₁V, hrA₁, hG₁, hlc₀, hlc₁, hlcOX, hfπA, hfπ0,
    hfπgen, hfπU⟩ := d.exists_charts_localEq_generator hSp hEl h₀ h₁ hOX hEOX
  have H₀ := rootCoverDerivationStable_of_isChart d.xGood d.isPrincipalizingBlowupModel_blowup₀ d.isPreGood_V₀ hA₀ hA₀V hlc₀ d.m_pos hG₀ (F := {fπ})
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact ⟨hfπA, hfπU⟩)
  have H₁ := rootCoverDerivationStable_of_isChart d.xGood d.swap.isPrincipalizingBlowupModel_blowup₀ d.isPreGood_V₁ hA₁ hA₁V hlc₁ d.m_pos hG₁ (F := ∅) (fun f hf => hf.elim)
  obtain ⟨hr0, hd0⟩ := d.pointBelow₀_spec h₀
  obtain ⟨hr1, hd1⟩ := d.swap.pointBelow₀_spec h₁
  have hA₀E : A₀ ≤ E := le_trans (hb.spec_iff.1 hrA₀).2.1 hd0.1
  have hA₁E : A₁ ≤ E := le_trans (hb.spec_iff.1 hrA₁).2.1 hd1.1
  have hg0 := d.localEq₀_spec h₀
  have hg1 : IsDeltaLocalEquation d.D d.X d.blowup₁ d.m (d.pointBelow₁ E) (d.localEq₁ E) := d.swap.localEq₀_spec h₁
  obtain ⟨u0, u0'⟩ := d.div_mem_of_isDeltaLocalEquation_blowup₀ (d.V₀_subset_blowup₀ hr0) (hG₀ _ hrA₀) hg0
  obtain ⟨u1, u1'⟩ := d.swap.div_mem_of_isDeltaLocalEquation_blowup₀ (d.swap.V₀_subset_blowup₀ hr1) (hG₁ _ hrA₁) hg1
  have hG₀0 : G₀ ≠ 0 := (hG₀ _ hrA₀).1
  have hG₁0 : G₁ ≠ 0 := (hG₁ _ hrA₁).1
  have hg00 : d.localEq₀ E ≠ 0 := hg0.1
  have hg10 : d.localEq₁ E ≠ 0 := hg1.1
  have hqE : G₁ / G₀ ∈ E := by
    have e : G₁ / G₀ = G₁ / d.localEq₁ E * (d.localEq₁ E / d.localEq₀ E) * (d.localEq₀ E / G₀) := by field_simp
    rw [e]; exact E.mul_mem (E.mul_mem (hd1.1 u1) hq) (hd0.1 u0')
  have hE' := hspec A₀ A₁ hA₀ hA₀V hA₁ hA₁V G₀ G₁ hG₀ hG₁ hA₀E hA₁E hqE

  have hνπ : 0 < ν fπ := by
    obtain ⟨OXz, hOXz, hdz, hnlc⟩ := hZ
    obtain ⟨RX, hRX, hdRX⟩ := exists_centre_of_isPrincipalizingBlowupModel d.isPrincipalizingBlowupModel_blowup₀ (d.V₀_subset_blowup₀ hr0)
    have hr0l : IsLocalSubalgebra (d.pointBelow₀ E) := (hb.spec_iff.1 hrA₀).1
    have hgenE : pullback d.X (nonGoodLocusIdeal d.D d.X) E = spanIn E {fπ} :=
      Seeing.pull_principal_of_dominates d.isVariety_X _ hRX hr0l hEl hdRX hd0 (hfπgen _ hrA₀)
    have hfE : fπ ∈ E := hA₀E hfπA
    have h0 := (mem_iff_val_nonneg hν fπ).1 hfE
    by_contra hn
    have hz : ν fπ = 0 := le_antisymm (not_lt.1 hn) h0
    have hinv : fπ⁻¹ ∈ E := by
      rw [← SetLike.mem_coe, mem_iff_val_nonneg hν, AddValuation.map_inv, hz]; simp
    have h1 : (1 : K) ∈ pullback d.X (nonGoodLocusIdeal d.D d.X) E := by
      rw [hgenE]
      have : (1 : K) = (⟨fπ⁻¹, hinv⟩ : E) • fπ := by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hfπ0).symm
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h2 := Seeing.one_mem_of_one_mem_pull d.isVariety_X d.xGood.2.1 hOXz hEl hdz h1
    exact (d.xGood.2.2.1 OXz hOXz).1 hnlc h2
  have hcore := Foliation.Curves.GlobalStep.nsmul_val_add_val_le_nsmul_val_mul_derivation hDvr d.D lc hA₀ hA₁ d.m_pos hG₀0 hG₁0 hfπA hfπ0 H₀ H₁ hE' hE1 hν hνπ
  have hνG : ν G₀ = ν (d.localEq₀ E) := val_eq_of_div_mem_of_div_mem hν hG₀0 hg00 (hd0.1 u0) (hd0.1 u0')
  obtain ⟨c, hcOX, hc⟩ := hlcOX.2 l hl.1
  intro f hf
  have h1 := hcore f hf
  rw [hνG] at h1
  refine le_trans h1 ?_
  have hcν : 0 ≤ ν c := (hνOX c hcOX).1
  have : ν (lc * d.D f) ≤ ν (l * d.D f) := by
    rw [hc, mul_assoc, AddValuation.map_mul ν c (lc * d.D f)]; exact le_add_of_nonneg_left hcν
  exact nsmul_le_nsmul_right this d.m

end
end JoinDatum
end Foliation.Curves.GlobalStep
