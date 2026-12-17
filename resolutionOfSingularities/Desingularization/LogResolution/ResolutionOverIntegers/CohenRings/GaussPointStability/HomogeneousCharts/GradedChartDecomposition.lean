import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.MonomialsOfWeight
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.BlowupMonomialChartCover
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting GradedChartDecomposition)
namespace WeightIdeal
export Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct (exists_span_weightIdealProduct_eq_span_weightIdeal_mul weightIdealRangeProduct_eq_weightIdealProduct_range span_spanIn div_prod_mem_of_mem_weightIdealProduct prod_mem_weightIdealProduct list_prod_map_range mem_of_pow_mem_of_integrallyClosed normalization_le isUnitIn_of_dominates div_mem_of_mem_spanIn)
end WeightIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.Torification
universe u

theorem blowupCoveredByMonomialCharts_of_gradedChartDecomposition (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hGL : GradedChartDecomposition k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.BlowupCoveredByMonomialCharts k := by
  intro p _ κ _ _ red ee m sb t ph hW hp K' K'' _ _ _ _ _ _ _ _ T E r c f hT H R hR R'' hR''
  obtain ⟨R₀, hR₀, j, hjI, hj0, N, hN, hRN, hdom⟩ := hR''
  rw [show R₀ = R from hR₀] at hjI hN hdom
  have hRN' : R'' ∈ spec (normalization (Algebra.adjoin k ((R : Set K'') ∪ (fun x => x / j) '' weightIdealRangeProduct (K' := K') T r R))) :=
    hN ▸ hRN
  have hNn : ∀ x, IsIntegral R'' x → x ∈ R'' := fun x hx => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalization hRN' hx
  have hL : IsLocalSubalgebra R'' := (NormalAffineChart.mem_spec_iff.1 hRN).1
  have hNR : N ≤ R'' := NormalAffineChart.le_of_mem_spec hRN
  have hXN : Algebra.adjoin k ((R : Set K'') ∪ (fun x => x / j) '' weightIdealRangeProduct (K' := K') T r R) ≤ N :=
    hN ▸ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.le_normalization _
  have hRR : R ≤ R'' := hdom.1
  have hER : E ≤ R := NormalAffineChart.le_of_mem_spec hR
  obtain ⟨-, -, -, hw⟩ := hGL K' K'' T E r c hT.tr hT.pos hT.chart hT.inv hT.unit
  have hwR : ∀ l : ℤ, weightIdeal (K' := K') T l R = spanIn R (WeightIdeal.monomialsOfWeight H l) := fun l => WeightIdeal.weightIdeal_eq_spanIn_monomialsOfWeight H hER (hw R hR l)
  have hj : Submodule.span R'' (weightIdealRangeProduct (K' := K') T r R) = Submodule.span R'' {j} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨x / j, hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))⟩, div_mul_cancel₀ x hj0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span hjI
  have hex : ∀ l : Fin r, ∃ m, m ∈ extendedMonoid (positiveOrthant H.s) H.cc ∧ H.wt m = ((l : ℕ) : ℤ) ∧
      spanIn R'' (WeightIdeal.monomialsOfWeight H ((l : ℕ) : ℤ)) = spanIn R'' {H.χ m} := by
    intro l
    obtain ⟨J, hJ⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.exists_span_weightIdealProduct_eq_span_weightIdeal_mul (K' := K') (T := T) hRR (List.range r) (l : ℕ) (List.mem_range.2 l.2)
    have h1 : Submodule.span R'' (weightIdeal (K' := K') T ((l : ℕ) : ℤ) R) * J = Submodule.span R'' {j} := by
      rw [← hJ, ← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.weightIdealRangeProduct_eq_weightIdealProduct_range]; exact hj
    obtain ⟨a, ha, e⟩ := hB.princ_factor hL hj0 h1
    have e2 : spanIn R'' (WeightIdeal.monomialsOfWeight H ((l : ℕ) : ℤ)) = spanIn R'' {a} := by
      rw [hwR, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.span_spanIn hRR] at e
      unfold spanIn; rw [e]
    obtain ⟨t, ⟨m, hm, hmw, rfl⟩, -, e3⟩ := hB.gen_of_princ hL ha e2
    exact ⟨m, hm, hmw, e3⟩
  choose g hgQ hgw hgs using hex
  have hsubR : ∀ (l : Fin r) (m : ExponentLattice H.s H.cc), m ∈ extendedMonoid (positiveOrthant H.s) H.cc → H.wt m = ((l : ℕ) : ℤ) →
      H.χ (m - g l) ∈ R'' := by
    intro l m hm hw'
    have h1 : H.χ m ∈ spanIn R'' {H.χ (g l)} := by
      rw [← hgs l]; exact Submodule.subset_span ⟨m, hm, hw', rfl⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h1
    rw [WeightIdeal.character_sub, ← ht, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ (H.χ_ne _)]
    exact t.2
  have hQt : ∀ x ∈ torificChartMonoid (positiveOrthant H.s) H.wt g, H.χ x ∈ R'' := by
    rintro x ⟨n, hn, hx⟩
    apply Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.mem_of_pow_mem_of_integrallyClosed hNn hn
    rw [← WeightIdeal.character_nsmul]
    generalize n • x = z at hx ⊢
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨l, m, hm, hw', rfl⟩
      · exact hRR (hER (H.χ_mem y hy))
      · exact hsubR l m hm hw'
    | zero => rw [H.χ_zero]; exact R''.one_mem
    | add a b _ _ ha hb => rw [H.χ_add]; exact R''.mul_mem ha hb
  have hCU : monomialChart H g ≤ R'' := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨x, hx, rfl⟩)
    · exact hRR (hER (WeightIdeal.weightZeroPart_le E hx))
    · exact hQt x hx
  have hA'R : normalization (monomialChart H g) ≤ R'' := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.normalization_le hCU hNn
  obtain ⟨R₃, ⟨hR₃, hdom₃⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hL hA'R
  have hR₃n : ∀ x, IsIntegral R₃ x → x ∈ R₃ := fun x hx => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalization hR₃ hx
  have hCU3 : monomialChart H g ≤ R₃ := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.le_normalization _).trans (NormalAffineChart.le_of_mem_spec hR₃)
  have hE3 : E ≤ R₃ := (WeightIdeal.le_monomialChart H hT.inv g).trans hCU3
  have hLeTarget : R ≤ R₃ := by
    obtain ⟨-, hloc⟩ := NormalAffineChart.mem_spec_iff.1 hR
    intro x hx
    obtain ⟨a, ha, b, hb, hub, rfl⟩ := hloc.2 x hx
    have hb3 : IsUnitIn R₃ b := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.isUnitIn_of_dominates hdom₃ (hE3 hb) ⟨hRR hub.1, hub.2.1, hRR hub.2.2⟩
    rw [div_eq_mul_inv]; exact R₃.mul_mem (hE3 ha) hb3.2.2
  let cc : ℕ → K'' := fun l => if h : l < r then H.χ (g ⟨l, h⟩) else 1
  have hpiece : ∀ l ∈ List.range r, ∀ a ∈ weightIdeal (K' := K') T l R, a / cc l ∈ R₃ := by
    intro l hl a ha
    have hlr : l < r := List.mem_range.1 hl
    rw [hwR] at ha
    have e : cc l = H.χ (g ⟨l, hlr⟩) := dif_pos hlr
    rw [e]
    refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.div_mem_of_mem_spanIn hLeTarget ?_ a ha
    rintro _ ⟨m, hm, hmw, rfl⟩
    rw [← WeightIdeal.character_sub]
    exact hCU3 (Algebra.subset_adjoin (Or.inr ⟨_, WeightIdeal.sub_mem_torificChartMonoid H g ⟨l, hlr⟩ hm hmw, rfl⟩))
  set P := ((List.range r).map cc).prod with hPdef
  have hdivP : ∀ x ∈ weightIdealRangeProduct (K' := K') T r R, x / P ∈ R₃ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.div_prod_mem_of_mem_weightIdealProduct hLeTarget cc (List.range r) hpiece
  have hMemWeightProduct : P ∈ weightIdealRangeProduct (K' := K') T r R := by
    refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.prod_mem_weightIdealProduct cc (List.range r) ?_
    intro l hl
    have hlr : l < r := List.mem_range.1 hl
    have e : cc l = H.χ (g ⟨l, hlr⟩) := dif_pos hlr
    rw [e]
    apply Submodule.subset_span
    refine ⟨hER (H.χ_mem _ (hgQ _)), ?_⟩
    have := H.χ_wt (g ⟨l, hlr⟩)
    rwa [hgw] at this
  have hPeq : P = H.χ (∑ l, g l) := by
    rw [hPdef, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.list_prod_map_range, WeightIdeal.character_sum, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun l _ => ?_
    exact dif_pos l.2
  have hP0 : P ≠ 0 := by rw [hPeq]; exact H.χ_ne _
  have hu3 : j / P ∈ R₃ := hdivP j hjI
  have hPj : P / j ∈ R'' := hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨P, hMemWeightProduct, rfl⟩)))
  have huU : IsUnitIn R₃ (j / P) :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.isUnitIn_of_dominates hdom₃ hu3 ⟨hdom₃.1 hu3, div_ne_zero hj0 hP0, by rw [inv_div]; exact hPj⟩
  have hX3 : Algebra.adjoin k ((R : Set K'') ∪ (fun x => x / j) '' weightIdealRangeProduct (K' := K') T r R) ≤ R₃ := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨x, hx, rfl⟩)
    · exact hLeTarget hx
    · have e : x / j = x / P * (j / P)⁻¹ := by field_simp
      show x / j ∈ R₃
      rw [e]; exact R₃.mul_mem (hdivP x hx) huU.2.2
  have hN3 : N ≤ R₃ := by rw [hN]; exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.normalization_le hX3 hR₃n
  have hR''3 : R'' ∈ spec R₃ := NormalAffineChart.mem_spec_of_le_of_le hRN hN3 hdom₃.1
  have heq : R'' = R₃ :=
    (NormalAffineChart.existsUnique_mem_spec_dominates hL hdom₃.1).unique ⟨hR''3, NormalAffineChart.dominates_refl _⟩ ⟨NormalAffineChart.self_mem_spec (NormalAffineChart.mem_spec_iff.1 hR₃).1, hdom₃⟩
  refine ⟨hdom, g, fun l => ⟨hgQ l, hgw l⟩, by rw [heq]; exact hR₃, ?_⟩
  rw [← hPeq]
  apply subset_antisymm
  · intro x hx
    refine (Submodule.span_le.2 ?_) hx
    intro y hy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨y / P, by rw [heq]; exact hdivP y hy⟩, div_mul_cancel₀ y hP0⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 hMemWeightProduct)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
