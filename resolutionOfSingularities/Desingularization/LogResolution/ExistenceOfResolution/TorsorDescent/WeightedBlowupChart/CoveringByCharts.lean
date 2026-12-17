import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.ExtendedMonoidCharacters
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupEqNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanInNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightIdealProduct
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.CoveringByCharts
open scoped BigOperators Pointwise
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.normalizedBlowupCoveredByCharts_of_gradedChartDecomposition (k : Type u) [CommRing k] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hGL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedChartDecomposition k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.NormalizedBlowupCoveredByCharts k := by
  intro K' K'' _ _ _ _ _ _ _ _ p T E r c f hK hT H R hR R'' hR''
  obtain ⟨R₀, hR₀, j, hjI, hj0, N, hN, hRN, hdom⟩ := hR''
  rw [show R₀ = R from hR₀] at hjI hN hdom
  have hRN' : R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin k ((R : Set K'') ∪ (fun x => x / j) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r R))) :=
    hN ▸ hRN
  have hNn : ∀ x, IsIntegral R'' x → x ∈ R'' := fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalization hRN' hx
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R'' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hRN).1
  have hNR : N ≤ R'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRN
  have hXN : Algebra.adjoin k ((R : Set K'') ∪ (fun x => x / j) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r R) ≤ N :=
    hN ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.le_normalization _
  have hRR : R ≤ R'' := hdom.1
  have hER : E ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR
  obtain ⟨-, -, -, hw⟩ := hGL K' K'' T E r c hT.tr hT.pos hT.chart hT.inv hT.unit
  have hwR : ∀ l : ℤ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdeal (K' := K') T l R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.monomialsOfWeight H l) := fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.weightIdeal_eq_spanIn_monomialsOfWeight H hER (hw R hR l)
  have hj : Submodule.span R'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r R) = Submodule.span R'' {j} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨x / j, hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))⟩, div_mul_cancel₀ x hj0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span hjI
  have hex : ∀ l : Fin r, ∃ m, m ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc ∧ H.wt m = ((l : ℕ) : ℤ) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.monomialsOfWeight H ((l : ℕ) : ℤ)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' {H.χ m} := by
    intro l
    obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.exists_span_weightIdealProduct_eq_span_weightIdeal_mul (K' := K') (T := T) hRR (List.range r) (l : ℕ) (List.mem_range.2 l.2)
    have h1 : Submodule.span R'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdeal (K' := K') T ((l : ℕ) : ℤ) R) * J = Submodule.span R'' {j} := by
      rw [← hJ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.weightIdealRangeProduct_eq_weightIdealProduct_range]; exact hj
    obtain ⟨a, ha, e⟩ := hB.princ_factor hL hj0 h1
    have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.monomialsOfWeight H ((l : ℕ) : ℤ)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' {a} := by
      rw [hwR, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.span_spanIn hRR] at e
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn; rw [e]
    obtain ⟨t, ⟨m, hm, hmw, rfl⟩, -, e3⟩ := hB.gen_of_princ hL ha e2
    exact ⟨m, hm, hmw, e3⟩
  choose g hgQ hgw hgs using hex
  have hsubR : ∀ (l : Fin r) (m : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc), m ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc → H.wt m = ((l : ℕ) : ℤ) →
      H.χ (m - g l) ∈ R'' := by
    intro l m hm hw'
    have h1 : H.χ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' {H.χ (g l)} := by
      rw [← hgs l]; exact Submodule.subset_span ⟨m, hm, hw', rfl⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.character_sub, ← ht, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ (H.χ_ne _)]
    exact t.2
  have hQt : ∀ x ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g, H.χ x ∈ R'' := by
    rintro x ⟨n, hn, hx⟩
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.mem_of_pow_mem_of_integrallyClosed hNn hn
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.character_nsmul]
    generalize n • x = z at hx ⊢
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨l, m, hm, hw', rfl⟩
      · exact hRR (hER (H.χ_mem y hy))
      · exact hsubR l m hm hw'
    | zero => rw [H.χ_zero]; exact R''.one_mem
    | add a b _ _ ha hb => rw [H.χ_add]; exact R''.mul_mem ha hb
  have hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g ≤ R'' := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨x, hx, rfl⟩)
    · exact hRR (hER (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.weightZeroPart_le E hx))
    · exact hQt x hx
  have hA'R : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g) ≤ R'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.normalization_le hCU hNn
  obtain ⟨R₃, ⟨hR₃, hdom₃⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hL hA'R
  have hR₃n : ∀ x, IsIntegral R₃ x → x ∈ R₃ := fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalization hR₃ hx
  have hCU3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g ≤ R₃ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.le_normalization _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR₃)
  have hE3 : E ≤ R₃ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.le_blowupChart H hT.inv g).trans hCU3
  have hR3 : R ≤ R₃ := by
    obtain ⟨-, hloc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hR
    intro x hx
    obtain ⟨a, ha, b, hb, hub, rfl⟩ := hloc.2 x hx
    have hb3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₃ b := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.isUnitIn_of_dominates hdom₃ (hE3 hb) ⟨hRR hub.1, hub.2.1, hRR hub.2.2⟩
    rw [div_eq_mul_inv]; exact R₃.mul_mem (hE3 ha) hb3.2.2
  let cc : ℕ → K'' := fun l => if h : l < r then H.χ (g ⟨l, h⟩) else 1
  have hpiece : ∀ l ∈ List.range r, ∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdeal (K' := K') T l R, a / cc l ∈ R₃ := by
    intro l hl a ha
    have hlr : l < r := List.mem_range.1 hl
    rw [hwR] at ha
    have e : cc l = H.χ (g ⟨l, hlr⟩) := dif_pos hlr
    rw [e]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.div_mem_of_mem_spanIn hR3 ?_ a ha
    rintro _ ⟨m, hm, hmw, rfl⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.character_sub]
    exact hCU3 (Algebra.subset_adjoin (Or.inr ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.sub_mem_toricChartMonoid H g ⟨l, hlr⟩ hm hmw, rfl⟩))
  set P := ((List.range r).map cc).prod with hPdef
  have hdivP : ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r R, x / P ∈ R₃ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.div_prod_mem_of_mem_weightIdealProduct hR3 cc (List.range r) hpiece
  have hPI : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r R := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.prod_mem_weightIdealProduct cc (List.range r) ?_
    intro l hl
    have hlr : l < r := List.mem_range.1 hl
    have e : cc l = H.χ (g ⟨l, hlr⟩) := dif_pos hlr
    rw [e]
    apply Submodule.subset_span
    refine ⟨hER (H.χ_mem _ (hgQ _)), ?_⟩
    have := H.χ_wt (g ⟨l, hlr⟩)
    rwa [hgw] at this
  have hPeq : P = H.χ (∑ l, g l) := by
    rw [hPdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.list_prod_map_range, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.character_sum, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun l _ => ?_
    exact dif_pos l.2
  have hP0 : P ≠ 0 := by rw [hPeq]; exact H.χ_ne _
  have hu3 : j / P ∈ R₃ := hdivP j hjI
  have hPj : P / j ∈ R'' := hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨P, hPI, rfl⟩)))
  have huU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₃ (j / P) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.isUnitIn_of_dominates hdom₃ hu3 ⟨hdom₃.1 hu3, div_ne_zero hj0 hP0, by rw [inv_div]; exact hPj⟩
  have hX3 : Algebra.adjoin k ((R : Set K'') ∪ (fun x => x / j) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') T r R) ≤ R₃ := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨x, hx, rfl⟩)
    · exact hR3 hx
    · have e : x / j = x / P * (j / P)⁻¹ := by field_simp
      show x / j ∈ R₃
      rw [e]; exact R₃.mul_mem (hdivP x hx) huU.2.2
  have hN3 : N ≤ R₃ := by rw [hN]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.normalization_le hX3 hR₃n
  have hR''3 : R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R₃ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_of_le_of_le hRN hN3 hdom₃.1
  have heq : R'' = R₃ :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hL hdom₃.1).unique ⟨hR''3, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.dominates_refl _⟩ ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.self_mem_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hR₃).1, hdom₃⟩
  refine ⟨hdom, g, fun l => ⟨hgQ l, hgw l⟩, by rw [heq]; exact hR₃, ?_⟩
  rw [← hPeq]
  apply subset_antisymm
  · intro x hx
    refine (Submodule.span_le.2 ?_) hx
    intro y hy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨y / P, by rw [heq]; exact hdivP y hy⟩, div_mul_cancel₀ y hP0⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 hPI)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.CoveringByCharts
