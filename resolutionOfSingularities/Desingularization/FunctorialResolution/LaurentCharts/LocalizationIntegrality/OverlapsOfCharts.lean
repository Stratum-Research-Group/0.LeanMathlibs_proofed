import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.AdjoiningInverses
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
namespace Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapsOfCharts
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart {O : Subalgebra k K} {l : Fin r → K} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) :
    x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  isIntegral_algebraMap (R := _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (x := (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_adjoin_image_of_mem_adjoin {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin k S) :
    (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Algebra.adjoin k ((fun y : K => (single 0 y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' S) := by
  have h := (Subalgebra.mem_map (f := (AddMonoidAlgebra.singleZeroAlgHom : K →ₐ[k] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).2 ⟨x, hx, rfl⟩
  rw [AlgHom.map_adjoin] at h
  exact h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.hasEvenDegreeUnits_mono {R S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R) (hRS : R ≤ S) : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits S := by
  intro m
  obtain ⟨a, ha, h1, h2⟩ := h m
  exact ⟨a, ha, hRS h1, hRS h2⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.hasEvenDegreeUnits_normalizedLaurentChart (O : Subalgebra k K) (l : Fin r → K) (hl : ∀ D, l D ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.hasEvenDegreeUnits_of_coordinates fun D => ⟨(l D)⁻¹, inv_ne_zero (hl D),
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩))),
    by rw [inv_inv]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))⟩

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_normalizedLaurentChart {O O' : Subalgebra k K} {l l' : Fin r → K} (hl : ∀ D, l D ≠ 0) (hl' : ∀ D, l' D ≠ 0) {c ci : K}
    (hcO : c ∈ O) (hcci : c * ci = 1)
    (hOO : Algebra.adjoin k ((O : Set K) ∪ O') = Algebra.adjoin k ((O : Set K) ∪ {ci}))
    (hll : ∀ D, l D / l' D ∈ Algebra.adjoin k ((O : Set K) ∪ O') ∧ l' D / l D ∈ Algebra.adjoin k ((O : Set K) ∪ O')) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') := by
  have hO : ∀ x ∈ O, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
    fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
  have hO' : ∀ x ∈ O', (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l' :=
    fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
  have hts : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 ci = 1 := by
    rw [single_mul_single, zero_add, hcci, ← AddMonoidAlgebra.one_def]
  have hci : ci ∈ Algebra.adjoin k ((O : Set K) ∪ O') := by rw [hOO]; exact Algebra.subset_adjoin (Or.inr rfl)
  have himg : ∀ (P : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), (∀ x ∈ O, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ P) → (∀ x ∈ O', (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ P) →
      ∀ x ∈ Algebra.adjoin k ((O : Set K) ∪ O'), (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ P := by
    intro P h1 h2 x hx
    refine Algebra.adjoin_le ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_adjoin_image_of_mem_adjoin (r := r) hx)
    rintro _ ⟨y, hy | hy, rfl⟩
    · exact h1 y hy
    · exact h2 y hy
  refine ⟨single 0 c, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨hO c hcO, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra c⟩, single 0 ci, hts, ?_, ?_⟩
  · set P := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {single 0 ci})
    have hBP : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, x ∈ P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hsP : (single 0 ci : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ P := Algebra.subset_adjoin (Or.inr rfl)
    have hKP : ∀ x ∈ Algebra.adjoin k ((O : Set K) ∪ O'), (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ P := by
      intro x hx
      rw [hOO] at hx
      refine Algebra.adjoin_le ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_adjoin_image_of_mem_adjoin (r := r) hx)
      rintro _ ⟨y, hy | hy, rfl⟩
      · exact hBP _ (hO y hy)
      · rw [Set.mem_singleton_iff.mp hy]; exact hsP
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.adjoin_union_eq_adjoin_inv (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_integralClosure_of_isIntegral _) (hO c hcO) hts ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O' l') ?_ (fun z hz => hz)
    · exact himg _ (fun x hx => Algebra.subset_adjoin (Or.inl (hO x hx)))
        (fun x hx => Algebra.subset_adjoin (Or.inr (hO' x hx))) ci hci
    · refine Algebra.adjoin_le ?_
      rintro _ (((⟨x, hx, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩)
      · exact hKP x (Algebra.subset_adjoin (Or.inr hx))
      · exact hBP _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩)))))
      · have e : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l' D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ * single 0 (l D / l' D) := by
          unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial
          rw [single_mul_single, add_zero]
          congr 1
          field_simp [hl D, hl' D]
        show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l' D)⁻¹ ∈ P
        rw [e]
        exact Subalgebra.mul_mem _ (hBP _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))))
          (hKP _ (hll D).1)
      · have e : (_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l' D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) * single 0 (l' D / l D) := by
          unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial
          rw [single_mul_single, add_zero]
          congr 1
          field_simp [hl D, hl' D]
        show _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l' D) ∈ P
        rw [e]
        exact Subalgebra.mul_mem _ (hBP _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))))
          (hKP _ (hll D).2)
  · exact himg _ (fun x hx => Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨hO x hx, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra x⟩)))
      (fun x hx => Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨hO' x hx, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra x⟩))) ci hci

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.overlap_and_hasEvenDegreeUnits_normalizedGradedBlowup {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R R') (h' : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R' R) (hE : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R)
    (hE' : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R') (O : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hOdef : O = Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R'))
    {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c c' : K} {n n' : Fin r → ℤ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hgG : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ G) (hg'G' : (single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ G')
    (hspan : Submodule.span O G = Submodule.span O G') :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n') ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n') (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n') := by
  have hG : G ⊆ Submodule.span O G' := fun x hx => hspan ▸ Submodule.subset_span hx
  have hG' : G' ⊆ Submodule.span O G := fun x hx => hspan.symm ▸ Submodule.subset_span hx
  have hOdef' : O = Algebra.adjoin k ((R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R) := by rw [hOdef, Set.union_comm]
  exact ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_normalizedGradedBlowup h h' hE hE' O hOdef hc hc' (hG hgG) (hG' hg'G') hG',
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_normalizedGradedBlowup h' h hE' hE O hOdef' hc' hc (hG' hg'G') (hG hgG) hG,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.hasEvenDegreeUnits_mono hE (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.le_normalizedGradedBlowup R G c n), _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.hasEvenDegreeUnits_mono hE' (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.le_normalizedGradedBlowup R' G' c' n')⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_iteratedNormalizedBlowupChart {O O' : Subalgebra k K} {l l' : Fin r → K} (hl : ∀ D, l D ≠ 0) (hl' : ∀ D, l' D ≠ 0)
    {c ci c' ci' : K} (hcO : c ∈ O) (hcci : c * ci = 1) (hcO' : c' ∈ O') (hcci' : c' * ci' = 1)
    (hOO : Algebra.adjoin k ((O : Set K) ∪ O') = Algebra.adjoin k ((O : Set K) ∪ {ci}))
    (hOO' : Algebra.adjoin k ((O' : Set K) ∪ O) = Algebra.adjoin k ((O' : Set K) ∪ {ci'}))
    (hll : ∀ D, l D / l' D ∈ Algebra.adjoin k ((O : Set K) ∪ O') ∧ l' D / l D ∈ Algebra.adjoin k ((O : Set K) ∪ O'))
    {Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cn cn' : K} {nn nn' : Fin r → ℤ} (hcn : cn ≠ 0) (hcn' : cn' ≠ 0)
    (hgn : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Gn) (hgn' : (single nn' cn' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Gn')
    (hspn : Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) Gn =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) Gn')
    {GJ GJ' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cJ cJ' : K} {nJ nJ' : Fin r → ℤ} (hcJ : cJ ≠ 0) (hcJ' : cJ' ≠ 0)
    (hgJ : (single nJ cJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ GJ) (hgJ' : (single nJ' cJ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ GJ')
    (hspJ : Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')) GJ =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
        _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')) GJ') :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ') ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ') (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ') := by
  have hll' : ∀ D, l' D / l D ∈ Algebra.adjoin k ((O' : Set K) ∪ O) ∧ l D / l' D ∈ Algebra.adjoin k ((O' : Set K) ∪ O) := by
    intro D; rw [Set.union_comm]; exact ⟨(hll D).2, (hll D).1⟩
  have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.overlap_and_hasEvenDegreeUnits_normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_normalizedLaurentChart hl hl' hcO hcci hOO hll) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_normalizedLaurentChart hl' hl hcO' hcci' hOO' hll')
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.hasEvenDegreeUnits_normalizedLaurentChart O l hl) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.hasEvenDegreeUnits_normalizedLaurentChart O' l' hl') _ rfl hcn hcn' hgn hgn' hspn
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.overlap_and_hasEvenDegreeUnits_normalizedGradedBlowup h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 _ rfl hcJ hcJ' hgJ hgJ' hspJ

end

end Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapsOfCharts
