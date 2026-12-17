import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapTheorems
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfNormalizedBlowups
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
universe u

section

section

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}
  (φ : K →+* K') (B : Set K')

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.eq_single_coeff_zero_of_mem_degreeZeroSubalgebra {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hf : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K' r) : f = AddMonoidAlgebra.single 0 (f.coeff 0) := by
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_zero_of_mem_degreeZeroSubalgebra hf
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hn : (0 : Fin r → ℤ) = n
  · rw [if_pos hn, hn]
  · rw [if_neg hn]
    by_contra h0
    exact hn (Set.mem_singleton_iff.mp (h (Finsupp.mem_support_iff.mpr h0))).symm

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ R) :
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_zero_mem_adjoin_of_mem_baseChangeChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (C : Set K) (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => AddMonoidAlgebra.single 0 x) '' C)
    {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : z.coeff 0 ∈ Algebra.adjoin k ((φ '' C) ∪ B) := by
  let Bk := Algebra.adjoin k ((φ '' C) ∪ B)
  let M : Submodule Bk (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) := Submodule.span Bk (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))
  have hBk : ∀ b : Bk, ∀ f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r, (b • f) = AddMonoidAlgebra.single 0 (b : K') * f := fun b f => by
    rw [Algebra.smul_def]; rfl
  have hone : (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ M := Submodule.subset_span ⟨1, R.one_mem, map_one _⟩
  have hsm : ∀ (y : K'), y ∈ Bk → AddMonoidAlgebra.single 0 y ∈ M := fun y hy => by
    have := M.smul_mem (⟨y, hy⟩ : Bk) hone
    rwa [hBk, mul_one] at this
  have hmul : ∀ f ∈ M, ∀ g ∈ M, f * g ∈ M := by
    intro f hf g hg
    induction hf using Submodule.span_induction with
    | mem f hf =>
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨x, hx, rfl⟩ := hf
        obtain ⟨x', hx', rfl⟩ := hg
        exact Submodule.subset_span ⟨x * x', R.mul_mem hx hx', map_mul _ _ _⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add g₁ g₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
      | smul b g _ h => rw [mul_smul_comm]; exact M.smul_mem b h
    | zero => rw [zero_mul]; exact zero_mem _
    | add f₁ f₂ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
    | smul b f _ h => rw [smul_mul_assoc]; exact M.smul_mem b (h)
  have hzM : z ∈ M := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Submodule.subset_span ⟨x, hx, (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x).symm⟩
      · exact hsm b (Algebra.subset_adjoin (Or.inr hb))
    | algebraMap c => exact hsm _ (Subalgebra.algebraMap_mem Bk c)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact hmul x hx y hy
  clear hz
  induction hzM using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, hx, rfl⟩ := hf
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    have h0 : AddMonoidAlgebra.single 0 (x.coeff 0) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨hgr x hx 0, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra _⟩
    have h0' : AddMonoidAlgebra.single 0 (x.coeff 0) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := h0
    rw [hC] at h0'
    obtain ⟨y, hy, hye⟩ := h0'
    have : y = x.coeff 0 := by
      have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff 0) hye
      simpa [AddMonoidAlgebra.coeff_single] using this
    rw [← this]
    exact Algebra.subset_adjoin (Or.inl ⟨y, hy, rfl⟩)
  | zero => rw [AddMonoidAlgebra.coeff_zero]; exact Subalgebra.zero_mem _
  | add f g _ _ hf hg => rw [AddMonoidAlgebra.coeff_add]; exact Subalgebra.add_mem _ hf hg
  | smul b f _ hf =>
    rw [hBk, AddMonoidAlgebra.coeff_single_zero_mul]
    exact Subalgebra.mul_mem _ b.2 hf

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.degreeZeroPart_baseChangeChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (C : Set K) (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => AddMonoidAlgebra.single 0 x) '' C) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (Algebra.adjoin k ((φ '' C) ∪ B) : Set K') := by
  ext z
  constructor
  · intro hz
    have hz' := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hz
    exact ⟨z.coeff 0, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_zero_mem_adjoin_of_mem_baseChangeChart φ B R hgr C hC hz'.1, (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.eq_single_coeff_zero_of_mem_degreeZeroSubalgebra hz'.2).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨?_, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra _⟩
    refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.single_zero_mem_of_mem_adjoin_image φ B C _ (fun x hx => ?_) (fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)) hy
    have hx' : AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := by rw [hC]; exact ⟨x, hx, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ B R (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hx').1
    rwa [AddMonoidAlgebra.mapRingHom_single] at this

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_piInverted (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K)
    (nπ : Fin r → ℤ) {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hh : h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) :
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ := by
  have hx' : h ∈ (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ})).toSubring := hh
  rw [Algebra.adjoin_eq_ring_closure] at hx'
  refine (Subring.closure_le (t := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ).toSubring.comap
    (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ))).mpr ?_ hx'
  rintro _ (⟨c, rfl⟩ | (hx | hx))
  · have hm : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (AddMonoidAlgebra.single 0 (algebraMap k K c)) ∈
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ := by
      rw [AddMonoidAlgebra.mapRingHom_single]
      exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨_, hkφ c, rfl⟩)))
    exact hm
  · exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ B R hx))
  · rw [Set.mem_singleton_iff.mp hx]
    have hm : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ := by
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_monomialInverse]
      exact Algebra.subset_adjoin (Or.inr rfl)
    exact hm

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeHom (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R :=
  ((AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ).comp R.val.toRingHom).codRestrict (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
    (fun x => _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ B R x.2)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeHom_mem_divisorIdeal (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r)
    (cπ : K) (nπ : Fin r → ℤ) {f : R} (hf : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ) :
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeHom φ B R f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ := by
  have hle : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).map (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeHom φ B R) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, ⟨N, h, hh, hgN, hN⟩, rfl⟩
    refine Ideal.subset_span ⟨N, _, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_piInverted φ B hkφ R cπ nπ hh, ?_, hN⟩
    show (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ g) ^ N = _
    rw [← map_pow, hgN, map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, AddMonoidAlgebra.mapRingHom_single, map_one]
  exact hle (Ideal.mem_map_of_mem _ hf)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.idealOfSet_image_le_of_le {R O : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} (hRO : R ≤ O) {I : Ideal R} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)}
    (hI : I ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) '' (I : Set R)) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O G := by
  have h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) '' (I : Set R)) ≤ I.map (Subalgebra.inclusion hRO) := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨f, hf, hfx⟩
    have : x = Subalgebra.inclusion hRO f := Subtype.ext hfx.symm
    rw [this]
    exact Ideal.mem_map_of_mem _ hf
  refine h1.trans ((Ideal.map_mono hI).trans ?_)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, hg, rfl⟩
  exact Ideal.subset_span hg

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.adjoin_carrier_eq_of_scalars {k' A' L : Type u} [Field k'] [CommRing A'] [CommRing L] [Algebra k' L] [Algebra A' L]
    (hk : ∀ c : k', ∃ y : A', algebraMap A' L y = algebraMap k' L c) (S : Set L)
    (hS : ∀ y : A', algebraMap A' L y ∈ S) :
    ((Algebra.adjoin A' S : Subalgebra A' L) : Set L) = (Algebra.adjoin k' S : Subalgebra k' L) := by
  have h1 : (Algebra.adjoin A' S).toSubring = Subring.closure S := by
    rw [Algebra.adjoin_eq_ring_closure]
    refine le_antisymm (Subring.closure_le.mpr ?_) (Subring.closure_mono Set.subset_union_right)
    rintro _ (⟨y, rfl⟩ | hx)
    · exact Subring.subset_closure (hS y)
    · exact Subring.subset_closure hx
  have h2 : (Algebra.adjoin k' S).toSubring = Subring.closure S := by
    rw [Algebra.adjoin_eq_ring_closure]
    refine le_antisymm (Subring.closure_le.mpr ?_) (Subring.closure_mono Set.subset_union_right)
    rintro _ (⟨c, rfl⟩ | hx)
    · obtain ⟨y, hy⟩ := hk c
      rw [← hy]
      exact Subring.subset_closure (hS y)
    · exact Subring.subset_closure hx
  have e1 : ((Algebra.adjoin A' S : Subalgebra A' L) : Set L) = ((Algebra.adjoin A' S).toSubring : Set L) := rfl
  have e2 : ((Algebra.adjoin k' S : Subalgebra k' L) : Set L) = ((Algebra.adjoin k' S).toSubring : Set L) := rfl
  rw [e1, e2, h1, h2]

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.adjoin_union_adjoin_adjoin {A' L : Type u} [CommRing A'] [CommRing L] [Algebra A' L] (X X' : Set L) :
    Algebra.adjoin A' ((Algebra.adjoin A' X : Set L) ∪ Algebra.adjoin A' X') = Algebra.adjoin A' (X ∪ X') := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro _ (hx | hx)
    · exact Algebra.adjoin_mono Set.subset_union_left hx
    · exact Algebra.adjoin_mono Set.subset_union_right hx
  · rintro _ (hx | hx)
    · exact Or.inl (Algebra.subset_adjoin hx)
    · exact Or.inr (Algebra.subset_adjoin hx)

end

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
