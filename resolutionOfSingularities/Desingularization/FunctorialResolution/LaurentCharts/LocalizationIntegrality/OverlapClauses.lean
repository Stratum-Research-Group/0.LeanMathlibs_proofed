import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.AdjoiningInverses
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapsOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
namespace Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapClauses
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsCompatibleChartOverlap (A : Type u) [CommRing A] [Algebra A K] (R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (C C' : Subalgebra A K)
    (cπ cπ' : K) (nπ nπ' : Fin r → ℤ) : Prop :=
  (∃ (c : K) (m : Fin r → ℤ), c ≠ 0 ∧ AddMonoidAlgebra.single m c ∈ R ∧
    Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R') = Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R')) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) =
    (fun x => AddMonoidAlgebra.single 0 x) '' (Algebra.adjoin A ((C : Set K) ∪ C') : Set K) ∧
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R')) {AddMonoidAlgebra.single nπ cπ} =
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R')) {AddMonoidAlgebra.single nπ' cπ'} ∧
  ∀ D : Fin r, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R'))
      ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R)) =
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R'))
      ((fun x : R' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R' cπ' nπ' : Set R'))

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.idealOfSet_singleton_le_of_eq_mul (O : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {p p' v : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hp' : p' ∈ O) (hv : v ∈ O)
    (h : p = v * p') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O {p} ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O {p'} := by
  refine Ideal.span_le.mpr ?_
  intro x hx
  have hx' : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = p := hx
  have e : x = (⟨v, hv⟩ : O) * ⟨p', hp'⟩ := Subtype.ext (by rw [hx', h]; rfl)
  rw [SetLike.mem_coe, e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (show ((⟨p', hp'⟩ : O) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ ({p'} : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) from rfl))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.idealOfSet_divisorIdeal_localization (R O : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hRO : R ≤ O) {t s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ht : t ∈ R) (hts : t * s = 1)
    (hO : O = Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s})) (cπ : K) (nπ : Fin r → ℤ) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet O ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R)) =
      Ideal.span {x : O | ∃ N : ℕ, ∃ h ∈ Algebra.adjoin k ((O : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ}),
        (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h ∧ 0 < N} := by
  set H := Ideal.span {x : O | ∃ N : ℕ, ∃ h ∈ Algebra.adjoin k ((O : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ}),
        (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * h ∧ 0 < N}
  let incl : R →+* O := (Subalgebra.inclusion hRO).toRingHom
  have hoff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ ≤ Algebra.adjoin k ((O : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ}) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ hRO)
  apply le_antisymm
  · have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ H.comap incl := by
      refine Ideal.span_le.mpr ?_
      rintro f ⟨N, h, hh, heq, hN⟩
      exact Ideal.subset_span ⟨N, h, hoff hh, heq, hN⟩
    refine Ideal.span_le.mpr ?_
    rintro x ⟨f, hf, hfx⟩
    have e : x = incl f := Subtype.ext hfx.symm
    rw [SetLike.mem_coe, e]
    exact hle hf
  · refine Ideal.span_le.mpr ?_
    rintro x ⟨N, h, hh, heq, hN⟩
    have hxO : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s}) := hO ▸ x.2
    obtain ⟨a, ha⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin R ht hts hxO
    have htoff : t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := Algebra.subset_adjoin (Or.inl ht)
    have hh' : h ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s}) := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_) hh
      · rw [hO]
        exact Algebra.adjoin_mono (Set.union_subset_union_left _ (fun y hy => Algebra.subset_adjoin (Or.inl hy)))
      · rintro _ rfl
        exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))
    obtain ⟨b, hb⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) htoff hts hh'
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
    have hfR : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t ^ a * t ^ b ∈ R := R.mul_mem ha (R.pow_mem ht b)
    have hfeq : ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t ^ a * t ^ b) ^ (N' + 1) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * (h * t ^ b * (t ^ a) ^ (N' + 1) * (t ^ b) ^ N') := by
      rw [show ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t ^ a * t ^ b) ^ (N' + 1) =
        (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (N' + 1) * (t ^ a) ^ (N' + 1) * (t ^ b) ^ (N' + 1) by ring, heq]
      ring
    have hoff' : h * t ^ b * (t ^ a) ^ (N' + 1) * (t ^ b) ^ N' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hb (Subalgebra.pow_mem _ (Subalgebra.pow_mem _ htoff _) _))
        (Subalgebra.pow_mem _ (Subalgebra.pow_mem _ htoff _) _)
    have hf : (⟨_, hfR⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ :=
      Ideal.subset_span ⟨N' + 1, _, hoff', hfeq, Nat.succ_pos N'⟩
    have hsO : s ∈ O := by rw [hO]; exact Algebra.subset_adjoin (Or.inr rfl)
    have e : x = incl ⟨_, hfR⟩ * ⟨s ^ (a + b), O.pow_mem hsO _⟩ := by
      apply Subtype.ext
      change (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t ^ a * t ^ b * s ^ (a + b)
      rw [show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t ^ a * t ^ b * s ^ (a + b) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (t * s) ^ (a + b) by ring, hts,
        one_pow, mul_one]
    rw [SetLike.mem_coe, e]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨_, hfR⟩, hf, rfl⟩)

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isCompatibleChartOverlap_of_overlap {A : Type u} [CommRing A] [Algebra A K]
    (hkA : ∀ x : k, ∃ a : A, algebraMap A K a = algebraMap k K x)
    {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R R') (h' : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R' R) {C C' : Subalgebra A K}
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set K))
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C' : Set K))
    {cπ cπ' : K} {nπ nπ' : Fin r → ℤ} (hcπ : cπ ≠ 0) (hcπ' : cπ' ≠ 0)
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hπ' : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R') {v v' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hv : v ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R')) (hv' : v' ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R'))
    (hπv : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = v * single nπ' cπ') (hπv' : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = v' * single nπ cπ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsCompatibleChartOverlap A R R' C C' cπ cπ' nπ nπ' := by
  set O := Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R') with hOdef
  have hRO : R ≤ O := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hR'O : R' ≤ O := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hsat := @_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_adjoin_degreeZeroPart_of_mem_degreeZeroSubalgebra _ _ _ _ _ _ R R' h
  obtain ⟨t, htZ, s, hts, hO, -⟩ := h
  obtain ⟨t', htZ', s', hts', hO', -⟩ := h'
  have hO'' : O = Algebra.adjoin k ((R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s'}) := by rw [hOdef, Set.union_comm]; exact hO'
  refine ⟨?_, ?_, ?_, fun D => ?_⟩
  · have htR := (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 htZ).1
    have hte : t = single 0 (t.coeff 0) :=
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous t 0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_zero_of_mem_degreeZeroSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 htZ).2)
    have hc : t.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, single_zero] at hte
      rw [hte, zero_mul] at hts
      exact zero_ne_one hts
    have hs : s = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (t.coeff 0) 0 := by
      have h1 : t * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (t.coeff 0) 0 = 1 := by
        nth_rewrite 1 [hte]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc 0
      calc s = s * (t * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (t.coeff 0) 0) := by rw [h1, mul_one]
        _ = (t * s) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (t.coeff 0) 0 := by ring
        _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (t.coeff 0) 0 := by rw [hts, one_mul]
    refine ⟨t.coeff 0, 0, hc, hte ▸ htR, ?_⟩
    rw [hO, hs]
  · ext y
    constructor
    · intro hy
      have hy' := hsat (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hy).1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hy).2
      refine Algebra.adjoin_induction (hx := hy')
        (p := fun y _ => ∃ x ∈ Algebra.adjoin A ((C : Set K) ∪ C'), single 0 x = y) ?_ ?_ ?_ ?_
      · rintro z (hz | hz)
        · rw [hC] at hz
          obtain ⟨x, hx, rfl⟩ := hz
          exact ⟨x, Algebra.subset_adjoin (Or.inl hx), rfl⟩
        · rw [hC'] at hz
          obtain ⟨x, hx, rfl⟩ := hz
          exact ⟨x, Algebra.subset_adjoin (Or.inr hx), rfl⟩
      · intro a
        obtain ⟨a', ha'⟩ := hkA a
        exact ⟨algebraMap A K a', Subalgebra.algebraMap_mem _ a', by rw [ha']; rfl⟩
      · rintro _ _ _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
        exact ⟨x + x', Subalgebra.add_mem _ hx hx', single_add 0 x x'⟩
      · rintro _ _ _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
        exact ⟨x * x', Subalgebra.mul_mem _ hx hx', by rw [single_mul_single, zero_add]⟩
    · rintro ⟨x, hx, rfl⟩
      have hgen : ∀ z ∈ (C : Set K) ∪ C', (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart O := by
        rintro z (hz | hz)
        · have : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := by rw [hC]; exact ⟨z, hz, rfl⟩
          exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.degreeZeroPart_mono hRO this
        · have : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := by rw [hC']; exact ⟨z, hz, rfl⟩
          exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.degreeZeroPart_mono hR'O this
      refine Algebra.adjoin_induction (hx := hx) (p := fun x _ => (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart O)
        hgen (fun a => hgen _ (Or.inl (C.algebraMap_mem a))) ?_ ?_
      · intro x x' _ _ h1 h2
        rw [single_add]; exact Subalgebra.add_mem _ h1 h2
      · intro x x' _ _ h1 h2
        rw [← zero_add (0 : Fin r → ℤ), ← single_mul_single]; exact Subalgebra.mul_mem _ h1 h2
  · exact le_antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.idealOfSet_singleton_le_of_eq_mul O (hR'O hπ') hv hπv) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.idealOfSet_singleton_le_of_eq_mul O (hRO hπ) hv' hπv')
  · have hpi : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ = v' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' := by
      calc _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ * ((single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ') := by
            rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hcπ' nπ', mul_one]
        _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ * ((v' * single nπ cπ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ') := by rw [← hπv']
        _ = ((single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) * (v' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ') := by ring
        _ = v' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' := by rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hcπ nπ, one_mul]
    have hpi' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' = v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ := by
      calc _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' * ((single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) := by
            rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hcπ nπ, mul_one]
        _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' * ((v * single nπ' cπ') * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) := by rw [← hπv]
        _ = ((single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ') * (v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) := by ring
        _ = v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ := by rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hcπ' nπ', one_mul]
    have hadj : Algebra.adjoin k ((O : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ}) =
        Algebra.adjoin k ((O : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ'}) := by
      apply le_antisymm
      · refine Algebra.adjoin_le (Set.union_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_)
        rintro _ rfl
        rw [hpi]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hv')) (Algebra.subset_adjoin (Or.inr rfl))
      · refine Algebra.adjoin_le (Set.union_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_)
        rintro _ rfl
        rw [hpi']
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hv)) (Algebra.subset_adjoin (Or.inr rfl))
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.idealOfSet_divisorIdeal_localization R O hRO (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 htZ).1 hts hO cπ nπ D,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.idealOfSet_divisorIdeal_localization R' O hR'O (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 htZ').1 hts' hO'' cπ' nπ' D, hadj]

end

end Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapClauses
