import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.AdjoiningInverses
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
namespace Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop :=
  ∃ t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R, ∃ s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, t * s = 1 ∧
    Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R') = Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s}) ∧
    s ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R')

def _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop :=
  ∀ m : Fin r → ℤ, ∃ a : K, a ≠ 0 ∧ (single (2 • m) a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧ (single (-(2 • m)) a⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single (m : Fin r → ℤ) (x : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single m x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree
  rw [coeff_single]
  intro y hy
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hy)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_monomialInverse (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (-n) := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single (-n) c⁻¹

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_pow {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) (N : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f ^ N) (N • m) := by
  induction N with
  | zero => rw [pow_zero, zero_smul, AddMonoidAlgebra.one_def]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single 0 1
  | succ N ih => rw [pow_succ, succ_nsmul]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul ih hf

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroSubalgebra_of_isHomogeneousOfDegree_zero {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f 0) : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r :=
  Algebra.mem_iInf.mpr (fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D hf rfl)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_zero_of_mem_degreeZeroSubalgebra {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f 0 := by
  intro n hn
  exact Set.mem_singleton_iff.mpr (funext fun D =>
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff D f).1 (Algebra.mem_iInf.1 hf D) n (Finset.mem_coe.1 hn))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra (x : K) : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroSubalgebra_of_isHomogeneousOfDegree_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single 0 x)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R ↔ f ∈ R ∧ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r :=
  Algebra.mem_inf

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.degreeZeroPart_mono {R S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : R ≤ S) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S :=
  fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨h (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hx).1, (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hx).2⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mul_mem_adjoin_image_mul_of_mem_span {L : Type u} [CommRing L] [Algebra k L] (O : Subalgebra k L) (G : Set L) (u : L) {x : L}
    (hx : x ∈ Submodule.span O G) : x * u ∈ Algebra.adjoin k ((O : Set L) ∪ (fun g => g * u) '' G) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    change ((a : L) * x) * u ∈ _
    rw [mul_assoc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedGradedBlowup_of_mem_adjoin {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)) : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n :=
  (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G))
    (algebraMap _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (⟨x, hx⟩ : Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G))))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.le_normalizedGradedBlowup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : R ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n :=
  fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedGradedBlowup_of_mem_adjoin (Algebra.subset_adjoin (Or.inl hx))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mul_monomialInverse_mem_normalizedGradedBlowup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (c : K) (n : Fin r → ℤ) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ G) : x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedGradedBlowup_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedGradedBlowup_of_isIntegral (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (hz : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) z) : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_integralClosure_of_isIntegral _ z hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isIntegral_of_mem_normalizedGradedBlowup {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}
    {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hz : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) :
    IsIntegral (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)) z := hz

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_adjoin_degreeZeroPart_of_mem_degreeZeroSubalgebra {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R R') {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hy : y ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R')) (hw : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r) :
    y ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R') := by
  obtain ⟨t, ht, s, hts, hO, hs⟩ := h
  rw [hO] at hy
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin R (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 ht).1 hts hy
  have hz : y * t ^ N ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨hN, Subalgebra.mul_mem _ hw (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 ht).2 N)⟩
  have e : y = (y * t ^ N) * s ^ N := by rw [mul_assoc, ← mul_pow, hts, one_pow, mul_one]
  rw [e]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hz)) (Subalgebra.pow_mem _ hs N)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.hasEvenDegreeUnits_of_coordinates {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (h : ∀ D : Fin r, ∃ a : K, a ≠ 0 ∧ (single (2 • Pi.single D 1) a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D 1)) a⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R := by
  let M : AddSubgroup (Fin r → ℤ) :=
    { carrier := {m | ∃ a : K, a ≠ 0 ∧ (single (2 • m) a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧ (single (-(2 • m)) a⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R}
      zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero, ← AddMonoidAlgebra.one_def]; exact R.one_mem,
        by rw [smul_zero, neg_zero, inv_one, ← AddMonoidAlgebra.one_def]; exact R.one_mem⟩
      add_mem' := by
        rintro m m' ⟨a, ha, h1, h2⟩ ⟨b, hb, h3, h4⟩
        refine ⟨a * b, mul_ne_zero ha hb, ?_, ?_⟩
        · have e : (single (2 • (m + m')) (a * b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single (2 • m) a * single (2 • m') b := by
            rw [single_mul_single, smul_add]
          rw [e]; exact R.mul_mem h1 h3
        · have e : (single (-(2 • (m + m'))) (a * b)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
              single (-(2 • m)) a⁻¹ * single (-(2 • m')) b⁻¹ := by
            rw [single_mul_single, smul_add, neg_add, mul_inv]
          rw [e]; exact R.mul_mem h2 h4
      neg_mem' := by
        rintro m ⟨a, ha, h1, h2⟩
        refine ⟨a⁻¹, inv_ne_zero ha, ?_, ?_⟩
        · rw [smul_neg]; exact h2
        · rw [smul_neg, neg_neg, inv_inv]; exact h1 }
  intro m
  have hm : m ∈ M := by
    rw [← Finset.univ_sum_single m]
    refine AddSubgroup.sum_mem _ (fun D _ => ?_)
    have e : (Pi.single D (m D) : Fin r → ℤ) = m D • Pi.single D (1 : ℤ) := by
      ext j
      by_cases hj : j = D
      · subst hj; simp
      · simp [hj]
    rw [e]
    exact AddSubgroup.zsmul_mem _ (h D) _
  exact hm

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_normalizedGradedBlowup {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R R') (h' : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R' R) (hE : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R)
    (hE' : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R') (O : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hOdef : O = Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R'))
    {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c c' : K} {n n' : Fin r → ℤ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hg : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span O G') (hg' : (single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span O G)
    (hG' : G' ⊆ Submodule.span O G) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n') := by
  classical
  have hsat := @_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_adjoin_degreeZeroPart_of_mem_degreeZeroSubalgebra _ _ _ _ _ _ R R' h
  obtain ⟨c0, hc0Z, c0i, hc0, hO, hc0i⟩ := h
  obtain ⟨c1, hc1Z, c1i, hc1, hO', hc1i⟩ := h'
  rw [← hOdef] at hO hsat
  have hO'' : O = Algebra.adjoin k ((R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {c1i}) := by rw [hOdef, Set.union_comm]; exact hO'
  have hRB : R ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.le_normalizedGradedBlowup R G c n
  have hRB' : R' ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n' := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.le_normalizedGradedBlowup R' G' c' n'
  have hRO : R ≤ O := by rw [hOdef]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hR'O : R' ≤ O := by rw [hOdef]; exact fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hc0i' : c0i ∈ O := by rw [hO]; exact Algebra.subset_adjoin (Or.inr rfl)
  have c0R : c0 ∈ R := (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hc0Z).1
  have c1R : c1 ∈ R' := (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hc1Z).1
  have hc0h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree c0 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_zero_of_mem_degreeZeroSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hc0Z).2
  have hc1h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree c1 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_zero_of_mem_degreeZeroSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hc1Z).2
  have hggi : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 1 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc n
  have hg'g'i : (single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' = 1 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc' n'
  have hOQ : O ≤ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n') := by
    rw [hOdef]; exact Algebra.adjoin_mono (Set.union_subset_union hRB hRB')
  have hOP0 : O ≤ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {c0i}) := by
    rw [hO]; exact Algebra.adjoin_mono (Set.union_subset_union_left _ hRB)
  have hspan : ∀ {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}, x ∈ Submodule.span O G → ∀ (P : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), O ≤ P →
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ⊆ P → x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ P := by
    intro x hx P hOP hBP
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hOP hy) ?_) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mul_mem_adjoin_image_mul_of_mem_span O G (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) hx)
    rintro _ ⟨y, hy, rfl⟩
    exact hBP (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mul_monomialInverse_mem_normalizedGradedBlowup R c n hy)
  have hspan' : ∀ {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}, x ∈ Submodule.span O G' → ∀ (P : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), O ≤ P →
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ⊆ P → x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ∈ P := by
    intro x hx P hOP hBP
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hOP hy) ?_) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mul_mem_adjoin_image_mul_of_mem_span O G' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n') hx)
    rintro _ ⟨y, hy, rfl⟩
    exact hBP (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mul_monomialInverse_mem_normalizedGradedBlowup R' c' n' hy)
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) (hRB c0R) hc0
    (hspan hg' _ hOP0 (fun y hy => Algebra.subset_adjoin (Or.inl hy)))
  obtain ⟨a, ha0, hTa, hTia⟩ := hE (-(n' + -n))
  have hTTi : (single (2 • -(n' + -n)) a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (-(2 • -(n' + -n))) a⁻¹ = 1 := by
    rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ ha0, ← AddMonoidAlgebra.one_def]
  have htt : (c0 * ((single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * c0 ^ N)) * (c0i ^ (N + 1) * (single n c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n')) = 1 := by
    rw [show (c0 * ((single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * c0 ^ N)) * (c0i ^ (N + 1) * (single n c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n')) =
      (c0 * c0i) ^ (N + 1) * (single n c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) * (single n' c' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n') by ring, hc0, hggi, hg'g'i]
    simp
  set t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := c0 * ((single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * c0 ^ N) with ht_def
  set tinv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := c0i ^ (N + 1) * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n') with htinv_def
  set T : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single (2 • -(n' + -n)) a with hT_def
  set Ti : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single (-(2 • -(n' + -n))) a⁻¹ with hTi_def
  have htB : t ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n := Subalgebra.mul_mem _ (hRB c0R) hN
  have hth : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree t (0 + (n' + -n + N • 0)) :=
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul hc0h (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single n' c')
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_monomialInverse c n)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_pow hc0h N))
  have ht0h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (t * t * T) 0 := by
    have := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul hth hth) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single (2 • -(n' + -n)) a)
    have e : (0 + (n' + -n + N • (0 : Fin r → ℤ))) + (0 + (n' + -n + N • 0)) + 2 • -(n' + -n) = 0 := by
      rw [smul_zero, add_zero, zero_add, two_smul]; abel
    rwa [e] at this
  have ht0B : t * t * T ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ htB htB) (hRB hTa)
  have ht0 : (t * t * T) * (tinv * tinv * Ti) = 1 := by
    rw [show (t * t * T) * (tinv * tinv * Ti) = (t * tinv) * (t * tinv) * (T * Ti) by ring, htt, hTTi, mul_one, mul_one]
  refine ⟨t * t * T, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨ht0B, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroSubalgebra_of_isHomogeneousOfDegree_zero ht0h⟩, tinv * tinv * Ti, ht0, ?_, ?_⟩
  · set P := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {tinv * tinv * Ti}) with hPdef
    have hBP : (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ⊆ P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hs0 : tinv * tinv * Ti ∈ P := Algebra.subset_adjoin (Or.inr rfl)
    have htinvP : tinv ∈ P := by
      have e : tinv = (t * T) * (tinv * tinv * Ti) := by
        linear_combination (-tinv * T * Ti) * htt + (-tinv) * hTTi
      rw [e]; exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hBP htB) (hBP (hRB hTa))) hs0
    have hc0iP : c0i ∈ P := by
      have e : c0i = ((single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * c0 ^ N) * tinv := by
        linear_combination (-c0i) * htt + (((single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * c0 ^ N) * tinv) * hc0
      rw [e]; exact Subalgebra.mul_mem _ (hBP hN) htinvP
    have hOP : O ≤ P := by
      rw [hO]
      exact Algebra.adjoin_le (Set.union_subset (fun x hx => hBP (hRB hx)) (by
        rintro _ rfl; exact hc0iP))
    have hgg'P : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ∈ P := by
      have e : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' = c0 ^ (N + 1) * tinv := by
        rw [htinv_def, show c0 ^ (N + 1) * (c0i ^ (N + 1) * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n')) =
          (c0 * c0i) ^ (N + 1) * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n') by ring, hc0, one_pow, one_mul]
      rw [e]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hBP (hRB c0R)) _) htinvP
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.adjoin_union_eq_adjoin_inv (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n') (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedGradedBlowup_of_isIntegral R G c n) ht0B ht0 ?_ _ ?_
      (fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isIntegral_of_mem_normalizedGradedBlowup hz)
    · set Q := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n')
      have hgQ : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ∈ Q :=
        hspan' hg Q hOQ (fun x hx => Algebra.subset_adjoin (Or.inr hx))
      have htQ : tinv ∈ Q := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hOQ hc0i') _) hgQ
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ htQ htQ)
        (Algebra.subset_adjoin (Or.inl (hRB hTia)))
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => hOP (hR'O hx)) ?_)
      rintro _ ⟨x, hx, rfl⟩
      have e : x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' = (x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n') := by
        rw [show (x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n') =
          x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) by ring, hggi, mul_one]
      show x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ∈ P
      rw [e]
      exact Subalgebra.mul_mem _ (hspan (hG' hx) P hOP hBP) hgg'P
  · set Z := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n'))
    have hZ1 : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R') ≤ Z :=
      Algebra.adjoin_mono (Set.union_subset_union (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.degreeZeroPart_mono hRB) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.degreeZeroPart_mono hRB'))
    have hZ2 : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ≤ Z := by
      rw [Set.union_comm]; exact hZ1
    have hP1 : O ≤ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {c1i}) := by
      rw [hO'']; exact Algebra.adjoin_mono (Set.union_subset_union_left _ hRB')
    obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R' G' c' n') (hRB' c1R) hc1
      (hspan' hg _ hP1 (fun y hy => Algebra.subset_adjoin (Or.inl hy)))
    obtain ⟨a', ha'0, hXa, hXia⟩ := hE' (n' + -n)
    have hXXi : (single (2 • (n' + -n)) a' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (-(2 • (n' + -n))) a'⁻¹ = 1 := by
      rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ ha'0, ← AddMonoidAlgebra.one_def]
    set b' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' * c1 ^ M with hb'_def
    have hb'h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree b' (n + -n' + M • 0) :=
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single n c) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_monomialInverse c' n'))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_pow hc1h M)
    have hw1h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (b' * b' * single (2 • (n' + -n)) a') 0 := by
      have := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul hb'h hb'h) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single (2 • (n' + -n)) a')
      have e : (n + -n' + M • (0 : Fin r → ℤ)) + (n + -n' + M • 0) + 2 • (n' + -n) = 0 := by
        rw [smul_zero, add_zero, two_smul]; abel
      rwa [e] at this
    have hw1Z : b' * b' * single (2 • (n' + -n)) a' ∈ Z :=
      Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hM hM) (hRB' hXa),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroSubalgebra_of_isHomogeneousOfDegree_zero hw1h⟩))
    have hw2h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((single (-(2 • (n' + -n))) a'⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * Ti) 0 := by
      have := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single (-(2 • (n' + -n))) a'⁻¹) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single (-(2 • -(n' + -n))) a⁻¹)
      have e : -(2 • (n' + -n)) + -(2 • -(n' + -n)) = (0 : Fin r → ℤ) := by rw [smul_neg, neg_neg, neg_add_cancel]
      rwa [e] at this
    have hw2Z : (single (-(2 • (n' + -n))) a'⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * Ti ∈ Z :=
      hZ1 (hsat (Subalgebra.mul_mem _ (hR'O hXia) (hRO hTia)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroSubalgebra_of_isHomogeneousOfDegree_zero hw2h))
    have e : tinv * tinv * Ti = c0i ^ (2 * (N + 1)) * (b' * b' * single (2 • (n' + -n)) a') * c1i ^ (2 * M) *
        ((single (-(2 • (n' + -n))) a'⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * Ti) := by
      have e1 : c0i ^ (2 * (N + 1)) * (b' * b' * single (2 • (n' + -n)) a') * c1i ^ (2 * M) *
          ((single (-(2 • (n' + -n))) a'⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * Ti) =
          tinv * tinv * Ti * ((c1 * c1i) ^ (2 * M) *
            ((single (2 • (n' + -n)) a' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (-(2 • (n' + -n))) a'⁻¹)) := by
        rw [hb'_def, htinv_def]; ring
      rw [e1, hc1, hXXi, one_pow, one_mul, mul_one]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hZ1 hc0i) _) hw1Z)
      (Subalgebra.pow_mem _ (hZ2 hc1i) _)) hw2Z

end

end Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
