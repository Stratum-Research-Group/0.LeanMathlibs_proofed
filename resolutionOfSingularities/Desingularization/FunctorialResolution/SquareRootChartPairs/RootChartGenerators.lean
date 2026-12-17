import Desingularization.FunctorialResolution.ChainConstruction.AdjoiningInverses
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedChartPairs.AdmissibleElements
namespace Desingularization.FunctorialResolution.SquareRootChartPairs.RootChartGenerators
universe u

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.baseChart_pair {𝔠 IS 𝔞d : Ideal A} {𝔡 : Fin r → Ideal A} {c s α c' s' α' : A} {δ δ' : Fin r → A}
    {O Of' O' : Subalgebra k (FractionRing A)} {φ' : FractionRing A} {l l' : Fin r → FractionRing A}
    {RS' : Set (FractionRing A)}
    (hc0 : c ≠ 0) (hs0 : s ≠ 0) (hα0 : α ≠ 0) (hδ0 : ∀ D, δ D ≠ 0)
    (hc0' : c' ≠ 0) (hs0' : s' ≠ 0) (hα0' : α' ≠ 0) (hδ0' : ∀ D, δ' D ≠ 0)
    (hc : c ∈ 𝔠) (hs : s ∈ IS) (hα : α ∈ 𝔞d) (hδ : ∀ D, δ D ∈ 𝔡 D)
    (hc' : c' ∈ 𝔠) (hs' : s' ∈ IS) (hα' : α' ∈ 𝔞d) (hδ' : ∀ D, δ' D ∈ 𝔡 D)
    (r2 : ∀ y ∈ 𝔠, algebraMap A _ y / algebraMap A _ c ∈ O)
    (r3 : ∀ y ∈ IS, algebraMap A _ y / algebraMap A _ s ∈ O)
    (r4 : ∀ (_ : Fin r), ∀ y ∈ 𝔞d, algebraMap A _ y / algebraMap A _ α ∈ O)
    (r5 : ∀ D, ∀ y ∈ 𝔡 D, algebraMap A _ y / algebraMap A _ (δ D) ∈ O)
    (r2' : ∀ y ∈ 𝔠, algebraMap A _ y / algebraMap A _ c' ∈ O')
    (r3' : ∀ y ∈ IS, algebraMap A _ y / algebraMap A _ s' ∈ O')
    (r4' : ∀ (_ : Fin r), ∀ y ∈ 𝔞d, algebraMap A _ y / algebraMap A _ α' ∈ O')
    (r5' : ∀ D, ∀ y ∈ 𝔡 D, algebraMap A _ y / algebraMap A _ (δ' D) ∈ O')
    (hRS' : ∀ z ∈ RS', z = 1 ∨ (∃ y ∈ 𝔠, z = algebraMap A _ y / algebraMap A _ c') ∨
      (∃ y ∈ IS, z = algebraMap A _ y / algebraMap A _ s') ∨
      (∃ (_ : Fin r), ∃ y ∈ 𝔞d, z = algebraMap A _ y / algebraMap A _ α') ∨
      ∃ D, ∃ y ∈ 𝔡 D, z = algebraMap A _ y / algebraMap A _ (δ' D))
    (hint' : ∀ x ∈ Of', IsIntegral (Algebra.adjoin A RS') x)
    (hφ' : φ' ∈ Of') (hφ0' : φ' ≠ 0) (hφi' : φ'⁻¹ ∈ O')
    (hO' : O' ≤ Algebra.adjoin k ((Of' : Set (FractionRing A)) ∪ {φ'⁻¹}))
    (hIC : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsIntegrallyClosedSubalgebra O) (hl : ∀ D, l D = algebraMap A _ (δ D) / algebraMap A _ α)
    (hl' : ∀ D, l' D = algebraMap A _ (δ' D) / algebraMap A _ α') :
    ∃ E ∈ O, E ≠ 0 ∧ E⁻¹ ∈ O' ∧ O' ≤ Algebra.adjoin k ((O : Set (FractionRing A)) ∪ {E⁻¹}) ∧
      ∀ D, l D / l' D ∈ Algebra.adjoin k ((O : Set (FractionRing A)) ∪ O') := by
  have nz : ∀ {a : A}, a ≠ 0 → algebraMap A (FractionRing A) a ≠ 0 := fun h =>
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 h
  have hAO : ∀ a : A, algebraMap A (FractionRing A) a ∈ O := fun a => by
    have h := r2 (a * c) (Ideal.mul_mem_left _ a hc)
    rwa [map_mul, mul_div_assoc, div_self (nz hc0), mul_one] at h
  set F1 := algebraMap A (FractionRing A) c' / algebraMap A _ c with hF1
  set F2 := algebraMap A (FractionRing A) s' / algebraMap A _ s with hF2
  set q : Fin r → FractionRing A := fun D => (algebraMap A (FractionRing A) α' / algebraMap A _ α) *
    (algebraMap A (FractionRing A) (δ' D) / algebraMap A _ (δ D)) with hq
  set P := ∏ D, q D with hP
  set e := F1 * F2 * P with he
  have hF1O : F1 ∈ O := r2 _ hc'
  have hF2O : F2 ∈ O := r3 _ hs'
  have hqO : ∀ D, q D ∈ O := fun D => O.mul_mem (r4 D _ hα') (r5 D _ (hδ' D))
  have hPO : P ∈ O := Subalgebra.prod_mem _ fun D _ => hqO D
  have heO : e ∈ O := O.mul_mem (O.mul_mem hF1O hF2O) hPO
  have hF10 : F1 ≠ 0 := div_ne_zero (nz hc0') (nz hc0)
  have hF20 : F2 ≠ 0 := div_ne_zero (nz hs0') (nz hs0)
  have hq0 : ∀ D, q D ≠ 0 := fun D =>
    mul_ne_zero (div_ne_zero (nz hα0') (nz hα0)) (div_ne_zero (nz (hδ0' D)) (nz (hδ0 D)))
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun D _ => hq0 D
  have he0 : e ≠ 0 := mul_ne_zero (mul_ne_zero hF10 hF20) hP0
  have heinv : e⁻¹ = (algebraMap A (FractionRing A) c / algebraMap A _ c') *
      (algebraMap A (FractionRing A) s / algebraMap A _ s') *
      ∏ D, ((algebraMap A (FractionRing A) α / algebraMap A _ α') *
        (algebraMap A (FractionRing A) (δ D) / algebraMap A _ (δ' D))) := by
    rw [he, hP, mul_inv, mul_inv, ← Finset.prod_inv_distrib, hF1, hF2, inv_div, inv_div]
    congr 1
    refine Finset.prod_congr rfl fun D _ => ?_
    rw [hq]; simp only [mul_inv, inv_div]
  have heO' : e⁻¹ ∈ O' := by
    rw [heinv]
    exact O'.mul_mem (O'.mul_mem (r2' _ hc) (r3' _ hs))
      (Subalgebra.prod_mem _ fun D _ => O'.mul_mem (r4' D _ hα) (r5' D _ (hδ D)))
  set T := Algebra.adjoin k ((O : Set (FractionRing A)) ∪ {e⁻¹}) with hT
  have hOT : ∀ x ∈ O, x ∈ T := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have heT : e⁻¹ ∈ T := Algebra.subset_adjoin (Or.inr rfl)
  have hF12i : (F1 * F2)⁻¹ ∈ T := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.inv_mem_of_mul_inv_mem (x := F1 * F2) (y := P) (hOT _ hPO) heT he0
  have hPi : P⁻¹ ∈ T := by
    have h1 : P * (F1 * F2) = e := by rw [he]; ring
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.inv_mem_of_mul_inv_mem (x := P) (y := F1 * F2) (hOT _ (O.mul_mem hF1O hF2O)) (by rw [h1]; exact heT)
      (by rw [h1]; exact he0)
  have hF1i : F1⁻¹ ∈ T := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.inv_mem_of_mul_inv_mem (x := F1) (y := F2) (hOT _ hF2O) hF12i (mul_ne_zero hF10 hF20)
  have hF2i : F2⁻¹ ∈ T := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.inv_mem_of_mul_inv_mem (x := F2) (y := F1) (hOT _ hF1O) (by rw [mul_comm]; exact hF12i)
    (mul_ne_zero hF20 hF10)
  have hqi : ∀ D, (q D)⁻¹ ∈ T := fun D => by
    have h1 : q D * ∏ D' ∈ Finset.univ.erase D, q D' = P :=
      Finset.mul_prod_erase Finset.univ q (Finset.mem_univ D)
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.inv_mem_of_mul_inv_mem (x := q D) (hOT _ (Subalgebra.prod_mem _ fun D' _ => hqO D')) (by rw [h1]; exact hPi)
      (by rw [h1]; exact hP0)
  have hαi : ∀ (_ : Fin r), algebraMap A (FractionRing A) α / algebraMap A _ α' ∈ T := fun D => by
    rw [← inv_div]
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.inv_mem_of_mul_inv_mem (x := algebraMap A (FractionRing A) α' / algebraMap A _ α) (hOT _ (r5 D _ (hδ' D)))
      (hqi D) (hq0 D)
  have hδi : ∀ D, algebraMap A (FractionRing A) (δ D) / algebraMap A _ (δ' D) ∈ T := fun D => by
    rw [← inv_div]
    have h1 : (algebraMap A (FractionRing A) (δ' D) / algebraMap A _ (δ D)) *
        (algebraMap A (FractionRing A) α' / algebraMap A _ α) = q D := by rw [hq]; ring
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.inv_mem_of_mul_inv_mem (hOT _ (r4 D _ hα')) (by rw [h1]; exact hqi D) (by rw [h1]; exact hq0 D)
  have hci : algebraMap A (FractionRing A) c / algebraMap A _ c' ∈ T := by rw [← inv_div]; exact hF1i
  have hsi : algebraMap A (FractionRing A) s / algebraMap A _ s' ∈ T := by rw [← inv_div]; exact hF2i
  have hRT : ∀ z ∈ RS', z ∈ T := by
    intro z hz
    rcases hRS' z hz with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨D, y, hy, rfl⟩ | ⟨D, y, hy, rfl⟩
    · exact T.one_mem
    · have e1 : algebraMap A (FractionRing A) y / algebraMap A _ c' =
          (algebraMap A (FractionRing A) y / algebraMap A _ c) *
            (algebraMap A (FractionRing A) c / algebraMap A _ c') := by
        field_simp [nz hc0, nz hc0']
      rw [e1]; exact T.mul_mem (hOT _ (r2 y hy)) hci
    · have e1 : algebraMap A (FractionRing A) y / algebraMap A _ s' =
          (algebraMap A (FractionRing A) y / algebraMap A _ s) *
            (algebraMap A (FractionRing A) s / algebraMap A _ s') := by
        field_simp [nz hs0, nz hs0']
      rw [e1]; exact T.mul_mem (hOT _ (r3 y hy)) hsi
    · have e1 : algebraMap A (FractionRing A) y / algebraMap A _ α' =
          (algebraMap A (FractionRing A) y / algebraMap A _ α) *
            (algebraMap A (FractionRing A) α / algebraMap A _ α') := by
        field_simp [nz hα0, nz hα0']
      rw [e1]; exact T.mul_mem (hOT _ (r4 D y hy)) (hαi D)
    · have e1 : algebraMap A (FractionRing A) y / algebraMap A _ (δ' D) =
          (algebraMap A (FractionRing A) y / algebraMap A _ (δ D)) *
            (algebraMap A (FractionRing A) (δ D) / algebraMap A _ (δ' D)) := by
        field_simp [nz (hδ0 D), nz (hδ0' D)]
      rw [e1]; exact T.mul_mem (hOT _ (r5 D y hy)) (hδi D)
  have hAT : ∀ x ∈ Algebra.adjoin A RS', x ∈ T := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hRT x hx
    | algebraMap a => exact hOT _ (hAO a)
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  have hICT : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsIntegrallyClosedSubalgebra T := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integrallyClosedIn_adjoin_inv hIC heO (mul_inv_cancel₀ he0)
  have hOfT : ∀ x ∈ Of', x ∈ T := fun x hx => hICT x (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.isIntegral_of_isIntegral_of_subset _ T hAT (hint' x hx))
  obtain ⟨u, hu, m, hφu⟩ := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_eq_mul_inv_pow_of_mem_adjoin O heO (mul_inv_cancel₀ he0) (hOfT _ hφ')
  have hu0 : u ≠ 0 := by rintro rfl; exact hφ0' (by rw [hφu, zero_mul])
  refine ⟨e * u, O.mul_mem heO hu, mul_ne_zero he0 hu0, ?_, ?_, fun D => ?_⟩
  · have e1 : (e * u)⁻¹ = e⁻¹ * (φ'⁻¹ * e⁻¹ ^ m) := by rw [hφu]; field_simp
    rw [e1]; exact O'.mul_mem heO' (O'.mul_mem hφi' (O'.pow_mem heO' _))
  · set T2 := Algebra.adjoin k ((O : Set (FractionRing A)) ∪ {(e * u)⁻¹})
    have hE2 : (e * u)⁻¹ ∈ T2 := Algebra.subset_adjoin (Or.inr rfl)
    have hOT2 : ∀ x ∈ O, x ∈ T2 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have heT2 : e⁻¹ ∈ T2 := by
      have e1 : e⁻¹ = u * (e * u)⁻¹ := by field_simp
      rw [e1]; exact T2.mul_mem (hOT2 _ hu) hE2
    have hTT2 : T ≤ T2 := Algebra.adjoin_le (Set.union_subset hOT2 (Set.singleton_subset_iff.2 heT2))
    have hφT2 : φ'⁻¹ ∈ T2 := by
      have e1 : φ'⁻¹ = e ^ (m + 1) * (e * u)⁻¹ := by
        have h1 : (u * e⁻¹ ^ m) * (e ^ (m + 1) * (e * u)⁻¹) = 1 := by
          calc (u * e⁻¹ ^ m) * (e ^ (m + 1) * (e * u)⁻¹) = (u * u⁻¹) * (e⁻¹ * e) ^ m * (e * e⁻¹) := by
                rw [mul_inv]; ring
            _ = 1 := by
                rw [mul_inv_cancel₀ hu0, inv_mul_cancel₀ he0, mul_inv_cancel₀ he0, one_pow, one_mul,
                  one_mul]
        rw [hφu]; exact (eq_inv_of_mul_eq_one_right h1).symm
      rw [e1]; exact T2.mul_mem (T2.pow_mem (hOT2 _ heO) _) hE2
    exact le_trans hO' (Algebra.adjoin_le (Set.union_subset (fun x hx => hTT2 (hOfT x hx))
      (Set.singleton_subset_iff.2 hφT2)))
  · have e1 : l D / l' D = (algebraMap A (FractionRing A) α' / algebraMap A _ α) *
        (algebraMap A (FractionRing A) (δ D) / algebraMap A _ (δ' D)) := by
      rw [hl, hl']; field_simp [nz hα0, nz hα0', nz (hδ0 D), nz (hδ0' D)]
    rw [e1]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (r4 D _ hα')))
      (Algebra.subset_adjoin (Or.inr (r5' D _ (hδ D))))

end

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.rootChartGenerators_le_rootChart (O : Subalgebra k K) (l : Fin r → K) : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.le_integralClosure_restrictScalars _

theorem _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart {O : Subalgebra k K} (l : Fin r → K) {x : K} (hx : x ∈ O) :
    (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.rootChartGenerators_le_rootChart O l (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))

theorem _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_of_mem_adjoin {Z : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {S : Set K} (hS : ∀ x ∈ S, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Z) {x : K}
    (hx : x ∈ Algebra.adjoin k S) : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Z := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap a => exact Z.algebraMap_mem a
  | add x y _ _ hx hy => rw [single_add]; exact Z.add_mem hx hy
  | mul x y _ _ hx hy =>
    have e : (single 0 (x * y) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 x * single 0 y := by rw [single_mul_single, add_zero]
    rw [e]; exact Z.mul_mem hx hy

theorem _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.adjoin_rootChart_pair_eq {O O' : Subalgebra k K} {l l' : Fin r → K} {E : K} (hE : E ∈ O) (hE0 : E ≠ 0)
    (hl0 : ∀ D, l D ≠ 0) (hl0' : ∀ D, l' D ≠ 0) (hO' : O' ≤ Algebra.adjoin k ((O : Set K) ∪ {E⁻¹}))
    (hr : ∀ D, l D / l' D ∈ Algebra.adjoin k ((O : Set K) ∪ {E⁻¹}))
    (hr' : ∀ D, l' D / l D ∈ Algebra.adjoin k ((O : Set K) ∪ {E⁻¹})) (hEi : E⁻¹ ∈ O') :
    Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {single 0 E⁻¹}) := by
  set Z2 := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {single 0 E⁻¹})
  have hYZ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, x ∈ Z2 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hεi : (single 0 E⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Z2 := Algebra.subset_adjoin (Or.inr rfl)
  have hεε : (single 0 E : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 E⁻¹ = 1 := by
    rw [single_mul_single, add_zero, mul_inv_cancel₀ hE0]; rfl
  have hs : ∀ x ∈ Algebra.adjoin k ((O : Set K) ∪ {E⁻¹}), (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Z2 := by
    intro x hx
    refine _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_of_mem_adjoin (fun y hy => ?_) hx
    rcases hy with hy | hy
    · exact hYZ _ (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart l hy)
    · rw [Set.mem_singleton_iff.1 hy]; exact hεi
  have hICY : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsIntegrallyClosedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) := _root_.Desingularization.FunctorialResolution.ChainConstruction.isIntegrallyClosedSubalgebra_integralClosure (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l)
  have hY' : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l' ≤ Z2 := by
    refine _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integralClosure_le_of_integrallyClosedIn (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.integrallyClosedIn_adjoin_inv hICY (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart l hE) hεε) (Algebra.adjoin_le ?_)
    rintro x (((⟨y, hy, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩)
    · exact hs y (hO' hy)
    · exact hYZ _ (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.rootChartGenerators_le_rootChart O l (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩)))))
    · have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l' D)⁻¹ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ * single 0 (l D / l' D) := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, single_mul_single, add_zero]; congr 1; field_simp [hl0 D, hl0' D]
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l' D)⁻¹ ∈ Z2
      rw [e]
      exact Z2.mul_mem (hYZ _ (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.rootChartGenerators_le_rootChart O l (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))))
        (hs _ (hr D))
    · have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l' D) = _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) * single 0 (l' D / l D) := by
        rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, single_mul_single, add_zero]; congr 1; field_simp [hl0 D]
      show _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l' D) ∈ Z2
      rw [e]
      exact Z2.mul_mem (hYZ _ (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.rootChartGenerators_le_rootChart O l (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))))
        (hs _ (hr' D))
  exact le_antisymm (Algebra.adjoin_le (Set.union_subset hYZ fun x hx => hY' hx))
    (Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx))
      (Set.singleton_subset_iff.2 (Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart l' hEi))))))

end

end

end Desingularization.FunctorialResolution.SquareRootChartPairs.RootChartGenerators
