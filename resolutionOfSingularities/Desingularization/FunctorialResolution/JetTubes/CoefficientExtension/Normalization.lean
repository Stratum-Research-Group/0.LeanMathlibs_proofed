import Desingularization.Functorial.StableCharts.StableCharts
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

open MvPolynomial Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

theorem exists_clear_denominators (B : Subalgebra k K) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B) {σ : Type*} (a : MvPolynomial σ K) :
    ∃ d : B, (d : K) ≠ 0 ∧ ∃ P : MvPolynomial σ B, MvPolynomial.map B.val.toRingHom P = C (d : K) * a := by
  refine MvPolynomial.induction_on' a (fun m c => ?_) (fun p q hp hq => ?_)
  · obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hB c
    refine ⟨⟨y, hy⟩, hy0, monomial m ⟨x, hx⟩, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    simp [mul_div_cancel₀ _ hy0]
  · obtain ⟨d₁, hd₁, P₁, hP₁⟩ := hp
    obtain ⟨d₂, hd₂, P₂, hP₂⟩ := hq
    refine ⟨d₁ * d₂, by simpa using mul_ne_zero hd₁ hd₂, C d₂ * P₁ + C d₁ * P₂, ?_⟩
    simp only [map_add, map_mul, map_C, hP₁, hP₂, Subalgebra.coe_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
    ring

theorem isFractionRing_of_isFrac (B : Subalgebra k K) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B) : IsFractionRing B K := by
  haveI : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).mpr Subtype.val_injective
  refine IsFractionRing.of_field B K (fun z => ?_)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hB z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_of_normal (B : Subalgebra k K) (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal B) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B) : IsIntegrallyClosed B := by
  haveI := isFractionRing_of_isFrac B hB
  exact (isIntegrallyClosed_iff K).mpr (fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩)

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  intro n
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | succ n ih =>
    haveI := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

theorem isIntegrallyClosed_groupVariables (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed (MvPolynomial (Coordinate r L) R) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Coordinate r L)
  haveI := isIntegrallyClosed_mvPolynomial_fin R n
  exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv R e).toRingEquiv.symm

theorem isFractionRing_extension (B : Subalgebra k K) (hB : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B) :
    @IsFractionRing (MvPolynomial (Coordinate r L) B) _ (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) _ (Desingularization.Functorial.StableCharts.toFunctionField r L B).toAlgebra := by
  letI := (Desingularization.Functorial.StableCharts.toFunctionField r L B).toAlgebra
  have hφ := Desingularization.Functorial.StableCharts.toFunctionField_injective (r := r) (L := L) B
  refine (isLocalization_iff_isLocalizationMap _ _).mpr ⟨fun y => ?_, fun z => ?_, fun {a b} hab => ?_⟩
  · exact (Ne.isUnit ((map_ne_zero_iff _ hφ).mpr (nonZeroDivisors.ne_zero y.2)))
  swap
  · exact ⟨1, by simpa using hφ hab⟩
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Coordinate r L) K) z
  obtain ⟨d, hd, P, hP⟩ := exists_clear_denominators B hB x
  obtain ⟨e, he, Q, hQ⟩ := exists_clear_denominators B hB y
  have hCdQ : C d * Q ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.map B.val.toRingHom) h0
    rw [map_mul, map_C, hQ, map_zero] at h1
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hd (by simpa using h2)
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact he (by simpa using h3)
      · exact nonZeroDivisors.ne_zero hy h3
  refine ⟨(C e * P, ⟨C d * Q, mem_nonZeroDivisors_of_ne_zero hCdQ⟩), ?_⟩
  have hinj := IsFractionRing.injective (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
  have hy0 : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) y ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hy)
  have hd0 : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (C (d : K)) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (by simpa using hd)
  have he0 : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (C (e : K)) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (by simpa using he)
  simp only [RingHom.algebraMap_toAlgebra, map_mul, Desingularization.Functorial.StableCharts.toFunctionField_apply, MvPolynomial.map_C, hP, hQ]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val]
  field_simp

private theorem exists_mul_pow_eq_of_mem_adjoin {F : Type*} [Field F] [Algebra k F] {A : Type*} [CommRing A]
    (φ : A →+* F) (s : A) {G : Set F}
    (hk : ∀ c : k, ∃ a : A, ∃ n : ℕ, algebraMap k F c * φ s ^ n = φ a)
    (hG : ∀ x ∈ G, ∃ a : A, ∃ n : ℕ, x * φ s ^ n = φ a) {x : F} (hx : x ∈ Algebra.adjoin k G) :
    ∃ a : A, ∃ n : ℕ, x * φ s ^ n = φ a := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c => exact hk c
  | add x y _ _ hx hy =>
    obtain ⟨a, n, ha⟩ := hx
    obtain ⟨b, m, hb⟩ := hy
    refine ⟨a * s ^ m + b * s ^ n, n + m, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, n, ha⟩ := hx
    obtain ⟨b, m, hb⟩ := hy
    refine ⟨a * b, n + m, ?_⟩
    rw [map_mul, ← ha, ← hb]
    ring

private theorem mem_of_isIntegral_of_away {F : Type u} [Field F] [Algebra k F] {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] (φ : A →+* F) (hφ : Function.Injective φ) (hsurj : ∀ z : F, ∃ a b, z = φ a / φ b)
    (R : Subalgebra k F) (s : A) (hs : s ≠ 0) (hA : ∀ a, φ a ∈ R) (hsinv : (φ s)⁻¹ ∈ R)
    (hR : ∀ x ∈ R, ∃ a : A, ∃ n : ℕ, x * φ s ^ n = φ a) {z : F} (hz : IsIntegral R z) : z ∈ R := by
  have hφs : φ s ≠ 0 := (map_ne_zero_iff φ hφ).mpr hs
  letI : Algebra A R := (φ.codRestrict R hA).toAlgebra
  haveI : IsLocalization (Submonoid.powers s) R := by
    refine (isLocalization_iff_isLocalizationMap (Submonoid.powers s) R).mpr ⟨fun y => ?_, fun x => ?_, fun {a b} hab => ?_⟩
    · obtain ⟨n, hn⟩ := y.2
      refine IsUnit.of_mul_eq_one ⟨(φ s)⁻¹ ^ n, pow_mem hsinv n⟩ ?_
      apply Subtype.ext
      simp [RingHom.algebraMap_toAlgebra, ← hn, hφs]
    · obtain ⟨a, n, h⟩ := hR x x.2
      exact ⟨(a, ⟨s ^ n, n, rfl⟩), Subtype.ext (by simpa [RingHom.algebraMap_toAlgebra] using h)⟩
    · exact ⟨1, by simpa using hφ (congrArg Subtype.val hab)⟩
  haveI hic : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization R (Submonoid.powers s) (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  haveI : IsFractionRing R F := isFractionRing_of_isFrac R (fun x => by
    obtain ⟨a, b, rfl⟩ := hsurj x
    by_cases hb : φ b = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hb]⟩
    · exact ⟨φ a, hA a, φ b, hA b, hb, rfl⟩)
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp hic hz
  rw [← hy]
  exact y.2

theorem mem_localizedExtension_of_isIntegral (B : Subalgebra k K) (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal B) (hF : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hh : h ∈ coordinateRing r L B) {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hz : IsIntegral (localizedCoordinateRing r L B h) z) : z ∈ localizedCoordinateRing r L B h := by
  haveI : IsIntegrallyClosed B := isIntegrallyClosed_of_normal B hN hF
  haveI := isIntegrallyClosed_groupVariables (r := r) (L := L) B
  have hinj := Desingularization.Functorial.StableCharts.toFunctionField_injective (r := r) (L := L) B
  have hsurj : ∀ w, ∃ a b, w = Desingularization.Functorial.StableCharts.toFunctionField r L B a / Desingularization.Functorial.StableCharts.toFunctionField r L B b := by
    letI := (Desingularization.Functorial.StableCharts.toFunctionField r L B).toAlgebra
    haveI := isFractionRing_extension (r := r) (L := L) B hF
    intro w
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Coordinate r L) B) w
    exact ⟨a, b, rfl⟩
  have hdet : determinant r L B ≠ 0 := fun h0 => by
    have := Desingularization.Functorial.StableCharts.toFunctionField_det (r := r) (L := L) B
    rw [h0, map_zero] at this
    exact Desingularization.Functorial.StableCharts.det_ne_zero K this.symm
  have hdet0 : Desingularization.Functorial.StableCharts.toFunctionField r L B (determinant r L B) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hdet
  obtain ⟨P, N, hP⟩ := Desingularization.Functorial.StableCharts.hasPowerDenominator_det_of_mem B hh
  have hcoord : ∀ a, Desingularization.Functorial.StableCharts.toFunctionField r L B a ∈ localizedCoordinateRing r L B h :=
    fun a => Desingularization.Functorial.StableCharts.mem_away_of_mem B h (Desingularization.Functorial.StableCharts.toFunctionField_mem B a)
  have hdinv : (Desingularization.Functorial.StableCharts.toFunctionField r L B (determinant r L B))⁻¹ ∈ localizedCoordinateRing r L B h :=
    Desingularization.Functorial.StableCharts.mem_away_of_mem B h (Desingularization.Functorial.StableCharts.det_inv_mem B)
  have hloc : localizedCoordinateRing r L B h = Algebra.adjoin k ((coordinateRing r L B : Set _) ∪ {h⁻¹}) := by
    unfold localizedCoordinateRing; rfl
  by_cases h0 : h = 0
  · refine mem_of_isIntegral_of_away _ hinj hsurj _ (determinant r L B) hdet hcoord hdinv ?_ hz
    have key : ∀ x ∈ coordinateRing r L B, ∃ a : MvPolynomial (Coordinate r L) B, ∃ n : ℕ,
        x * Desingularization.Functorial.StableCharts.toFunctionField r L B (determinant r L B) ^ n = Desingularization.Functorial.StableCharts.toFunctionField r L B a := by
      intro x hx
      obtain ⟨a, n, ha⟩ := Desingularization.Functorial.StableCharts.hasPowerDenominator_det_of_mem B hx
      exact ⟨a, n, ha⟩
    intro x hx
    rw [hloc] at hx
    refine exists_mul_pow_eq_of_mem_adjoin _ _ (fun c => key _ (Subalgebra.algebraMap_mem _ c)) ?_ hx
    rintro y (hy | hy)
    · exact key y hy
    · rw [Set.mem_singleton_iff.mp hy, h0, inv_zero]
      exact ⟨0, 0, by simp⟩
  · have hP0 : Desingularization.Functorial.StableCharts.toFunctionField r L B P ≠ 0 := by
      rw [← hP]; exact mul_ne_zero h0 (pow_ne_zero _ hdet0)
    have hs : determinant r L B * P ≠ 0 :=
      mul_ne_zero hdet (fun hP' => hP0 (by rw [hP', map_zero]))
    have hsinv : (Desingularization.Functorial.StableCharts.toFunctionField r L B (determinant r L B * P))⁻¹ ∈ localizedCoordinateRing r L B h := by
      rw [map_mul, mul_inv, ← hP, mul_inv, ← inv_pow]
      exact mul_mem hdinv (mul_mem (Desingularization.Functorial.StableCharts.inv_mem_away B h) (pow_mem hdinv N))
    refine mem_of_isIntegral_of_away _ hinj hsurj _ (determinant r L B * P) hs hcoord hsinv ?_ hz
    have key : ∀ x ∈ coordinateRing r L B, ∃ a : MvPolynomial (Coordinate r L) B, ∃ n : ℕ,
        x * Desingularization.Functorial.StableCharts.toFunctionField r L B (determinant r L B * P) ^ n = Desingularization.Functorial.StableCharts.toFunctionField r L B a := by
      intro x hx
      obtain ⟨a, n, ha⟩ := Desingularization.Functorial.StableCharts.hasPowerDenominator_det_of_mem B hx
      refine ⟨a * P ^ n, n, ?_⟩
      rw [map_mul, mul_pow, ← mul_assoc, ha, map_mul, map_pow]
    intro x hx
    rw [hloc] at hx
    refine exists_mul_pow_eq_of_mem_adjoin _ _ (fun c => key _ (Subalgebra.algebraMap_mem _ c)) ?_ hx
    rintro y (hy | hy)
    · exact key y hy
    · rw [Set.mem_singleton_iff.mp hy]
      refine ⟨determinant r L B ^ (N + 1), 1, ?_⟩
      rw [pow_one, map_mul, ← hP, map_pow]
      field_simp
      ring

theorem localizedExtension_one (B : Subalgebra k K) : localizedCoordinateRing r L B 1 = coordinateRing r L B := by
  unfold localizedCoordinateRing
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hx
    · rw [Set.mem_singleton_iff.mp hx, inv_one]
      exact one_mem _
  · intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)

theorem isIntegral_of_mem_normalize (X : Subalgebra k K) :
    ∀ y ∈ Desingularization.LogRegularModels.normalization X, IsIntegral X y := by
  intro y hy
  unfold Desingularization.LogRegularModels.normalization at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap c =>
    have : algebraMap k K c = algebraMap X K (algebraMap k X c) := rfl
    rw [this]
    exact isIntegral_algebraMap
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem le_normalize (X : Subalgebra k K) : X ≤ Desingularization.LogRegularModels.normalization X := by
  intro x hx
  unfold Desingularization.LogRegularModels.normalization
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := X) (A := K) (x := ⟨x, hx⟩))

theorem normal_normalize (X : Subalgebra k K) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (Desingularization.LogRegularModels.normalization X) := by
  intro x hx
  letI : Algebra X (Desingularization.LogRegularModels.normalization X) :=
    (Subalgebra.inclusion (le_normalize X)).toRingHom.toAlgebra
  haveI : IsScalarTower X (Desingularization.LogRegularModels.normalization X) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral X (Desingularization.LogRegularModels.normalization X) := ⟨fun y =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom X (Desingularization.LogRegularModels.normalization X) K)
      Subtype.val_injective).mp (isIntegral_of_mem_normalize X y y.2)⟩
  have hxX : IsIntegral X x := isIntegral_trans x hx
  unfold Desingularization.LogRegularModels.normalization
  exact Algebra.subset_adjoin hxX

theorem map_normalize_mem (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X : Subalgebra k K) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K))
    (hR : ∀ z, IsIntegral R z → z ∈ R) (hX : ∀ x ∈ X, α x ∈ R) : ∀ x ∈ Desingularization.LogRegularModels.normalization X, α x ∈ R := by
  intro x hx
  unfold Desingularization.LogRegularModels.normalization at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    apply hR
    let φ : X →+* R := (α.toRingHom.comp X.val.toRingHom).codRestrict R (fun y => hX y y.2)
    exact IsIntegral.map_of_comp_eq φ α.toRingHom (RingHom.ext fun _ => rfl) hx
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact R.algebraMap_mem c
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

end

end Desingularization.FunctorialResolution.JetTubes.CoefficientExtension
