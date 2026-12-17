import Desingularization.WeakFactorization.WallCharts.WeightProjection
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (i : K →ₐ[k] L) {μ : L} (ht : Transcendental i.fieldRange μ) (A : Subalgebra k L) (hinv : Desingularization.SemistableReduction.BallFamilies.IsMuInvariant i μ A)
variable (R0 : Subalgebra k K) (hb : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0)

theorem embedding_injective : Function.Injective i := by
  exact i.toRingHom.injective

private theorem hasMuWeight_zero_of_map (g : K) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ 0 (i g) := by
  unfold Desingularization.SemistableReduction.BallFamilies.HasMuWeight
  exact ⟨g, by rw [zpow_zero, mul_one]⟩

private theorem isUnitIn_mul_of_isUnitIn {R : Subalgebra k K} {u v : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) (hv : _root_.Desingularization.LogRegularModels.IsUnitIn R v) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (u * v) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hv1, hv2, hv3⟩ := hv
  refine ⟨R.mul_mem hu1 hv1, mul_ne_zero hu2 hv2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hu3 hv3

private theorem exists_eq_div_of_mem_localizationAt_of_isPrime {B : Subalgebra k L} {p : Ideal B} (hp : p.IsPrime) {x : L}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt B p) : ∃ y s : B, s ∉ p ∧ x = y / s := by
  have hne : ∀ s : B, s ∉ p → (s : L) ≠ 0 := fun s hs h => hs (by rw [show s = 0 from Subtype.ext h]; exact p.zero_mem)
  have h1 : (1 : B) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k B r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * s' + a' * s, s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    rw [div_add_div _ _ (hne s hs) (hne s' hs')]
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    rw [div_mul_div_comm]
    push_cast
    rfl

theorem exists_mem_base_eq_projection_zero (hA0 : A.comap i ≤ R0) (x : A) : ∃ g ∈ R0, weightProjection i ht A hinv 0 x = i g := by
  obtain ⟨g, hg⟩ := weightProjection_weight i ht A hinv 0 x
  rw [zpow_zero, mul_one] at hg
  refine ⟨g, hA0 ?_, hg⟩
  rw [Subalgebra.mem_comap, ← hg]
  exact weightProjection_mem i ht A hinv 0 x

private theorem not_isUnitIn_of_mem_contractionIdeal {a : A} (ha : a ∈ contractionIdeal i ht A hinv R0 hb hloc) (b : A)
    {u : K} (hu : (a : L) * b = i u) : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R0 u := by
  obtain ⟨g, hg, hgu⟩ := (mem_contractionIdeal i ht A hinv R0 hb hloc).1 ha b
  have hw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ 0 ((a * b : A) : L) := by
    rw [MulMemClass.coe_mul, hu]
    exact hasMuWeight_zero_of_map i u
  rw [weightProjection_of_weight_eq i ht A hinv hw, MulMemClass.coe_mul, hu] at hgu
  have hgu' : g = u := embedding_injective i hgu
  subst hgu'
  exact hg.2

theorem not_mem_centerIdeal_iff_of_homogeneous (hA0 : A.comap i ≤ R0) {n : ℤ} {a : A} (ha : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ n (a : L)) :
    a ∉ contractionIdeal i ht A hinv R0 hb hloc ↔ ∃ b : A, Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (-n) (b : L) ∧ ∃ u, _root_.Desingularization.LogRegularModels.IsUnitIn R0 u ∧ (a : L) * b = i u := by
  constructor
  · intro hna
    rw [mem_contractionIdeal] at hna
    push Not at hna
    obtain ⟨b, hb'⟩ := hna
    obtain ⟨c, hc⟩ : ∃ c : A, (c : L) = weightProjection i ht A hinv (-n) b :=
      ⟨⟨_, weightProjection_mem i ht A hinv (-n) b⟩, rfl⟩
    have hmul : weightProjection i ht A hinv 0 (a * b) = (a : L) * c := by
      have := weightProjection_homogeneous_mul i ht A hinv (j := -n) ha b
      rw [add_neg_cancel] at this
      rw [this, hc]
    obtain ⟨g, hgR, hg⟩ := exists_mem_base_eq_projection_zero i ht A hinv R0 hA0 (a * b)
    refine ⟨c, ?_, g, ?_, ?_⟩
    · rw [hc]
      exact weightProjection_weight i ht A hinv (-n) b
    · by_contra hnu
      exact hb' ⟨g, ⟨hgR, hnu⟩, hg.symm⟩
    · rw [← hmul, hg]
  · rintro ⟨b, -, u, hu, hab⟩ hmem
    exact not_isUnitIn_of_mem_contractionIdeal i ht A hinv R0 hb hloc hmem b hab hu

theorem one_not_mem_centerIdeal (hA0 : A.comap i ≤ R0) : (1 : A) ∉ contractionIdeal i ht A hinv R0 hb hloc := by
  intro h
  refine not_isUnitIn_of_mem_contractionIdeal i ht A hinv R0 hb hloc h 1 (u := 1) (by simp) ?_
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R0.one_mem, one_ne_zero, by rw [inv_one]; exact R0.one_mem⟩

theorem centerIdeal_isHomogeneous : letI := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.gradedRing i μ A ht hinv; (contractionIdeal i ht A hinv R0 hb hloc).IsHomogeneous (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightComponent i μ A) := by
  letI := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.gradedRing i μ A ht hinv
  intro m a ha
  rw [mem_contractionIdeal] at ha ⊢
  intro b
  have hdm : ((DirectSum.decompose (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightComponent i μ A) a m : A) : L) =
      weightProjection i ht A hinv m a := rfl
  have hw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ m
      ((DirectSum.decompose (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightComponent i μ A) a m : A) : L) := by
    rw [hdm]
    exact weightProjection_weight i ht A hinv m a
  obtain ⟨c, hc⟩ : ∃ c : A, (c : L) = weightProjection i ht A hinv (-m) b :=
    ⟨⟨_, weightProjection_mem i ht A hinv (-m) b⟩, rfl⟩
  have hcw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (-m) (c : L) := by
    rw [hc]
    exact weightProjection_weight i ht A hinv (-m) b
  have e1 := weightProjection_homogeneous_mul i ht A hinv (j := -m) hw b
  have e2 := weightProjection_mul_homogeneous i ht A hinv (n := m) a hcw
  rw [add_neg_cancel] at e1 e2
  rw [e1, ← hc, hdm, ← e2]
  exact ha c

theorem centerIdeal_isPrime (hA0 : A.comap i ≤ R0) : (contractionIdeal i ht A hinv R0 hb hloc).IsPrime := by
  letI := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.gradedRing i μ A ht hinv
  have hhom : (contractionIdeal i ht A hinv R0 hb hloc).IsHomogeneous
      (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightComponent i μ A) :=
    centerIdeal_isHomogeneous i ht A hinv R0 hb hloc
  refine hhom.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · rw [Ne, Ideal.eq_top_iff_one]
    exact one_not_mem_centerIdeal i ht A hinv R0 hb hloc hA0
  · rintro x y ⟨n, hx⟩ ⟨m, hy⟩ hxy
    by_contra hcon
    push Not at hcon
    have hxw := (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.mem_weightComponent_iff i μ A).1 hx
    have hyw := (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.mem_weightComponent_iff i μ A).1 hy
    obtain ⟨b, -, u, hu, hxb⟩ := (not_mem_centerIdeal_iff_of_homogeneous i ht A hinv R0 hb hloc hA0 hxw).1 hcon.1
    obtain ⟨c, -, v, hv, hyc⟩ := (not_mem_centerIdeal_iff_of_homogeneous i ht A hinv R0 hb hloc hA0 hyw).1 hcon.2
    refine not_isUnitIn_of_mem_contractionIdeal i ht A hinv R0 hb hloc hxy (b * c) (u := u * v) ?_
      (isUnitIn_mul_of_isUnitIn hu hv)
    push_cast
    rw [map_mul, ← hxb, ← hyc]
    ring

noncomputable def centerLocalization : Subalgebra k L := _root_.Desingularization.LogRegularModels.localizationAt A (contractionIdeal i ht A hinv R0 hb hloc)

theorem centerLocalization_mem_spec (hA0 : A.comap i ≤ R0) : centerLocalization i ht A hinv R0 hb hloc ∈ _root_.Desingularization.LogRegularModels.spec A := by
  unfold _root_.Desingularization.LogRegularModels.spec
  exact ⟨_, centerIdeal_isPrime i ht A hinv R0 hb hloc hA0, rfl⟩

theorem isUnitIn_centerLocalization_iff (hA0 : A.comap i ≤ R0) (a : A) : _root_.Desingularization.LogRegularModels.IsUnitIn (centerLocalization i ht A hinv R0 hb hloc) (a : L) ↔ a ∉ contractionIdeal i ht A hinv R0 hb hloc := by
  have hp := centerIdeal_isPrime i ht A hinv R0 hb hloc hA0
  have hne : ∀ s : A, s ∉ contractionIdeal i ht A hinv R0 hb hloc → (s : L) ≠ 0 :=
    fun s hs h => hs (by rw [show s = 0 from Subtype.ext h]; exact Ideal.zero_mem _)
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  constructor
  · rintro ⟨-, ha0, hinvmem⟩ ha
    obtain ⟨y, s, hs, hys⟩ := exists_eq_div_of_mem_localizationAt_of_isPrime hp hinvmem
    have h3 := (eq_div_iff (hne s hs)).1 hys
    have h2 : (s : L) = (a : L) * y := by
      rw [← h3, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    have h4 : s = a * y := Subtype.ext (by rw [h2]; rfl)
    exact hs (h4 ▸ Ideal.mul_mem_right y _ ha)
  · intro ha
    refine ⟨?_, hne a ha, ?_⟩
    · unfold centerLocalization _root_.Desingularization.LogRegularModels.localizationAt
      exact Algebra.subset_adjoin (Or.inl a.2)
    · unfold centerLocalization _root_.Desingularization.LogRegularModels.localizationAt
      exact Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)

theorem exists_eq_mul_of_mem_centerLocalization (hA0 : A.comap i ≤ R0) {w : ℤ} {x : L} (hx : x ∈ centerLocalization i ht A hinv R0 hb hloc) (hxw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ w x) :
    ∃ g, _root_.Desingularization.LogRegularModels.IsUnitIn R0 g ∧ ∃ a ∈ A, Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ w a ∧ x = i g * a := by
  have hp := centerIdeal_isPrime i ht A hinv R0 hb hloc hA0
  obtain ⟨y, s, hs, rfl⟩ := exists_eq_div_of_mem_localizationAt_of_isPrime hp hx
  have hs0 : (s : L) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact Ideal.zero_mem _)
  rw [mem_contractionIdeal] at hs
  push Not at hs
  obtain ⟨b, hbn⟩ := hs
  obtain ⟨g0, hg0R, hg0⟩ := exists_mem_base_eq_projection_zero i ht A hinv R0 hA0 (s * b)
  have hg0u : _root_.Desingularization.LogRegularModels.IsUnitIn R0 g0 := by
    by_contra h
    exact hbn ⟨g0, ⟨hg0R, h⟩, hg0.symm⟩
  have hxyz : (y : L) / s * ((s * b : A) : L) = ((y * b : A) : L) := by
    push_cast
    field_simp
  have key := homogeneous_mul_weightProjection i ht A hinv hxw hxyz 0
  rw [zero_add, hg0] at key
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hg0u
  obtain ⟨hg0mem, hg00, hg0inv⟩ := hg0u
  refine ⟨g0⁻¹, ?_, weightProjection i ht A hinv w (y * b), weightProjection_mem i ht A hinv w (y * b),
    weightProjection_weight i ht A hinv w (y * b), ?_⟩
  · unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    exact ⟨hg0inv, inv_ne_zero hg00, by rw [inv_inv]; exact hg0mem⟩
  · rw [← key, mul_left_comm, ← map_mul, inv_mul_cancel₀ hg00, map_one, mul_one]

theorem comap_centerLocalization (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (A.comap i)) (hA0 : A.comap i ≤ R0) :
    (centerLocalization i ht A hinv R0 hb hloc).comap i = R0 := by
  apply le_antisymm
  · intro g hg
    rw [Subalgebra.mem_comap] at hg
    obtain ⟨h, hh, a, ha, haw, he⟩ :=
      exists_eq_mul_of_mem_centerLocalization i ht A hinv R0 hb hloc hA0 (w := 0) hg (hasMuWeight_zero_of_map i g)
    unfold Desingularization.SemistableReduction.BallFamilies.HasMuWeight at haw
    obtain ⟨g', hg'⟩ := haw
    rw [zpow_zero, mul_one] at hg'
    subst hg'
    have hg'R : g' ∈ R0 := hA0 ((Subalgebra.mem_comap _ _ _).2 ha)
    rw [← map_mul] at he
    rw [embedding_injective i he]
    exact R0.mul_mem hh.1 hg'R
  · have hAle : ∀ a ∈ A, a ∈ centerLocalization i ht A hinv R0 hb hloc := fun a ha => by
      unfold centerLocalization _root_.Desingularization.LogRegularModels.localizationAt
      exact Algebra.subset_adjoin (Or.inl ha)
    unfold _root_.Desingularization.LogRegularModels.spec at hR0
    obtain ⟨p, hp, hR⟩ := hR0
    intro g hg
    rw [hR] at hg
    unfold _root_.Desingularization.LogRegularModels.localizationAt at hg
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin k _ ≤ (centerLocalization i ht A hinv R0 hb hloc).comap i) hg
    rintro x (hx | ⟨d, hd, rfl⟩)
    · exact hAle _ hx
    · have hd0 : (d : K) ≠ 0 := fun h => hd (by rw [show d = 0 from Subtype.ext h]; exact Ideal.zero_mem _)
      have hdu : _root_.Desingularization.LogRegularModels.IsUnitIn R0 d := by
        unfold _root_.Desingularization.LogRegularModels.IsUnitIn
        refine ⟨hA0 d.2, hd0, ?_⟩
        rw [hR]
        unfold _root_.Desingularization.LogRegularModels.localizationAt
        exact Algebra.subset_adjoin (Or.inr ⟨d, hd, rfl⟩)
      have hdI : (⟨i d, d.2⟩ : A) ∉ contractionIdeal i ht A hinv R0 hb hloc := fun hmem =>
        not_isUnitIn_of_mem_contractionIdeal i ht A hinv R0 hb hloc hmem 1 (u := d) (by simp) hdu
      have := ((isUnitIn_centerLocalization_iff i ht A hinv R0 hb hloc hA0 ⟨i d, d.2⟩).2 hdI)
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn at this
      rw [SetLike.mem_coe, Subalgebra.mem_comap, map_inv₀]
      exact this.2.2

end Desingularization.WeakFactorization.WallCharts
