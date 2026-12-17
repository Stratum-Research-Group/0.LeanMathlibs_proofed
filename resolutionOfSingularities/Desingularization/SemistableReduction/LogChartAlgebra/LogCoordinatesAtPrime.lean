import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedFreeQuotient
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralReparametrization
open MvPowerSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem prod_zpow_eq_zpow_sum {ι : Type} {G : Type u} [CommGroup G] (u : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ x ∈ s, u ^ f x = u ^ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem laurentMonomial_prod_zpow {r r' : ℕ} (e : Fin r → Kˣ) (b : Fin r' → Fin r → ℤ) (v : Fin r' → ℤ) :
    laurentMonomial (fun j => ∏ i, e i ^ b j i) v = laurentMonomial e (∑ j, v j • b j) := by
  unfold laurentMonomial
  congr 1
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  congr 1
  funext i
  rw [prod_zpow_eq_zpow_sum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm])

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_of_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (x * y)) : Desingularization.LogRegularModels.IsUnitIn R x := by
  refine ⟨hx, left_ne_zero_of_mul h.2.1, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm y, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h.2.1), mul_one]
  rw [this]
  exact R.mul_mem hy h.2.2

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {u s : K} (hu : u ∈ R) (hs : s ∈ S) :
    u * s ∈ Desingularization.LogRegularModels.spanIn R S := by
  have : (⟨u, hu⟩ : R) • s = u * s := rfl
  rw [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, ← this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hs)

theorem spanIn_subset_of_forall_eq_mul {R : Subalgebra k K} {S T : Set K} (h : ∀ s ∈ S, ∃ u ∈ R, ∃ t ∈ T, s = u * t) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  have hle : Submodule.span R S ≤ Submodule.span R T := by
    rw [Submodule.span_le]
    intro s hs
    obtain ⟨u, hu, t, ht, rfl⟩ := h s hs
    exact mul_mem_spanIn hu ht
  exact hle hx

theorem radical_singleton_mul_of_isUnitIn {R : Subalgebra k K} {x u : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) : Desingularization.LogRegularModels.radical R {u * x} = Desingularization.LogRegularModels.radical R {x} := by
  have h1 : Desingularization.LogRegularModels.spanIn R {u * x} = Desingularization.LogRegularModels.spanIn R {x} := by
    apply Set.Subset.antisymm
    · exact spanIn_subset_of_forall_eq_mul (fun s hs => ⟨u, hu.1, x, rfl, by rw [Set.mem_singleton_iff.1 hs]⟩)
    · refine spanIn_subset_of_forall_eq_mul (fun s hs => ⟨u⁻¹, hu.2.2, u * x, rfl, ?_⟩)
      rw [Set.mem_singleton_iff.1 hs, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  ext f
  simp only [Desingularization.LogRegularModels.radical, h1]

def ExistsLogCoordinatesAtPrime (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K)
  (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
  (W : Fin d → K) (a₀ : Fin r → ℤ), IsEtaleLogChart π A e Q y W a₀ → ∀ (p : Ideal A), p.IsPrime →
  ∀ (r' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ),
  Function.Surjective φ → (∀ j, φ (b j) = Pi.single j 1) →
  (∀ a ∈ Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a)) →
  (∀ a, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a / laurentMonomial e (∑ j, φ a j • b j))) →
  ∃ (c' d' : ℕ) (y' : Fin c' → K) (W' : Fin d' → K), (∀ j, y' j ∈ Desingularization.LogRegularModels.localizationAt A p) ∧ (∀ j, W' j ∈ Desingularization.LogRegularModels.localizationAt A p) ∧
    Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) = Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p)
      ({f | ∃ a ∈ Q, ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a) ∧ f = laurentMonomial e a} ∪ Set.range y') ∧
    Desingularization.LogRegularModels.IsResidueTranscendenceBasis (Desingularization.LogRegularModels.localizationAt A p) W' ∧
    (∀ f ∈ Desingularization.LogRegularModels.localizationAt A p, ∃ q : MvPolynomial (Option (Fin d')) k,
      MvPolynomial.aeval (fun o => Option.elim o f W') q ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) ∧
      Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (MvPolynomial.aeval (fun o => Option.elim o f W') (MvPolynomial.pderiv none q))) ∧
    Algebra.trdeg k K = (r + c + d : ℕ) ∧
    ∃ h : (Fin r ⊕ Fin c ⊕ Fin d) ≃ (Fin r' ⊕ Fin c' ⊕ Fin d'),
      ∀ τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsTaylorMap (k := k) e y W 1 τ →
        Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1)
          (coordinateChangeSeries τ (fun j => ∏ i, e i ^ b j i) y' W' i)))

theorem logChartPointHasLogCoord_of_existsLogCoordinatesAtPrime (hT : LogChartTaylorExistsUnique k) (hC : ExistsLogCoordinatesAtPrime k) : LogChartPointHasLogCoord k := by
  intro K _ _ π A r c d e Q y W a₀ hL R hR
  obtain ⟨p, hp, rfl⟩ := hR
  have hL' := hL
  obtain ⟨-, hfg, hsat, hgen, ⟨hPA, -⟩, -, ha₀, hord, hrad⟩ := hL'
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmonoR : ∀ a ∈ Q, laurentMonomial e a ∈ Desingularization.LogRegularModels.localizationAt A p := fun a ha =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
  let F : Set (Fin r → ℤ) := {a | a ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a)}
  obtain ⟨r', φ, b, hsurj, hb, hker, hdiff, hsat', hgen', hfg'⟩ := exists_saturated_free_quotient_by_face Q hfg hsat hgen F
    (fun a ha => ha.1) ⟨Q.zero_mem, by rw [laurentMonomial_zero]; exact isUnitIn_one _⟩
    (fun a ha b hb => ⟨Q.add_mem ha.1 hb.1, by rw [laurentMonomial_add]; exact isUnitIn_mul ha.2 hb.2⟩)
    (fun a ha b hb hab => ⟨ha, isUnitIn_of_mul_left (hmonoR a ha) (hmonoR b hb) (by rw [← laurentMonomial_add]; exact hab.2)⟩)
  have hker' : ∀ a ∈ Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a) := fun a ha =>
    (hker a ha).trans ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  have hunit : ∀ a, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a / laurentMonomial e (∑ j, φ a j • b j)) := by
    intro a
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := hdiff a
    rw [← laurentMonomial_sub, he, laurentMonomial_sub]
    exact isUnitIn_div h₁.2 h₂.2
  obtain ⟨c', d', y', W', hy', hW', hmax, hres, hsep, hdim, h, hdet⟩ :=
    hC K π A r c d e Q y W a₀ hL p hp r' φ b hsurj hb hker' hunit
  have hunit' : ∀ a, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a / laurentMonomial (fun j => ∏ i, e i ^ b j i) (φ a)) := fun a => by
    rw [laurentMonomial_prod_zpow]
    exact hunit a
  have hcard : r' + c' + d' = r + c + d := by
    have := Fintype.card_congr h
    simp at this
    omega
  refine ⟨LogCoordinates.mk r' c' d' (fun j => ∏ i, e i ^ b j i) (Q.map φ) y' W' hfg' hsat' hgen' ?_ hres hsep
      (by rw [hdim, hcard]) ?_, φ, hsurj, rfl, hker', hunit', ?_⟩
  · rw [hmax]
    apply Set.Subset.antisymm
    · refine spanIn_subset_of_forall_eq_mul (fun s hs => ?_)
      rcases hs with ⟨a, ha, hnu, rfl⟩ | hs
      · refine ⟨laurentMonomial e a / laurentMonomial (fun j => ∏ i, e i ^ b j i) (φ a), (hunit' a).1,
          laurentMonomial (fun j => ∏ i, e i ^ b j i) (φ a), Or.inl ⟨φ a, AddSubmonoid.mem_map_of_mem _ ha,
            fun h0 => hnu ((hker' a ha).1 h0), rfl⟩, ?_⟩
        rw [div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)]
      · exact ⟨1, Subalgebra.one_mem _, s, Or.inr hs, (one_mul s).symm⟩
    · refine spanIn_subset_of_forall_eq_mul (fun s hs => ?_)
      rcases hs with ⟨a', ha', hne, rfl⟩ | hs
      · obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.1 ha'
        refine ⟨(laurentMonomial e a / laurentMonomial (fun j => ∏ i, e i ^ b j i) (φ a))⁻¹, (hunit' a).2.2, laurentMonomial e a,
          Or.inl ⟨a, ha, fun hu => hne ((hker' a ha).2 hu), rfl⟩, ?_⟩
        have h1 := laurentMonomial_ne_zero e a
        have h2 := laurentMonomial_ne_zero (fun j => ∏ i, e i ^ b j i) (φ a)
        show laurentMonomial (fun j => ∏ i, e i ^ b j i) (φ a) = _
        field_simp
      · exact ⟨1, Subalgebra.one_mem _, s, Or.inr hs, (one_mul s).symm⟩
  · refine ⟨φ a₀, AddSubmonoid.mem_map_of_mem _ ha₀, fun a' ha' => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.1 ha'
      obtain ⟨n, hn⟩ := hord a ha
      exact ⟨n, by rw [← map_nsmul, ← map_sub]; exact AddSubmonoid.mem_map_of_mem _ hn⟩
    · rw [hrad _ ⟨p, hp, rfl⟩]
      have := radical_singleton_mul_of_isUnitIn (R := Desingularization.LogRegularModels.localizationAt A p) (x := laurentMonomial (fun j => ∏ i, e i ^ b j i) (φ a₀)) (hunit' a₀)
      rw [div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)] at this
      exact this.symm ▸ rfl
  · exact exists_reparametrization_subst_of_isUnitIn_det hT hL p b y' W' hy' hW' h hdet
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
