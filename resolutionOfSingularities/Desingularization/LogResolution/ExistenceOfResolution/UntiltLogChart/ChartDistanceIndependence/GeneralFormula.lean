import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.LogLiftRefinement
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.ExponentsOfMonomialDifference
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfSmallerChart
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfSurjectiveChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseLocalizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.GeneralFormula
section
open MvPolynomial
universe u v
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.mem_spanIn_singleton {R : Subalgebra k K} {a x : K} : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a} ↔ ∃ c ∈ R, x = c * a := by
  show x ∈ Submodule.span R {a} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.associated_of_boundary_span_eq {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {R : Subalgebra k K} (Xa X1 X2 W : K) (hπR : π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {Xa})
    (hπR' : π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {X2}) (hXa : Xa = X1 * W) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R W)
    (_hzero : X1 = 0 → X2 = 0) : (∃ r ∈ R, X1 = r * X2) ∧ (∃ r ∈ R, X2 = r * X1) := by
  have h1 : Xa ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {X2} := by rw [← hπR', hπR]; exact Submodule.subset_span rfl
  have h2 : X2 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {Xa} := by rw [← hπR, hπR']; exact Submodule.subset_span rfl
  obtain ⟨r, hr, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.mem_spanIn_singleton.1 h1
  obtain ⟨r', hr', e'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.mem_spanIn_singleton.1 h2
  refine ⟨⟨W⁻¹ * r, mul_mem hW.2.2 hr, ?_⟩, ⟨r' * W, mul_mem hr' hW.1, by rw [e', hXa]; ring⟩⟩
  rw [mul_assoc, ← e, hXa, mul_comm X1, ← mul_assoc, inv_mul_cancel₀ hW.2.1, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.not_isUnitIn_of_boundary_eq_span {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {R : Subalgebra k K} (Xa : K) (hπR : π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {Xa}) (h1 : (1 : K) ∉ π R) :
    ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R Xa := by
  intro hu
  apply h1
  rw [hπR]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.mem_spanIn_singleton.2 ⟨Xa⁻¹, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.chartDist_eq_general (p : ℕ) [Fact p.Prime] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (U U' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U')
    (R R' : Subalgebra k K) (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A) (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c'.A) (hRR : R = R') (hAR' : c.A ≤ R')
    (h1 : (1 : K) ∉ π R')
    (hmono : ∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K), w ∈ R' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ((c.σ (c.C.coord i) : c.A) : K) = (∏ l, ((c'.σ (c'.C.coord l) : c'.A) : K) ^ a l) * w) :
    ∃ (c'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p c.C c''.C), R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c''.A ∧
      c.A ≤ c''.A ∧ (∀ s, ((c''.σ (L.Φ s) : c''.A) : K) = ((c.σ s : c.A) : K)) ∧
      (c'.C.g = 0 → c''.C.g = 0) ∧
      (∀ {k0 : Type v} [CommRing k0] (_f : k0 →+* c.S) (f' : k0 →+* c'.S), f'.FiniteType →
        (∀ (B : Type u) [CommRing B] (g1 g2 : k0 →+* B), g1 = g2) → L.Φ.FiniteType) ∧
      ∃ h : c''.n = c'.n, (∀ i, i ∈ c''.C.xs ↔ finCongr h i ∈ c'.C.xs) ∧
        (∀ i, c''.C.α i = c'.C.α (finCongr h i)) ∧
        ∀ i, ((c''.σ (c''.C.coord i) : c''.A) : K) = ((c'.σ (c'.C.coord (finCongr h i)) : c'.A) : K) := by
  classical
  obtain ⟨q', hq', hR'eq⟩ := hR'
  subst hR'eq
  have : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c'.A q') := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt hq'
  choose! a w hwR hwU ha0 hxw using hmono
  set β : Fin c'.n → ℕ := fun l => ∑ i ∈ c.C.xs, c.C.α i * a i l with hβ
  set y' : Fin c'.n → K := fun l => ((c'.σ (c'.C.coord l) : c'.A) : K) with hy'
  set X2 : K := ((c'.σ (∏ l, c'.C.coord l ^ c'.C.α l) : c'.A) : K) with hX2
  set Xa : K := ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) with hXa
  set W : K := ∏ i ∈ c.C.xs, w i ^ c.C.α i with hW
  have hXaW : Xa = (∏ l, y' l ^ β l) * W := by
    have : Xa = ∏ i, ((c.σ (c.C.coord i) : c.A) : K) ^ c.C.α i := by
      simp [Xa, map_prod, map_pow]
    rw [this]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod c.C.xs c.C.α c.C.α_zero a y' w _ hxw
  have hWU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c'.A q') W := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_prod _ _ (fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_pow (hwU i hi) _)
  subst hRR
  have hπR := c.pi _ hR
  have hπR' := c'.pi _ ⟨q', hq', rfl⟩
  have hβα : ∀ l, β l ≠ 0 → c'.C.α l ≠ 0 := by
    intro l hl
    obtain ⟨i, hi, hil⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have hail : a i l ≠ 0 := fun h => hil (by rw [h, mul_zero])
    have hlx : l ∈ c'.C.xs := by
      by_contra hn; exact hail (ha0 i hi l hn)
    have := c'.C.α_pos l hlx
    omega
  have hX2def : X2 = ∏ l, y' l ^ c'.C.α l := by simp [X2, y', map_prod, map_pow]
  obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.associated_of_boundary_span_eq Xa (∏ l, y' l ^ β l) X2 W hπR hπR' hXaW hWU
    (fun h0 => by rw [hX2def]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_zero_of_support_le y' β _ hβα h0)
  have hXaN : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c'.A q') Xa := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.not_isUnitIn_of_boundary_eq_span Xa hπR h1
  have hX1N : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c'.A q') (∏ l, y' l ^ β l) := fun hu =>
    hXaN (by rw [hXaW]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_mul hu hWU)
  obtain ⟨tA, htA⟩ := c.chart.1
  let T1 : Finset K := tA ∪ c.C.xs.image w ∪ c.C.xs.image (fun i => (w i)⁻¹) ∪ {r1, r2}
  have hT1mem : ∀ x, x ∈ T1 ↔ ((x ∈ tA ∨ (∃ i ∈ c.C.xs, w i = x)) ∨ (∃ i ∈ c.C.xs, (w i)⁻¹ = x)) ∨
      (x = r1 ∨ x = r2) := by
    intro x
    simp only [T1, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  have hT1R : Algebra.adjoin k (T1 : Set K) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c'.A q' := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases (hT1mem x).1 hx with ((hx | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl | rfl
    · exact hAR' (htA ▸ Algebra.subset_adjoin hx)
    · exact hwR i hi
    · exact (hwU i hi).2.2
    · exact hr1
    · exact hr2
  obtain ⟨f, hfA, hfU, hTf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_isUnitIn_le_adjoinInv_of_fg (A := c'.A) ⟨q', hq', rfl⟩ ⟨T1, rfl⟩ hT1R
  obtain ⟨F0, hF0⟩ := c'.surj ⟨f, hfA⟩
  have hfF : ((c'.σ F0 : c'.A) : K) = f := by rw [hF0]
  subst hfF
  set A1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A ((c'.σ F0 : c'.A) : K) with hA1
  have hT1A1 : ∀ x, x ∈ T1 → x ∈ A1 := fun x hx => hTf (Algebra.subset_adjoin hx)
  have hAA1 : c.A ≤ A1 := by
    rw [← htA]; exact Algebra.adjoin_le (fun x hx => hT1A1 x ((hT1mem x).2 (Or.inl (Or.inl (Or.inl hx)))))
  have hwA1 : ∀ i ∈ c.C.xs, w i ∈ A1 := fun i hi => hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))
  have hr1A1 : r1 ∈ A1 := hT1A1 _ ((hT1mem _).2 (Or.inr (Or.inl rfl)))
  have hr2A1 : r2 ∈ A1 := hT1A1 _ ((hT1mem _).2 (Or.inr (Or.inr rfl)))
  have hA1c := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isNormalAffineChart_adjoinInv_and_spec_eq c'.chart (c'.σ F0).2 hfU.2.1
  have hR'A1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c'.A q' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A1 := by rw [hA1c.2]; exact ⟨⟨q', hq', rfl⟩, hfU⟩
  obtain ⟨q1, hq1, hR'1⟩ := hR'A1
  have hA1sub : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A1 ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c'.A := fun R2 hR2 => by rw [hA1c.2] at hR2; exact hR2.1
  obtain ⟨σ1, hσ1s, hσ1k, hσ1c⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_surjective_localization_away_adjoinInv c'.σ c'.surj _ c'.ker F0 hfU.2.1
  let ι1 : c'.S →+* Localization.Away F0 := algebraMap c'.S (Localization.Away F0)
  let τ1 : MvPolynomial (Fin c'.n) ℤ →+* Localization.Away F0 := ι1.comp c'.C.τ
  have hfe1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_localization_away c'.C.τ c'.C.etale c'.C.eft F0
  let FF1 : Localization.Away F0 := ι1 (c'.C.equation p)
  have hker1 : RingHom.ker σ1 = Ideal.span {FF1} := by
    rw [hσ1k, Ideal.map_span, Set.image_singleton]
  let ψ : c.S →+* A1 := (Subalgebra.inclusion hAA1).toRingHom.comp c.σ
  have hψc : ∀ s, ((ψ s : A1) : K) = ((c.σ s : c.A) : K) := fun s => rfl
  have hψFF : ψ (c.C.equation p) = 0 := by
    have hm : c.C.equation p ∈ RingHom.ker c.σ := by rw [c.ker]; exact Ideal.subset_span rfl
    apply Subtype.ext
    rw [hψc, RingHom.mem_ker.1 hm]; rfl
  choose lift hlift using hσ1s
  let U2' : Fin c.n → Localization.Away F0 := fun i =>
    if h : i ∈ c.C.xs then lift ⟨w i, hwA1 i h⟩ else 1
  let T : Fin c.n → Localization.Away F0 := fun i =>
    if i ∈ c.C.xs then (∏ l, τ1 (X l) ^ a i l) * U2' i else lift (ψ (c.C.coord i))
  have hσ1τ : ∀ l, ((σ1 (τ1 (X l)) : A1) : K) = y' l := fun l => hσ1c _
  have hT : ∀ i, σ1 (T i) = ψ (c.C.coord i) := by
    intro i
    apply Subtype.ext
    by_cases hi : i ∈ c.C.xs
    · simp only [T, U2', hi, if_true, dif_pos, map_mul, map_prod, map_pow, hlift]
      push_cast
      simp only [hσ1τ]
      rw [hψc, hxw i hi]
    · simp only [T, hi, if_false, hlift]
  have hyA1 : ∀ l, y' l ∈ A1 := fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv _ _ (c'.σ (c'.C.coord l)).2
  obtain ⟨l, hlβ, hlq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_ne_zero_mem_of_not_isUnitIn_prod_pow hq1 (fun l => (⟨y' l, hyA1 l⟩ : A1)) β
    (by rw [← hR'1]; exact hX1N)
  have hl : σ1 (τ1 (X l)) ∈ q1 := by
    have e : σ1 (τ1 (X l)) = ⟨y' l, hyA1 l⟩ := Subtype.ext (hσ1τ l)
    rw [e]; exact hlq
  have hTmon : ∀ i ∈ c.C.xs, T i = (∏ l, τ1 (X l) ^ a i l) * U2' i := fun i hi => by
    simp only [T, hi, if_true]
  have hmon1 : (∏ i, T i ^ c.C.α i) ∈ Ideal.span {τ1 (X l)} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod c.C.xs c.C.α c.C.α_zero a (fun l => τ1 (X l)) U2' T hTmon]
    apply Ideal.mul_mem_right
    rw [Ideal.mem_span_singleton]
    exact (dvd_pow_self _ hlβ).trans (Finset.dvd_prod_of_mem (fun l' => τ1 (X l') ^ β l') (Finset.mem_univ l))
  have hFF1 : (p : Localization.Away F0) - FF1 ∈ Ideal.span {τ1 (X l)} := by
    have e : (p : Localization.Away F0) - FF1 = (∏ l', τ1 (X l') ^ c'.C.α l') * ι1 c'.C.g := by
      simp only [FF1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, map_prod, map_pow, τ1, RingHom.comp_apply]
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
      ring
    rw [e]
    apply Ideal.mul_mem_right
    rw [Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (hβα l hlβ)).trans
      (Finset.dvd_prod_of_mem (fun l' => τ1 (X l') ^ c'.C.α l') (Finset.mem_univ l))
  have hσ1s : Function.Surjective σ1 := fun x => ⟨lift x, hlift x⟩
  obtain ⟨S2, _, τ2, jj, Φ0, ρ2, hfe2, heft2, hτ2, hρ2s, hker2, hΦ, hjj, hΦt, hFT0, v, hv, hvq⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.exists_logLift_of_surjective.{u, v} p (Fact.out : p.Prime).ne_zero c.C τ1 hfe1.1 hfe1.2 σ1 hσ1s FF1 hker1 ψ hψFF T hT q1 l hl hmon1 hFF1
  have hρτ : ∀ l, ((ρ2 (τ2 (X l)) : A1) : K) = y' l := fun l => by rw [hτ2, hjj, hσ1τ]
  have hX1 : ((ρ2 (∏ l, τ2 (X l) ^ (∑ i ∈ c.C.xs, c.C.α i * a i l)) : A1) : K) = ∏ l, y' l ^ β l := by
    simp only [map_prod, map_pow]; push_cast; simp only [hρτ]; rfl
  have hU2 : ∀ i ∈ c.C.xs, ρ2 (jj (U2' i)) ∉ q1 := by
    intro i hi hq
    rw [hjj] at hq
    have e : σ1 (U2' i) = ⟨w i, hwA1 i hi⟩ := by simp only [U2', hi, dif_pos, hlift]
    rw [e] at hq
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.not_isUnitIn_localizationAt_of_mem hq1 hq
    rw [← hR'1] at this
    exact this (hwU i hi)
  have hfl1 : τ1.Flat := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallyEtale_of_essFiniteType τ1 hfe1.1 hfe1.2
  have : Fact p.Prime := ⟨(Fact.out : p.Prime)⟩
  set g1 : Localization.Away F0 := ι1 c'.C.g with hg1
  have hFF1def : FF1 = (p : Localization.Away F0) - (∏ l, τ1 (X l) ^ c'.C.α l) * g1 := by
    simp only [FF1, g1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, map_prod, map_pow, τ1, RingHom.comp_apply]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  have hy'ne : ∀ l, c'.C.α l ≠ 0 → y' l ≠ 0 := by
    intro l hl h0
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.coord_ne_zero p (Fact.out : p.Prime).ne_zero τ1 hfl1 σ1 FF1 g1 c'.C.α hFF1def hker1 l hl
    apply Subtype.ext
    rw [hσ1τ l, h0]; rfl
  have hprod_ne : ∀ e : Fin c'.n → ℕ, (∀ l, e l ≠ 0 → c'.C.α l ≠ 0) → ∏ l, y' l ^ e l ≠ 0 := by
    intro e he
    rw [Finset.prod_ne_zero_iff]
    intro l _
    by_cases h0 : e l = 0
    · rw [h0, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hy'ne l (he l h0))
  have hX2ne : X2 ≠ 0 := by rw [hX2def]; exact hprod_ne _ (fun l h => h)
  have hr12 : r1 * r2 = 1 := by
    have : X2 * (r1 * r2 - 1) = 0 := by linear_combination (-1 : K) * e2 - r2 * e1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hX2ne
    · linear_combination h
  have hr1q : (⟨r1, hr1A1⟩ : A1) ∉ q1 := by
    intro h
    have h1' : (⟨r1, hr1A1⟩ : A1) * ⟨r2, hr2A1⟩ = 1 := Subtype.ext hr12
    exact hq1.ne_top ((Ideal.eq_top_iff_one _).2 (h1' ▸ q1.mul_mem_right _ h))
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin c'.n → ℕ, ∀ l, μ l = min (β l) (c'.C.α l) := ⟨_, fun l => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin c'.n → ℕ, ∀ l, γ l = β l - μ l := ⟨_, fun l => rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin c'.n → ℕ, ∀ l, δ l = c'.C.α l - μ l := ⟨_, fun l => rfl⟩
  have hsplit : ∀ e d : Fin c'.n → ℕ, (∀ l, e l = μ l + d l) →
      ∏ l, y' l ^ e l = (∏ l, y' l ^ μ l) * ∏ l, y' l ^ d l := by
    intro e d h
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun l _ => by rw [h l, pow_add])
  have hμne : ∏ l, y' l ^ μ l ≠ 0 := hprod_ne μ (fun l h => by rw [hμ l] at h; omega)
  have hcanc : ∏ l, y' l ^ γ l = r1 * ∏ l, y' l ^ δ l := by
    have e1' := e1
    rw [hsplit β γ (fun l => by rw [hγ l, hμ l]; omega), hX2def,
      hsplit c'.C.α δ (fun l => by rw [hδ l, hμ l]; omega)] at e1'
    apply mul_left_cancel₀ hμne
    linear_combination e1'
  have hσ1mon : ∀ e : Fin c'.n → ℕ, ((σ1 (∏ l, τ1 (X l) ^ e l) : A1) : K) = ∏ l, y' l ^ e l := by
    intro e; simp only [map_prod, map_pow]; push_cast; simp only [hσ1τ]
  set R1 := lift ⟨r1, hr1A1⟩ with hR1
  have hmemk : (∏ l, τ1 (X l) ^ γ l) - R1 * ∏ l, τ1 (X l) ^ δ l ∈ RingHom.ker σ1 := by
    rw [RingHom.mem_ker]; apply Subtype.ext
    simp only [map_sub, map_mul, hR1, hlift]
    push_cast
    rw [hσ1mon, hσ1mon, hcanc, sub_self]
  rw [hker1] at hmemk
  obtain ⟨hh, hhh⟩ := Ideal.mem_span_singleton'.1 hmemk
  let Q : Ideal (Localization.Away F0) := Ideal.comap σ1 q1
  have hQ : Q.IsPrime := Ideal.IsPrime.comap σ1
  have hR1Q : R1 ∉ Q := by
    show σ1 R1 ∉ q1; rw [hR1, hlift]; exact hr1q
  have hpQ : (p : Localization.Away F0) ∈ Q := by
    show σ1 (p : Localization.Away F0) ∈ q1
    have h0 : σ1 FF1 = 0 := by rw [← RingHom.mem_ker, hker1]; exact Ideal.subset_span rfl
    rw [hFF1def, map_sub, sub_eq_zero] at h0
    rw [h0]
    obtain ⟨P, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow (fun l => τ1 (X l)) c'.C.α l (hβα l hlβ)
    rw [hP, mul_assoc, map_mul]
    exact q1.mul_mem_right _ hl
  have heq : ∀ l', σ1 (τ1 (X l')) ∈ q1 → β l' = c'.C.α l' := by
    intro l' hl'
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.exponents_of_prod_pow_sub p τ1 hfl1 Q hpQ FF1 g1 c'.C.α hFF1def γ δ R1 hh hR1Q hhh.symm l' hl'
      (by
        intro h
        rcases h with h | h
        · rw [hγ l', hμ l'] at h; exact hβα l' (by omega)
        · rw [hδ l', hμ l'] at h; omega)
      (by rw [hγ l', hδ l', hμ l']; omega)
    rw [hγ l', hδ l', hμ l'] at this; omega
  have hjjFF : jj FF1 = (p : S2) - (∏ l, τ2 (X l) ^ c'.C.α l) * jj g1 := by
    rw [hFF1def]; simp only [map_sub, map_mul, map_natCast, map_prod, map_pow, hτ2]
  have hΦt' : ∀ i ∈ c.C.xs, Φ0 (c.C.coord i) = (∏ l, τ2 (X l) ^ a i l) * jj (U2' i) := fun i hi => by
    rw [hΦt, hTmon i hi, map_mul, map_prod]
    simp only [map_pow, hτ2]
  obtain ⟨c'', L, hspec'', hle'', hσ'', hg'', hFT'', hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.exists_logLift_of_refinement p π c c' A1 hA1c.1 hA1sub τ2 hfe2 heft2
    Φ0 ρ2 hρ2s (jj g1) (by rw [hker2, hjjFF]) (fun h => by simp only [g1, h, map_zero])
    hρτ (fun s => by rw [hΦ, hψc]) a ha0 (fun i => jj (U2' i)) hΦt' v (by rw [hv, hjjFF])
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c'.A q') q1 hq1 hR'1 hvq hU2 hAA1
    (fun l' hne hq => hne (heq l' (by rw [hτ2, hjj] at hq; exact hq)))
  refine ⟨c'', L, hspec'', hle'', hσ'', hg'', fun f f' hf' hepi => hFT'' (hFT0 f (ι1.comp f') ?_ hepi), hn⟩
  exact RingHom.FiniteType.comp (RingHom.finiteType_holdsForLocalizationAway (R := c'.S) _ F0) hf'

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.GeneralFormula
