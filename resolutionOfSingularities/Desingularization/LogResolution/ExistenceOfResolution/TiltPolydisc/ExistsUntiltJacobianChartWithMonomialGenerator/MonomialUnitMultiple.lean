import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MonomialUnitMultiple
section
section
open IsLocalRing NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_lt_of_forall_lt {α : Type*} (s : Finset α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) {M : ℝ} (hM : 0 < M)
    (h : ∀ a ∈ s, g a < M) : (⨆ a ∈ s, g a) < M := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ g le_rfl (by simp)) hM
  · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s g hne
    exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg s g (hg a₀) hmax) (h a₀ ha₀)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.coordinates_prime_and_coprime {S' : Type u} [CommRing S'] {n : ℕ} (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') {B : Type*} [CommRing B] [IsLocalRing B]
    [IsRegularLocalRing B] (β : S' →+* B)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun k : Fin C'.xs.card => β (C'.coord (C'.xs.orderEmbOfFin rfl k)))) :
    (∀ i ∈ C'.xs, Prime (β (C'.coord i))) ∧ ∀ i ∈ C'.xs, ∀ j ∈ C'.xs, i ≠ j → ¬ β (C'.coord i) ∣ β (C'.coord j) := by
  obtain ⟨hm, hli⟩ := h
  have hsurj : ∀ i ∈ C'.xs, ∃ k, C'.xs.orderEmbOfFin rfl k = i := fun i hi => by
    have : i ∈ Set.range (C'.xs.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  have : IsDomain B := _root_.IsRegularLocalRing.isDomain B
  refine ⟨fun i hi => ?_, fun i hi j hj hij hd => ?_⟩
  · obtain ⟨k, rfl⟩ := hsurj i hi
    have hne : β (C'.coord (C'.xs.orderEmbOfFin rfl k)) ≠ 0 := by
      intro h0
      apply _root_.IsRegularLocalRing.notMem_maximalIdeal_sq _ hm hli k
      simp only [h0]
      exact Submodule.zero_mem _
    exact (Ideal.span_singleton_prime hne).mp (_root_.IsRegularLocalRing.isPrime_span_singleton _ hm hli k)
  · obtain ⟨k, rfl⟩ := hsurj i hi
    obtain ⟨k', rfl⟩ := hsurj j hj
    have hkk : k ≠ k' := fun h => hij (by rw [h])
    exact _root_.IsRegularLocalRing.notMem_span_singleton _ hm hli hkk (Ideal.mem_span_singleton.mpr hd)

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S' : Type u} [CommRing S'] {n : ℕ} (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') {B : Type*} [CommRing B]
  [IsLocalRing B] [IsDomain B] (β : S' →+* B)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.value_monomial_of_other_units (τ' : S' →+* O) (i : Fin n) (hone : ∀ l ∈ C'.xs, l ≠ i → V.v (τ' (C'.coord l)) = 1) (d : Fin n → ℕ)
    (hd : ∀ l, l ∉ C'.xs → d l = 0) : V.v (τ' (∏ l, C'.coord l ^ d l)) = V.v (τ' (C'.coord i)) ^ d i := by
  rw [map_prod, map_prod]
  rw [Finset.prod_eq_single i]
  · rw [map_pow, map_pow]
  · intro l _ hl
    by_cases hx : l ∈ C'.xs
    · rw [map_pow, map_pow, hone l hx hl, one_pow]
    · rw [hd l hx, pow_zero, map_one, map_one]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tilt_point_coordinate_value_ne_zero {τ' : S' →+* O} (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ') {l : Fin n} (hl : l ∈ C'.xs) : V.v (τ' (C'.coord l)) ≠ 0 := by
  intro h0
  apply ht.1
  exact Finset.prod_eq_zero (Finset.mem_univ l)
    (by rw [V.eq_zero _ h0]; exact zero_pow (by have := C'.α_pos l hl; omega))

variable (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) (hp : β (p : S') = 0)
  (hrep : ∀ b : B, ∃ b₀ s₀ : S', IsUnit (β s₀) ∧ β s₀ * b = β b₀)
  (hprime : ∀ i ∈ C'.xs, Prime (β (C'.coord i)))
  (hne : ∀ i ∈ C'.xs, ∀ j ∈ C'.xs, i ≠ j → ¬ β (C'.coord i) ∣ β (C'.coord j))

include hAC hF1 hp hrep hprime hne in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.coordinate_dvd_step (a : S') (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C'.xs → δ l = 0)
    (H : ∀ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' → V.v (τ' a) ≤ V.v (τ' (∏ l, C'.coord l ^ δ l)))
    (e : Fin n → ℕ) (he : ∀ l, e l ≤ δ l) (i : Fin n) (hi : e i < δ i) (b : B)
    (hab : β a = β (∏ l, C'.coord l ^ e l) * b) : β (C'.coord i) ∣ b := by
  have hix : i ∈ C'.xs := by
    by_contra h
    have := hδ i h
    omega
  by_contra hnd
  have hpr := hprime i hix
  have hqP : (Ideal.span {β (C'.coord i)}).IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have hq : (Ideal.comap β (Ideal.span {β (C'.coord i)})).IsPrime := Ideal.comap_isPrime β _
  have hq₀ : (RingHom.ker β).IsPrime := RingHom.ker_isPrime β
  have hle : RingHom.ker β ≤ Ideal.comap β (Ideal.span {β (C'.coord i)}) := fun x hx => by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact Ideal.zero_mem _
  have hpq₀ : (p : S') ∈ RingHom.ker β := RingHom.mem_ker.mpr hp
  have hαq : (∏ l, C'.coord l ^ C'.α l) ∈ Ideal.comap β (Ideal.span {β (C'.coord i)}) := by
    rw [Ideal.mem_comap, map_prod, Ideal.mem_span_singleton]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rw [map_pow]
    exact dvd_pow_self _ (by have := C'.α_pos i hix; omega)
  have hxq₀ : ∀ l ∈ C'.xs, C'.coord l ∉ RingHom.ker β := fun l hl h => (hprime l hl).ne_zero (RingHom.mem_ker.mp h)
  obtain ⟨τ', htilt, hker, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_tilt_point_at_prime V hAC hF1 n S' C' _ _ hq hq₀ hle hpq₀ hαq hxq₀
  have hv1 : ∀ s, s ∉ Ideal.comap β (Ideal.span {β (C'.coord i)}) → V.v (τ' s) = 1 := fun s hs =>
    le_antisymm (V.le_one _) (not_lt.mp (fun h => hs ((hlt s).mp h)))
  have hone : ∀ l ∈ C'.xs, l ≠ i → V.v (τ' (C'.coord l)) = 1 := fun l hl hli => hv1 _ (fun h => by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h
    exact hne i hix l hl (Ne.symm hli) h)
  have hc1 : V.v (τ' (C'.coord i)) < 1 := (hlt _).mpr (by
    rw [Ideal.mem_comap]; exact Ideal.mem_span_singleton_self _)
  have hc0 : 0 < V.v (τ' (C'.coord i)) := pos_iff_ne_zero.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tilt_point_coordinate_value_ne_zero V C' htilt hix)
  obtain ⟨b₀, s₀, hs₀u, hs₀b⟩ := hrep b
  have h0 : β (s₀ * a - (∏ l, C'.coord l ^ e l) * b₀) = 0 := by
    rw [map_sub, map_mul, map_mul, hab, ← hs₀b]; ring
  have h1 := hker _ (RingHom.mem_ker.mpr h0)
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h1
  have h2 := congrArg V.v h1
  rw [map_mul, map_mul] at h2
  have hs₀q : s₀ ∉ Ideal.comap β (Ideal.span {β (C'.coord i)}) := fun h => by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h
    exact hpr.not_isUnit (isUnit_of_dvd_unit h hs₀u)
  have hb₀q : b₀ ∉ Ideal.comap β (Ideal.span {β (C'.coord i)}) := fun h => by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← hs₀b] at h
    rcases hpr.dvd_or_dvd h with h' | h'
    · exact hpr.not_isUnit (isUnit_of_dvd_unit h' hs₀u)
    · exact hnd h'
  rw [hv1 _ hs₀q, hv1 _ hb₀q, one_mul, mul_one,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.value_monomial_of_other_units V C' τ' i hone e (fun l hl => by have := he l; rw [hδ l hl] at this; omega)] at h2
  have hH := H τ' htilt
  rw [h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.value_monomial_of_other_units V C' τ' i hone δ hδ] at hH
  exact absurd hH (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hc0 hc1 hi))

include hAC hF1 hp hrep hprime hne in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.monomial_dvd_of_value_le (a : S') (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C'.xs → δ l = 0)
    (H : ∀ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' → V.v (τ' a) ≤ V.v (τ' (∏ l, C'.coord l ^ δ l))) :
    β (∏ l, C'.coord l ^ δ l) ∣ β a := by
  suffices key : ∀ N : ℕ, ∀ e : Fin n → ℕ, (∀ l, e l ≤ δ l) → ∑ l, (δ l - e l) = N → ∀ b : B,
      β a = β (∏ l, C'.coord l ^ e l) * b → β (∏ l, C'.coord l ^ δ l) ∣ β a by
    exact key _ 0 (fun l => Nat.zero_le _) rfl (β a) (by simp)
  intro N
  induction N with
  | zero =>
    intro e he hN b hab
    have : e = δ := funext fun l => by
      have h1 := (Finset.sum_eq_zero_iff.mp hN) l (Finset.mem_univ l)
      have h2 := he l
      omega
    subst this
    exact ⟨b, hab⟩
  | succ N ih =>
    intro e he hN b hab
    obtain ⟨i, hi⟩ : ∃ i, e i < δ i := by
      by_contra hc
      push_neg at hc
      have : ∑ l, (δ l - e l) = 0 := Finset.sum_eq_zero fun l _ => by have := hc l; omega
      omega
    obtain ⟨b', hb'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.coordinate_dvd_step V C' β hAC hF1 hp hrep hprime hne a δ hδ H e he i hi b hab
    have hsing : ∀ l, δ l - e l = (δ l - (e l + (Pi.single i 1 : Fin n → ℕ) l)) + (Pi.single i 1 : Fin n → ℕ) l := by
      intro l
      by_cases h : l = i
      · subst h; simp; omega
      · simp [Pi.single_eq_of_ne h]
    refine ih (fun l => e l + (Pi.single i 1 : Fin n → ℕ) l) (fun l => ?_) ?_ b' ?_
    · by_cases h : l = i
      · subst h; simp; omega
      · simp [Pi.single_eq_of_ne h]; exact he l
    · rw [Finset.sum_congr rfl (fun l _ => hsing l), Finset.sum_add_distrib] at hN
      have hs1 : ∑ l, (Pi.single i 1 : Fin n → ℕ) l = 1 := by simp
      omega
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DvdMonomialIsUnitMulMonomial.prod_pow_add_single, map_mul, hab, hb']; ring

include hAC hF1 hp hrep hprime in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_unit_multiple_of_monomial (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C'.xs → δ l = 0)
    (hαm : β (∏ l, C'.coord l ^ C'.α l) ∈ maximalIdeal B) {ι : Type*} (s : Finset ι) (g : ι → S')
    (Hsup : ∀ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' → (⨆ y ∈ s, (V.v (τ' (g y)) : ℝ)) = V.v (τ' (∏ l, C'.coord l ^ δ l)))
    (hdiv : ∀ y ∈ s, β (∏ l, C'.coord l ^ δ l) ∣ β (g y)) :
    ∃ y ∈ s, ∃ w : B, IsUnit w ∧ β (g y) = β (∏ l, C'.coord l ^ δ l) * w := by
  by_contra hcon
  push_neg at hcon
  have hq : (Ideal.comap β (maximalIdeal B)).IsPrime := Ideal.comap_isPrime β _
  have hq₀ : (RingHom.ker β).IsPrime := RingHom.ker_isPrime β
  have hle : RingHom.ker β ≤ Ideal.comap β (maximalIdeal B) := fun x hx => by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact Ideal.zero_mem _
  have hpq₀ : (p : S') ∈ RingHom.ker β := RingHom.mem_ker.mpr hp
  have hxq₀ : ∀ l ∈ C'.xs, C'.coord l ∉ RingHom.ker β := fun l hl h => (hprime l hl).ne_zero (RingHom.mem_ker.mp h)
  obtain ⟨τ', htilt, hker, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_tilt_point_at_prime V hAC hF1 n S' C' _ _ hq hq₀ hle hpq₀ hαm hxq₀
  have hv1 : ∀ s, s ∉ Ideal.comap β (maximalIdeal B) → V.v (τ' s) = 1 := fun s hs =>
    le_antisymm (V.le_one _) (not_lt.mp (fun h => hs ((hlt s).mp h)))
  have hpos : 0 < V.v (τ' (∏ l, C'.coord l ^ δ l)) := by
    rw [map_prod, map_prod]
    refine Finset.prod_pos fun l _ => ?_
    rw [map_pow, map_pow]
    by_cases hl : l ∈ C'.xs
    · exact pow_pos (pos_iff_ne_zero.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tilt_point_coordinate_value_ne_zero V C' htilt hl)) _
    · rw [hδ l hl, pow_zero]; exact one_pos
  have key : ∀ y ∈ s, (V.v (τ' (g y)) : ℝ) < V.v (τ' (∏ l, C'.coord l ^ δ l)) := by
    intro y hy
    obtain ⟨r, hr⟩ := hdiv y hy
    have hrm : r ∈ maximalIdeal B := (mem_maximalIdeal r).mpr (fun hu => hcon y hy r hu hr)
    obtain ⟨ρ, σ, hσu, hσr⟩ := hrep r
    have hρq : ρ ∈ Ideal.comap β (maximalIdeal B) := by
      rw [Ideal.mem_comap, ← hσr]; exact Ideal.mul_mem_left _ _ hrm
    have hσq : σ ∉ Ideal.comap β (maximalIdeal B) := fun h => (mem_maximalIdeal _).mp h hσu
    have h0 : β (σ * g y - (∏ l, C'.coord l ^ δ l) * ρ) = 0 := by
      rw [map_sub, map_mul, map_mul, hr, ← hσr]; ring
    have h1 := hker _ (RingHom.mem_ker.mpr h0)
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h1
    have h2 := congrArg V.v h1
    rw [map_mul, map_mul, hv1 σ hσq, one_mul] at h2
    rw [h2]
    exact_mod_cast mul_lt_of_lt_one_right hpos ((hlt ρ).mpr hρq)
  exact absurd (Hsup τ' htilt)
    (ne_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_lt_of_forall_lt s _ (fun _ => NNReal.coe_nonneg _) (by exact_mod_cast hpos) key))

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MonomialUnitMultiple
