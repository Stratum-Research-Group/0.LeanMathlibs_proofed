import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.PrimeCoordinates
open IsLocalRing

universe u w

section

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.coordinate_dvd_monomial (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {l : Fin n} (hl : l ∈ C.xs) : C.coord l ∣ ∏ i, C.coord i ^ C.α i :=
  (dvd_pow_self (C.coord l) (by have := C.α_pos l hl; omega)).trans
    (Finset.dvd_prod_of_mem (fun i => C.coord i ^ C.α i) (Finset.mem_univ l))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.exists_natCast_eq_add_coordinate_mul (p : ℕ) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {l : Fin n} (hl : l ∈ C.xs) :
    ∃ r : S, (p : S) = C.equation p + C.coord l * r := by
  obtain ⟨r, hr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.coordinate_dvd_monomial C hl
  exact ⟨r * C.g, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, hr]; ring⟩

variable (p : ℕ) [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.span_coordinate_isPrime (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {l : Fin n} (hl : l ∈ C.xs)
    {O : Type*} [CommRing O] [Algebra (S ⧸ Ideal.span {C.equation p}) O]
    (𝔮 : Ideal (S ⧸ Ideal.span {C.equation p})) [𝔮.IsPrime] [IsLocalization.AtPrime O 𝔮]
    (hq : Ideal.Quotient.mk _ (C.coord l) ∈ 𝔮) :
    (Ideal.span {algebraMap _ O (Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord l))}).IsPrime := by
  classical
  set mk := Ideal.Quotient.mk (Ideal.span {C.equation p}) with hmk
  set P : Ideal S := 𝔮.comap mk with hP
  have hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have htP : C.coord l ∈ P := hq
  have hF0 : mk (C.equation p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hFP : C.equation p ∈ P := by
    show mk (C.equation p) ∈ 𝔮
    rw [hF0]; exact 𝔮.zero_mem
  obtain ⟨r, hr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.exists_natCast_eq_add_coordinate_mul p C hl
  have hpP : (p : S) ∈ P := by rw [hr]; exact P.add_mem hFP (P.mul_mem_right _ htP)
  have : IsRegularLocalRing (Localization.AtPrime P) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isRegularLocalRing_localization C P
  obtain ⟨hy, hli⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.cotangent_linearIndependent_localization p C P (k := 1) (fun _ => l)
    (fun a b _ => Subsingleton.elim a b) hpP (fun _ => htP)
  obtain ⟨_, hreg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent _ hy hli
  set J : Ideal (Localization.AtPrime P) := Ideal.span (Set.range fun j =>
    algebraMap S (Localization.AtPrime P)
      ((Fin.cases (p : S) (fun j => C.coord ((fun _ : Fin 1 => l) j)) : Fin (1 + 1) → S) j)) with hJdef
  have hJ : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp (_root_.IsRegularLocalRing.isDomain _)
  have hJ0 : algebraMap S (Localization.AtPrime P) (p : S) ∈ J := Ideal.subset_span ⟨0, rfl⟩
  have hJ1 : algebraMap S (Localization.AtPrime P) (C.coord l) ∈ J := Ideal.subset_span ⟨1, rfl⟩
  have hJmap : J = (Ideal.span {(p : S), C.coord l}).map (algebraMap S (Localization.AtPrime P)) := by
    rw [Ideal.map_span, hJdef]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ,
      Fin.cases_zero, Fin.cases_succ, exists_const]
    constructor
    · rintro (h | h)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨C.coord l, Or.inr rfl, h⟩
    · rintro ⟨x, (rfl | rfl), h⟩
      · exact Or.inl h
      · exact Or.inr h
  set M : Ideal S := J.comap (algebraMap S (Localization.AtPrime P)) with hMdef
  have hM : M.IsPrime := Ideal.comap_isPrime _ _
  have hMP : M ≤ P := by
    intro s hs
    have h1 : algebraMap S (Localization.AtPrime P) s ∈ maximalIdeal (Localization.AtPrime P) :=
      le_maximalIdeal hJ.ne_top hs
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P s).mp h1
  have hFM : C.equation p ∈ M := by
    show algebraMap S (Localization.AtPrime P) (C.equation p) ∈ J
    have e : C.equation p = p - C.coord l * r := by rw [hr]; ring
    rw [e, map_sub, map_mul]
    exact J.sub_mem hJ0 (J.mul_mem_right _ hJ1)
  have hker : RingHom.ker mk ≤ M := by
    rw [hmk, Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]; exact hFM
  have hMT : (M.map mk).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hMTq : M.map mk ≤ 𝔮 := Ideal.map_le_iff_le_comap.mpr hMP
  have hdisj : Disjoint (𝔮.primeCompl : Set (S ⧸ Ideal.span {C.equation p})) (M.map mk : Set _) :=
    Set.disjoint_left.mpr fun x hx hxM => hx (hMTq hxM)
  have hMO : ((M.map mk).map (algebraMap _ O)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint 𝔮.primeCompl O _ hMT hdisj
  suffices h : Ideal.span {algebraMap _ O (mk (C.coord l))} = (M.map mk).map (algebraMap _ O) by
    rw [h]; exact hMO
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hJ1)
  · rw [Ideal.map_le_iff_le_comap]
    intro t ht
    obtain ⟨s, hs, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp ht
    have hs' : algebraMap S (Localization.AtPrime P) s ∈
        (Ideal.span {(p : S), C.coord l}).map (algebraMap S (Localization.AtPrime P)) := hJmap ▸ hs
    obtain ⟨⟨⟨a, ha⟩, ⟨u, hu⟩⟩, hau⟩ :=
      (IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)).mp hs'
    simp only at hau
    rw [← map_mul] at hau
    obtain ⟨⟨c, hc⟩, hcau⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hau
    simp only at hcau
    obtain ⟨α, β, hab⟩ := Ideal.mem_span_pair.mp ha
    have key : mk (c * u) * mk s = mk (c * (α * r + β)) * mk (C.coord l) := by
      have e : mk (c * (s * u)) = mk (c * a) := by rw [hcau]
      rw [← hab, hr] at e
      simp only [map_mul, map_add, hF0] at e ⊢
      linear_combination e
    have hcu : mk (c * u) ∈ 𝔮.primeCompl := (P.primeCompl.mul_mem hc hu : c * u ∉ P)
    have hunit : IsUnit (algebraMap _ O (mk (c * u))) := IsLocalization.map_units O (⟨_, hcu⟩ : 𝔮.primeCompl)
    show algebraMap _ O (mk s) ∈ Ideal.span {algebraMap _ O (mk (C.coord l))}
    rw [← Ideal.unit_mul_mem_iff_mem _ hunit, ← map_mul, key, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

omit [Fact p.Prime] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.regular_parameter_not_mem_sq {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m) (i : Fin m) :
    z i ∉ maximalIdeal R ^ 2 := by
  have hzm : ∀ j, z j ∈ maximalIdeal R := fun j => hz ▸ Ideal.subset_span ⟨j, rfl⟩
  refine _root_.IsRegularLocalRing.notMem_maximalIdeal_sq z hzm ?_ i
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · have h1 : Submodule.span R (Set.range fun j => (⟨z j, hzm j⟩ : maximalIdeal R)) = ⊤ := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.span_eq_top_iff_span_image_val_eq, ← Set.range_comp]
      exact hz
    have h2 := (CotangentSpace.span_image_eq_top_iff (R := R)).mpr h1
    rw [← Set.range_comp] at h2
    exact h2.ge
  · rw [Fintype.card_fin, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
      (IsNoetherian.noetherian _)]
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hdim] at h
    exact_mod_cast h.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoordinatePrimality.PrimeCoordinates
