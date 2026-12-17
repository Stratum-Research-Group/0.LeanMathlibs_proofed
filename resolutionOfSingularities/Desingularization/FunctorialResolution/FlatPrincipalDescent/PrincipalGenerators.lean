import Desingularization.FunctorialResolution.SmoothStalkMaps.ClosedFiberStalks
namespace Desingularization.FunctorialResolution.FlatPrincipalDescent.PrincipalGenerators
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.FlatPrincipalDescent.exists_mem_eq_mul_generator {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (J : Ideal R) (g : S)
    (hg : g ∈ nonZeroDivisors S) (hJ : J.map ψ = Ideal.span {g}) (Q : Ideal S) [Q.IsPrime] :
    ∃ j ∈ J, ∃ c ∉ Q, ψ j = c * g := by
  by_contra hcon
  push_neg at hcon
  have hle : J.map ψ ≤ Q * Ideal.span {g} := by
    rw [Ideal.map_le_iff_le_comap]
    intro j hj
    have h1 : ψ j ∈ Ideal.span {g} := hJ ▸ Ideal.mem_map_of_mem ψ hj
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    exact Ideal.mem_comap.mpr
      (Ideal.mem_mul_span_singleton.mpr ⟨c, by_contra fun hcQ => hcon j hj c hcQ hc.symm, hc⟩)
  rw [hJ] at hle
  obtain ⟨q, hq, hqg⟩ := Ideal.mem_mul_span_singleton.mp (hle (Ideal.subset_span rfl))
  have h2 : (1 - q) * g = 0 := by rw [sub_mul, one_mul, hqg, sub_self]
  have h3 : 1 - q = 0 := (mem_nonZeroDivisors_iff_right.mp hg) _ h2
  have hq1 : q = 1 := by rw [sub_eq_zero] at h3; exact h3.symm
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr (hq1 ▸ hq))

theorem _root_.Desingularization.FunctorialResolution.FlatPrincipalDescent.map_away_eq_span_singleton_of_flat {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] (J : Ideal R) (g : S)
    (hg : g ∈ nonZeroDivisors S) (hJ : J.map (algebraMap R S) = Ideal.span {g}) (j : R) (c : S)
    (hjc : algebraMap R S j = c * g) (r : R)
    (hr : ∀ p : Ideal R, p.IsPrime → r ∉ p → ∃ Q : Ideal S, Q.IsPrime ∧ c ∉ Q ∧ Q.comap (algebraMap R S) = p)
    (Rr : Type u) [CommRing Rr] [Algebra R Rr] [IsLocalization.Away r Rr] :
    J.map (algebraMap R Rr) = Ideal.span {algebraMap R Rr j} ∧ algebraMap R Rr j ∈ nonZeroDivisors Rr := by
  let T := Localization.Away (c * algebraMap R S r)
  have hTu : IsUnit (algebraMap S T (c * algebraMap R S r)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hTu
  have hcu : IsUnit (algebraMap S T c) := isUnit_of_mul_isUnit_left hTu
  have hru : IsUnit (algebraMap R T r) := by
    rw [IsScalarTower.algebraMap_apply R S T]; exact isUnit_of_mul_isUnit_right hTu
  let θ : Rr →+* T := IsLocalization.Away.lift r hru
  have hθ : θ.comp (algebraMap R Rr) = algebraMap R T := IsLocalization.Away.lift_comp r hru
  let _ : Algebra Rr T := θ.toAlgebra
  have : IsScalarTower R Rr T := IsScalarTower.of_algebraMap_eq' hθ.symm
  have : Module.Flat Rr T := (Module.flat_iff_of_isLocalization Rr (Submonoid.powers r) T).mpr inferInstance
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap Rr T)) := by
    intro P'
    have hpp : (P'.asIdeal.comap (algebraMap R Rr)).IsPrime := Ideal.IsPrime.comap _
    have hrp : r ∉ P'.asIdeal.comap (algebraMap R Rr) := by
      intro h
      exact P'.2.ne_top (P'.asIdeal.eq_top_of_isUnit_mem h (IsLocalization.Away.algebraMap_isUnit r))
    obtain ⟨Q, hQ, hcQ, hQp⟩ := hr _ hpp hrp
    have hrQ : algebraMap R S r ∉ Q := by
      intro h; apply hrp; rw [← hQp]; exact h
    have hdisj : Disjoint ((Submonoid.powers (c * algebraMap R S r) : Submonoid S) : Set S) (Q : Set S) := by
      rw [Ideal.disjoint_powers_iff_notMem_of_isPrime]
      intro h
      rcases hQ.mem_or_mem h with h | h
      · exact hcQ h
      · exact hrQ h
    have hQT : (Q.map (algebraMap S T)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (c * algebraMap R S r)) T Q hQ hdisj
    have hQT' : (Q.map (algebraMap S T)).comap (algebraMap S T) = Q :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (c * algebraMap R S r)) T hQ hdisj
    refine ⟨⟨Q.map (algebraMap S T), hQT⟩, PrimeSpectrum.ext ?_⟩
    change (Q.map (algebraMap S T)).comap (algebraMap Rr T) = P'.asIdeal
    have hc : ((Q.map (algebraMap S T)).comap (algebraMap Rr T)).comap (algebraMap R Rr) =
        P'.asIdeal.comap (algebraMap R Rr) := by
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R S T,
        ← Ideal.comap_comap, hQT', hQp]
    rw [← IsLocalization.map_under (Submonoid.powers r) Rr ((Q.map (algebraMap S T)).comap (algebraMap Rr T)),
      ← IsLocalization.map_under (Submonoid.powers r) Rr P'.asIdeal]
    exact congrArg _ hc
  have : Module.FaithfullyFlat Rr T := Module.FaithfullyFlat.of_comap_surjective hsurj
  have hjT : algebraMap Rr T (algebraMap R Rr j) = algebraMap S T c * algebraMap S T g := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S T, hjc, map_mul]
  constructor
  · have h1 : (J.map (algebraMap R Rr)).map (algebraMap Rr T) =
        (Ideal.span {algebraMap R Rr j}).map (algebraMap Rr T) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R S T, ← Ideal.map_map, hJ,
        Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hjT,
        Ideal.span_singleton_mul_left_unit hcu]
    have := congrArg (Ideal.comap (algebraMap Rr T)) h1
    rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.comap_map_eq_self_of_faithfullyFlat] at this
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    have hinj : Function.Injective (algebraMap Rr T) := FaithfulSMul.algebraMap_injective Rr T
    have hreg : IsSMulRegular S g := Module.Flat.isSMulRegular_of_nonZeroDivisors hg
    have hregT : IsSMulRegular T (algebraMap S T g) :=
      hreg.of_isLocalization T (Submonoid.powers (c * algebraMap R S r))
    have h1 : (algebraMap Rr T x * algebraMap S T c) * algebraMap S T g = 0 := by
      rw [mul_assoc, ← hjT, ← map_mul, hx, map_zero]
    have h2 : algebraMap Rr T x * algebraMap S T c = 0 := by
      have := (isSMulRegular_iff_right_eq_zero_of_smul.mp hregT) (algebraMap Rr T x * algebraMap S T c)
      apply this
      rw [smul_eq_mul, mul_comm]; exact h1
    have h3 : algebraMap Rr T x = 0 := by
      have := congrArg (fun y : T => y * ((hcu.unit⁻¹ : Tˣ) : T)) h2
      simpa [mul_assoc] using this
    exact hinj (by rw [h3, map_zero])

end

end Desingularization.FunctorialResolution.FlatPrincipalDescent.PrincipalGenerators
