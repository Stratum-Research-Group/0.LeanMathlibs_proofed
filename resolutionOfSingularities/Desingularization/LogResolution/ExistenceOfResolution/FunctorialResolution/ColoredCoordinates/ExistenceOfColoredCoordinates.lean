import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.StalkSpecialization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.RegularStalk
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.RadicalSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.UnitGeneralization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.LogCoordinateUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.PartialRegularSystem
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.ExistenceOfColoredCoordinates
open AlgebraicGeometry CategoryTheory Topology IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.exists_coloredCoordinates (k : Type u) [CommRing k] [IsNoetherianRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ColoredCoordinates.{u} k := by
  classical
  intro K _ _ S _ M ι B y f π hgood hf hπ C hC
  obtain ⟨hreg, m, z, hspan, hdim, σ, hσ, hcolz⟩ := hgood
  set e : S.presheaf.stalk y ≃+* M.point y := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkEquivImage M y with he
  have heK : ∀ a, ((e a : M.point y) : K) = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom a) := fun a => rfl
  have hC' : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := hC
  have hei : ∀ i, ((C.e i : Kˣ) : K) ∈ M.point y := fun i => by
    have := C.mem _ ((hC' (Pi.single i 1)).mpr fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj])
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.prod_zpow_single] at this
  let b : Fin C.r → S.presheaf.stalk y := fun i => e.symm ⟨_, hei i⟩
  have hb : ∀ i, M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom (b i)) = ((C.e i : Kˣ) : K) := fun i => by
    rw [← heK]; simp [b]
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal z hspan hdim
  have hzp : ∀ j, Prime (z j) := fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.prime_of_toCotangent_ne_zero _ (hP.1 j) (hP.2.ne_zero j)
  obtain ⟨-, m', z', hspan', hdim', κ, -, hzx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.regular_stalk_of_snc_coordinates k K S M π y C hC
  have hP' := _root_.Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal z' hspan' hdim'
  have hbz : ∀ i, b i = z' (κ i) := fun i => by
    apply e.injective; apply Subtype.ext
    rw [heK, heK, hb, hzx i]; rfl
  have hbp : ∀ i, Prime (b i) := fun i => by
    rw [hbz]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.prime_of_toCotangent_ne_zero _ (hP'.1 _) (hP'.2.ne_zero _)
  set F0 := S.presheaf.germ ⊤ y trivial f with hF0def
  have hF : ∀ (y' : S) (h : y' ⤳ y), ¬ IsUnit ((S.presheaf.stalkSpecializes h).hom F0) ↔ ∃ n, y' ∈ B n := by
    intro y' h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.isUnit_stalkSpecializes_iff M h, hF0def, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.functionField_germ_eq_of_specializes h f]; exact hf y'
  have hcol : ∀ n : {n : ι // y ∈ B n}, ∃ i, Associated (z (σ n)) (b i) := by
    intro n
    have hZ0 : z (σ n) ≠ 0 := (hzp _).ne_zero
    haveI hPr : (Ideal.span {z (σ n)}).IsPrime := (Ideal.span_singleton_prime hZ0).mpr (hzp _)
    obtain ⟨y', h, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.exists_generization_isUnit_iff S y (Ideal.span {z (σ n)})
    have hy' : y' ∈ B n.1 := (hcolz n y' h).mpr (by rw [hu, not_not]; exact Ideal.subset_span rfl)
    have hF0 : F0 ∈ Ideal.span {z (σ n)} := by
      have := (hF y' h).mpr ⟨n.1, hy'⟩
      rwa [hu, not_not] at this
    obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
    have hE : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn (M.point y) {M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom F0)} := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.radicalIn_spanIn, ← hπ, hrad]
      refine ⟨C.mem _ ha₀, 1, ?_⟩
      rw [pow_one]; exact Submodule.subset_span rfl
    obtain ⟨-, N, hN⟩ := hE
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hN
    set t : Fin C.r → ℕ := fun i => (a₀ i).toNat with htdef
    have ha : ∀ i, a₀ i = (t i : ℤ) := fun i => (Int.toNat_of_nonneg ((hC' a₀).mp ha₀ i)).symm
    have hEK : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) = ∏ i, ((C.e i : Kˣ) : K) ^ t i := by
      rw [Units.coe_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ha i, zpow_natCast, Units.val_pow_eq_pow_val]
    have hEb : ((e (∏ i, b i ^ t i) : M.point y) : K) = ((∏ i, C.e i ^ a₀ i : Kˣ) : K) := by
      rw [hEK, map_prod]
      push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow]; push_cast; rw [heK, hb]
    have hmem : (∏ i, b i ^ t i) ^ N ∈ Ideal.span {z (σ n)} := by
      have h1 : (∏ i, b i ^ t i) ^ N = e.symm c * F0 := by
        apply e.injective; apply Subtype.ext
        rw [map_pow, map_mul, e.apply_symm_apply]
        push_cast
        rw [hEb, heK, ← hc]; rfl
      rw [h1]; exact Ideal.mul_mem_left _ _ hF0
    have h2 := hPr.mem_of_pow_mem N hmem
    rw [hPr.prod_mem_iff] at h2
    obtain ⟨i, -, hi⟩ := h2
    have hbi : b i ∈ Ideal.span {z (σ n)} := hPr.mem_of_pow_mem _ hi
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp hbi
    have hcu : IsUnit c' := by
      rcases (hbp i).irreducible.isUnit_or_isUnit (show b i = z (σ n) * c' by rw [← hc', mul_comm]) with h | h
      · exact absurd h (hzp _).not_isUnit
      · exact h
    exact ⟨i, hcu.unit, by rw [IsUnit.unit_spec, mul_comm]; exact hc'⟩
  choose ι' hι' using hcol
  refine ⟨b, ι', hb, ?_, ?_⟩
  · intro n n' hnn
    have h2 := (hι' n').symm
    rw [← hnn] at h2
    have h3 := (hι' n).trans h2
    by_contra hne
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.not_dvd_of_partialRegularSystem z hP (fun h => hne (hσ h)) h3.dvd
  · intro n y' h
    rw [hcolz n y' h]
    obtain ⟨u, hu⟩ := hι' n
    rw [← hu, map_mul]
    have hu' : IsUnit ((S.presheaf.stalkSpecializes h).hom (u : S.presheaf.stalk y)) := u.isUnit.map _
    rw [IsUnit.mul_iff, and_iff_left hu']

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.ExistenceOfColoredCoordinates
