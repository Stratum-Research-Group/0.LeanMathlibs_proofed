import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.AdicLimits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PartialDerivativesOverPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
open MvPolynomial
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation

variable {κ : Type u} [Field κ] {m N : ℕ}

noncomputable abbrev varIdealPowerSeries (κ : Type u) [Field κ] (m : ℕ) : Ideal (FormalPowerSeriesRing κ m) := Ideal.span (Set.range MvPowerSeries.X)
noncomputable abbrev coeToPowerSeriesHom (κ : Type u) [Field κ] (m : ℕ) : MvPolynomial (Fin m) κ →+* FormalPowerSeriesRing κ m := MvPolynomial.coeToMvPowerSeries.ringHom
noncomputable abbrev powerSeriesEquivAdicCompletion (κ : Type u) [Field κ] (m : ℕ) := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin m) κ).toRingEquiv

theorem powerSeriesEquivAdicCompletion_coeToPowerSeriesHom (r : MvPolynomial (Fin m) κ) : powerSeriesEquivAdicCompletion κ m (coeToPowerSeriesHom κ m r) = algebraMap _ _ r := by
  simp [powerSeriesEquivAdicCompletion, coeToPowerSeriesHom, AdicCompletion.algebraMap_apply, MvPowerSeries.toAdicCompletion_coe]

theorem map_varIdealPowerSeries_powerSeriesEquivAdicCompletion : (varIdealPowerSeries κ m).map (powerSeriesEquivAdicCompletion κ m) = (idealOfVars (Fin m) κ).map (algebraMap _ (AdicCompletion (idealOfVars (Fin m) κ) _)) := by
  simp_rw [Ideal.map_span, ← Set.range_comp]
  congr 2
  ext1 i
  have h := powerSeriesEquivAdicCompletion_coeToPowerSeriesHom (κ := κ) (X i : MvPolynomial (Fin m) κ)
  simpa [coeToPowerSeriesHom] using h

theorem mem_varIdealPowerSeries_pow_iff (n : ℕ) (f : FormalPowerSeriesRing κ m) : f ∈ varIdealPowerSeries κ m ^ n ↔
    powerSeriesEquivAdicCompletion κ m f ∈ ((idealOfVars (Fin m) κ).map (algebraMap _ (AdicCompletion (idealOfVars (Fin m) κ) _))) ^ n := by
  rw [← map_varIdealPowerSeries_powerSeriesEquivAdicCompletion, ← Ideal.map_pow, Ideal.apply_mem_of_equiv_iff]

theorem exists_sub_coeToPowerSeriesHom_mem_pow (n : ℕ) (f : FormalPowerSeriesRing κ m) : ∃ r, f - coeToPowerSeriesHom κ m r ∈ varIdealPowerSeries κ m ^ n := by
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_map_pow _ (idealOfVars_fg (Fin m) κ) n (powerSeriesEquivAdicCompletion κ m f)
  exact ⟨r, (mem_varIdealPowerSeries_pow_iff n _).2 (by rwa [map_sub, powerSeriesEquivAdicCompletion_coeToPowerSeriesHom])⟩

theorem mem_pow_of_coeToPowerSeriesHom_mem_pow (n : ℕ) (r : MvPolynomial (Fin m) κ) (h : coeToPowerSeriesHom κ m r ∈ varIdealPowerSeries κ m ^ n) : r ∈ idealOfVars (Fin m) κ ^ n :=
  mem_pow_of_algebraMap_mem_map_pow _ (idealOfVars_fg (Fin m) κ) n r (by rw [← powerSeriesEquivAdicCompletion_coeToPowerSeriesHom]; exact (mem_varIdealPowerSeries_pow_iff n _).1 h)

noncomputable abbrev tIdealOverPowerSeries (κ : Type u) [Field κ] (m N : ℕ) : Ideal (MvPolynomialOverPowerSeries κ m N) := Ideal.span (Set.range (tVarOverPowerSeries κ N))
noncomputable def tVarOverPolynomial (κ : Type u) [Field κ] {m : ℕ} (N : ℕ) (i : Fin m) : MvPolynomialOverPolynomial κ m N := C (X i)
noncomputable abbrev tIdealOverPolynomial (κ : Type u) [Field κ] (m N : ℕ) : Ideal (MvPolynomialOverPolynomial κ m N) := Ideal.span (Set.range (tVarOverPolynomial κ N))

theorem mapToPowerSeries_tVarOverPolynomial (i : Fin m) : mapToPowerSeries κ m N (tVarOverPolynomial κ N i) = tVarOverPowerSeries κ N i := by simp [mapToPowerSeries, tVarOverPolynomial, tVarOverPowerSeries]

theorem tIdealOverPowerSeries_eq : tIdealOverPowerSeries κ m N = (varIdealPowerSeries κ m).map C := by
  rw [Ideal.map_span, ← Set.range_comp]; rfl

theorem tIdealOverPolynomial_eq : tIdealOverPolynomial κ m N = (idealOfVars (Fin m) κ).map C := by
  rw [idealOfVars, Ideal.map_span, ← Set.range_comp]; rfl

theorem exists_sub_mapToPowerSeries_mem_pow (n : ℕ) (f : MvPolynomialOverPowerSeries κ m N) : ∃ r, f - mapToPowerSeries κ m N r ∈ tIdealOverPowerSeries κ m N ^ n := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨r, hr⟩ := exists_sub_coeToPowerSeriesHom_mem_pow n a
    refine ⟨C r, ?_⟩
    rw [tIdealOverPowerSeries_eq, ← Ideal.map_pow]
    have h := Ideal.mem_map_of_mem (C : FormalPowerSeriesRing κ m →+* MvPolynomialOverPowerSeries κ m N) hr
    simpa [mapToPowerSeries] using h
  | add f g hf hg =>
    obtain ⟨r, hr⟩ := hf
    obtain ⟨s, hs⟩ := hg
    exact ⟨r + s, by convert add_mem hr hs using 1; rw [map_add]; ring⟩
  | mul_X f i hf =>
    obtain ⟨r, hr⟩ := hf
    refine ⟨r * X i, ?_⟩
    convert Ideal.mul_mem_right (X i) _ hr using 1
    simp [mapToPowerSeries]; ring

theorem mem_pow_of_mapToPowerSeries_mem_pow (n : ℕ) (r : MvPolynomialOverPolynomial κ m N) (h : mapToPowerSeries κ m N r ∈ tIdealOverPowerSeries κ m N ^ n) : r ∈ tIdealOverPolynomial κ m N ^ n := by
  rw [tIdealOverPowerSeries_eq, ← Ideal.map_pow, mem_map_C_iff] at h
  rw [tIdealOverPolynomial_eq, ← Ideal.map_pow, mem_map_C_iff]
  intro d
  exact mem_pow_of_coeToPowerSeriesHom_mem_pow n _ (by simpa [mapToPowerSeries, coeff_map] using h d)

theorem exists_mvPolynomialOverPowerSeries_lift {C' : Type u} [CommRing C'] (K : Ideal C') [IsAdicComplete K C'] (g : MvPolynomialOverPolynomial κ m N →+* C')
    (hg : ∀ i, g (tVarOverPolynomial κ N i) ∈ K) : ∃ G : MvPolynomialOverPowerSeries κ m N →+* C', ∀ r, G (mapToPowerSeries κ m N r) = g r := by
  obtain ⟨G, hG⟩ := exists_adicCompletion_lift (idealOfVars (Fin m) κ) K (g.comp C) (by
    rw [idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hg i)
  refine ⟨eval₂Hom (G.comp (powerSeriesEquivAdicCompletion κ m).toRingHom) fun j => g (X j), fun r => ?_⟩
  induction r using MvPolynomial.induction_on with
  | C a =>
    have h := hG a
    rw [← powerSeriesEquivAdicCompletion_coeToPowerSeriesHom] at h
    simpa [mapToPowerSeries] using h
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, map_mul, hf, map_mul]; simp [mapToPowerSeries]

section
variable {R : Type u} [CommRing R]

theorem apply_mem_pow_of_mem_pow_succ (d : IntDerivation R) (I : Ideal R) (n : ℕ) {x : R} (hx : x ∈ I ^ (n + 1)) : d.1 x ∈ I ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => by
      rw [map_add]; exact add_mem ha hb
    rw [d.2]
    refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
    rw [pow_succ']
    exact Ideal.mul_mem_mul hb (ih ha)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation
