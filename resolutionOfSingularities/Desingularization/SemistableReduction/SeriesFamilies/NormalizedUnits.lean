import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_one (R : Subalgebra k K) : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_C (R : Subalgebra k K) {x : K} (hx : x ∈ R) : HasCoeffsIn (R : Set K) (C x : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact R.zero_mem

theorem hasCoeffsIn_mul (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_sub (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F - G) := by
  intro d
  rw [map_sub]
  exact R.sub_mem (hF _) (hG _)

theorem spanIn_self (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R (R : Set K) = R := by
  apply Set.Subset.antisymm
  · intro x hx
    let S : Submodule R K :=
      { carrier := (R : Set K)
        add_mem' := fun ha hb => R.add_mem ha hb
        zero_mem' := R.zero_mem
        smul_mem' := fun r x hx => by
          rw [Algebra.smul_def]
          exact R.mul_mem r.2 hx }
    have : Submodule.span R (R : Set K) ≤ S := Submodule.span_le.mpr fun y hy => hy
    exact this hx
  · intro x hx
    exact Submodule.subset_span hx

def normalizedUnitsWithCoeffsIn (R : Subalgebra k K) : Subgroup (MvPowerSeries σ K)ˣ where
  carrier := {U | HasCoeffsIn (R : Set K) (U : MvPowerSeries σ K) ∧ HasCoeffsIn (R : Set K) ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) ∧
    constantCoeff (U : MvPowerSeries σ K) = 1}
  one_mem' := ⟨hasCoeffsIn_one R, by simpa using hasCoeffsIn_one R, by simp⟩
  mul_mem' := by
    rintro U V ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using hasCoeffsIn_mul R h1 h1'
    · simpa [mul_inv_rev] using hasCoeffsIn_mul R h2' h2
    · simp [h3, h3']
  inv_mem' := by
    rintro U ⟨h1, h2, h3⟩
    refine ⟨h2, by simpa using h1, ?_⟩
    have := congrArg (fun F => constantCoeff F) U.inv_mul
    simp only [map_mul, map_one, h3, mul_one] at this
    exact this

theorem hasCoeffsIn_X (R : Subalgebra k K) (j : σ) : HasCoeffsIn (R : Set K) (X j : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_add (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact R.add_mem (hF _) (hG _)

def unitsWithNormalizedImage (τ : SeriesAlgHom k K σ) (R : Subalgebra k K) : Subgroup Kˣ where
  carrier := {x | ∃ U ∈ normalizedUnitsWithCoeffsIn (σ := σ) R, τ (x : K) = C (x : K) * (U : MvPowerSeries σ K)}
  one_mem' := ⟨1, (normalizedUnitsWithCoeffsIn R).one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨U, hU, hx⟩ ⟨V, hV, hy⟩
    refine ⟨U * V, (normalizedUnitsWithCoeffsIn R).mul_mem hU hV, ?_⟩
    simp only [Units.val_mul, map_mul, hx, hy]
    ring
  inv_mem' := by
    rintro x ⟨U, hU, hx⟩
    refine ⟨U⁻¹, (normalizedUnitsWithCoeffsIn R).inv_mem hU, ?_⟩
    have h1 : τ ((x⁻¹ : Kˣ) : K) * τ (x : K) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h2 : (C (x : K) : MvPowerSeries σ K) * C ((x⁻¹ : Kˣ) : K) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have h3 : (U : MvPowerSeries σ K) * ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = 1 := U.mul_inv
    calc τ ((x⁻¹ : Kˣ) : K) = τ ((x⁻¹ : Kˣ) : K) * ((C (x : K) * C ((x⁻¹ : Kˣ) : K)) *
          ((U : MvPowerSeries σ K) * ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K))) := by rw [h2, h3]; simp
      _ = (τ ((x⁻¹ : Kˣ) : K) * τ (x : K)) * (C ((x⁻¹ : Kˣ) : K) *
          ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)) := by rw [hx]; ring
      _ = _ := by rw [h1, one_mul]

theorem mapsToUnitMultiple_of_mem {τ : SeriesAlgHom k K σ} {R : Subalgebra k K} {x : Kˣ} (h : x ∈ unitsWithNormalizedImage τ R) : MapsToUnitMultiple (R : Set K) τ (x : K) := by
  obtain ⟨U, ⟨h1, -, h3⟩, hx⟩ := h
  exact ⟨U, h1, h3, hx⟩

theorem mem_unitsWithNormalizedImage_of_mapsToUnitMultiple (hA : CoeffSpanProperties k) {τ : SeriesAlgHom k K σ} {R : Subalgebra k K} {x : Kˣ} (h : MapsToUnitMultiple (R : Set K) τ (x : K)) :
    x ∈ unitsWithNormalizedImage τ R := by
  obtain ⟨u, hu, hu1, hx⟩ := h
  have hU : Desingularization.LogRegularModels.IsUnitIn R (constantCoeff u) := by
    rw [hu1]; exact ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩
  obtain ⟨hi, hmi⟩ := hA.coefIn_inv hu hU
  refine ⟨⟨u, u⁻¹, hmi, by rw [mul_comm]; exact hmi⟩, ⟨hu, hi, hu1⟩, hx⟩

theorem prod_zpow_mem {r : ℕ} (e : Fin r → Kˣ) (H : Subgroup Kˣ) (h : ∀ i, e i ∈ H) (a : Fin r → ℤ) :
    (∏ i, e i ^ a i) ∈ H :=
  H.prod_mem fun i _ => H.zpow_mem (h i) _

theorem exists_sub_eq_of_closure_eq_top {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (z : Fin r → ℤ) : ∃ a ∈ Q, ∃ b ∈ Q, z = a - b := by
  let H : AddSubgroup (Fin r → ℤ) :=
    { carrier := {z | ∃ a ∈ Q, ∃ b ∈ Q, z = a - b}
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        exact ⟨a + a', Q.add_mem ha ha', b + b', Q.add_mem hb hb', by abel⟩
      zero_mem' := ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨b, hb, a, ha, by abel⟩ }
  have hle : AddSubgroup.closure (Q : Set (Fin r → ℤ)) ≤ H :=
    (AddSubgroup.closure_le H).mpr fun a ha => ⟨a, ha, 0, Q.zero_mem, by simp⟩
  rw [hQ] at hle
  exact hle (AddSubgroup.mem_top z)

theorem mem_of_forall_prod_zpow_mem {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (H : Subgroup Kˣ)
    (h : ∀ a ∈ Q, (∏ i, e i ^ a i) ∈ H) (i : Fin r) : e i ∈ H := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := exists_sub_eq_of_closure_eq_top Q hQ (Pi.single i 1)
  have h1 : (∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j) = e i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have h2 : (∏ j, e j ^ (a - b) j) = (∏ j, e j ^ a j) * (∏ j, e j ^ b j)⁻¹ := by
    simp [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [← h1, hab, h2]
  exact H.mul_mem (h a ha) (H.inv_mem (h b hb))

end Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
