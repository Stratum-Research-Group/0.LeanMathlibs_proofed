import Desingularization.FunctorialResolution.FormalTubes.ArcLifting.ResidueSurjectivity
import Desingularization.FunctorialResolution.FormalTubes.ArcLifting.HahnExpansion
import Desingularization.FunctorialResolution.FormalTubes.ArcLifting.DominatingValuationRing
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ArcLifting

open IsLocalRing

private lemma curvePoint_const_eq {κ V : Type*} [Field κ] [CommRing V] [IsLocalRing V] [Algebra κ V]
    {v : V} {c c' : κ} (h : v - algebraMap κ V c ∈ maximalIdeal V)
    (h' : v - algebraMap κ V c' ∈ maximalIdeal V) : c = c' := by
  by_contra hne
  have hmem : algebraMap κ V (c - c') ∈ maximalIdeal V := by
    have hsub := Ideal.sub_mem _ h' h
    rw [map_sub]
    convert hsub using 1
    ring
  have hu : IsUnit (algebraMap κ V (c - c')) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map _
  exact (mem_maximalIdeal _).mp hmem hu

private noncomputable def curvePointResidue {κ V : Type*} [Field κ] [CommRing V] [IsLocalRing V]
    [Algebra κ V] (h : ∀ v : V, ∃ c : κ, v - algebraMap κ V c ∈ maximalIdeal V) : V →ₐ[κ] κ where
  toFun v := Classical.choose (h v)
  map_one' := curvePoint_const_eq (Classical.choose_spec (h 1)) (by simp)
  map_mul' v w := by
    refine curvePoint_const_eq (Classical.choose_spec (h (v * w))) ?_
    have hv := Classical.choose_spec (h v)
    have hw := Classical.choose_spec (h w)
    have e : v * w - algebraMap κ V (Classical.choose (h v) * Classical.choose (h w)) =
        (v - algebraMap κ V (Classical.choose (h v))) * w +
          algebraMap κ V (Classical.choose (h v)) * (w - algebraMap κ V (Classical.choose (h w))) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hv) (Ideal.mul_mem_left _ _ hw)
  map_zero' := curvePoint_const_eq (Classical.choose_spec (h 0)) (by simp)
  map_add' v w := by
    refine curvePoint_const_eq (Classical.choose_spec (h (v + w))) ?_
    have hv := Classical.choose_spec (h v)
    have hw := Classical.choose_spec (h w)
    have e : v + w - algebraMap κ V (Classical.choose (h v) + Classical.choose (h w)) =
        (v - algebraMap κ V (Classical.choose (h v))) + (w - algebraMap κ V (Classical.choose (h w))) := by
      rw [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hv hw
  commutes' c := curvePoint_const_eq (Classical.choose_spec (h (algebraMap κ V c))) (by simp)

private lemma curvePointResidue_sub_mem {κ V : Type*} [Field κ] [CommRing V] [IsLocalRing V]
    [Algebra κ V] (h : ∀ v : V, ∃ c : κ, v - algebraMap κ V c ∈ maximalIdeal V) (v : V) :
    v - algebraMap κ V (curvePointResidue h v) ∈ maximalIdeal V :=
  Classical.choose_spec (h v)

private lemma curvePointResidue_eq {κ V : Type*} [Field κ] [CommRing V] [IsLocalRing V]
    [Algebra κ V] (h : ∀ v : V, ∃ c : κ, v - algebraMap κ V c ∈ maximalIdeal V) {v : V} {c : κ}
    (hv : v - algebraMap κ V c ∈ maximalIdeal V) : curvePointResidue h v = c :=
  curvePoint_const_eq (Classical.choose_spec (h v)) hv

theorem exists_hahnArc_of_curve_point {κ D : Type u} [Field κ] [IsAlgClosed κ] [CommRing D] [IsDomain D] [IsNoetherianRing D]
    [Algebra κ D] (M : Ideal D) [M.IsMaximal] (hM : M.height ≤ 1)
    (hκ : ∀ d, ∃ c : κ, d - algebraMap κ D c ∈ M) (T : D) (hT0 : T ≠ 0) (hT : T ∈ M) :
    ∃ φ : D →ₐ[κ] HahnRing κ, φ T ≠ 0 ∧ hahnNorm (φ T) < 1 ∧ ∀ d c, d - algebraMap κ D c ∈ M → _root_.Desingularization.FunctorialResolution.FormalTubes.residue (φ d) = c := by
  classical
  obtain ⟨V, hV, hDV, hMV⟩ := exists_discreteValuationRing_dominating M T hT0 hT
  haveI := hV
  let ψ : D →+* V := (algebraMap D (FractionRing D)).codRestrict V hDV
  have hψ : ∀ d, ((ψ d : V) : FractionRing D) = algebraMap D (FractionRing D) d := fun _ => rfl
  have hψinj : Function.Injective ψ := by
    intro a b hab
    apply IsFractionRing.injective D (FractionRing D)
    rw [← hψ, ← hψ, hab]
  have hψM : ∀ d ∈ M, ψ d ∈ maximalIdeal V := fun d hd =>
    (V.valuation_lt_one_iff (ψ d)).mpr (hMV d hd)
  letI : Algebra κ V := (ψ.comp (algebraMap κ D)).toAlgebra
  have hunit : ∀ y : M.primeCompl, IsUnit (ψ y) := by
    rintro ⟨y, hy⟩
    show IsUnit (ψ y)
    obtain ⟨z, i, hi, e⟩ := Ideal.IsMaximal.exists_inv ‹M.IsMaximal› hy
    have hzy : z * y = 1 - i := by rw [← e]; ring
    have hu : IsUnit (ψ z * ψ y) := by
      rw [← map_mul, hzy, map_sub, map_one]
      exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).mp (hψM i hi))
    exact isUnit_of_mul_isUnit_right hu
  have hDA : Function.Injective (algebraMap D (Localization.AtPrime M)) :=
    IsLocalization.injective _ M.primeCompl_le_nonZeroDivisors
  let ι₀ : Localization.AtPrime M →+* V :=
    IsLocalization.lift (M := M.primeCompl) (S := Localization.AtPrime M) hunit
  have hι₀ : ∀ d, ι₀ (algebraMap D (Localization.AtPrime M) d) = ψ d := fun d =>
    IsLocalization.lift_eq hunit d
  let ι : Localization.AtPrime M →ₐ[κ] V :=
    { ι₀ with
      commutes' := fun c => by
        show ι₀ (algebraMap κ (Localization.AtPrime M) c) = algebraMap κ V c
        rw [IsScalarTower.algebraMap_apply κ D (Localization.AtPrime M), hι₀]
        rfl }
  have hιinj : Function.Injective ι := by
    show Function.Injective ι₀
    rw [IsLocalization.lift_injective_iff]
    exact fun x y => hDA.eq_iff.trans hψinj.eq_iff.symm
  have hfrac : ∀ b : V, ∃ c d, d ≠ 0 ∧ ι d * b = ι c := by
    intro b
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors D) (b : FractionRing D)
    change (b : FractionRing D) * algebraMap D _ (s : D) = algebraMap D _ x at hxs
    refine ⟨algebraMap D _ x, algebraMap D _ (s : D), ?_, ?_⟩
    · intro h0
      exact nonZeroDivisors.ne_zero s.2 (hDA (h0.trans (map_zero _).symm))
    · show ι₀ _ * b = ι₀ _
      rw [hι₀, hι₀]
      apply Subtype.ext
      show algebraMap D (FractionRing D) (s : D) * (b : FractionRing D) = algebraMap D (FractionRing D) x
      rw [mul_comm]
      exact hxs
  have hmax : ∀ x ∈ maximalIdeal (Localization.AtPrime M), ι x ∈ maximalIdeal V := by
    intro x hx
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj M.primeCompl x
    change x * algebraMap D _ (s : D) = algebraMap D _ a at hxs
    have ha : a ∈ M := by
      have hmem : algebraMap D (Localization.AtPrime M) a ∈ maximalIdeal (Localization.AtPrime M) := by
        rw [← hxs]; exact Ideal.mul_mem_right _ _ hx
      rw [← Localization.AtPrime.under_maximalIdeal (I := M)]
      exact hmem
    have e : ι₀ x * ψ s = ψ a := by
      rw [← hι₀ (s : D), ← hι₀ a, ← map_mul, hxs]
    show ι₀ x ∈ maximalIdeal V
    rcases (maximalIdeal.isMaximal V).isPrime.mem_or_mem (by rw [e]; exact hψM a ha) with h | h
    · exact h
    · exact absurd (hunit s) ((mem_maximalIdeal _).mp h)
  have hresA : ∀ x : Localization.AtPrime M, ∃ c : κ,
      x - algebraMap κ (Localization.AtPrime M) c ∈ maximalIdeal (Localization.AtPrime M) := by
    intro x
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj M.primeCompl x
    change x * algebraMap D _ (s : D) = algebraMap D _ a at hxs
    obtain ⟨ca, hca⟩ := hκ a
    obtain ⟨cs, hcs⟩ := hκ s
    have hcs0 : cs ≠ 0 := by
      rintro rfl
      apply s.2
      simpa using hcs
    refine ⟨ca / cs, ?_⟩
    have hmemD : a - algebraMap κ D (ca / cs) * s ∈ M := by
      have e : a - algebraMap κ D (ca / cs) * s =
          (a - algebraMap κ D ca) - algebraMap κ D (ca / cs) * (s - algebraMap κ D cs) := by
        rw [mul_sub, ← map_mul, div_mul_cancel₀ ca hcs0]; ring
      rw [e]
      exact M.sub_mem hca (M.mul_mem_left _ hcs)
    have e : (x - algebraMap κ (Localization.AtPrime M) (ca / cs)) *
        algebraMap D (Localization.AtPrime M) s =
        algebraMap D (Localization.AtPrime M) (a - algebraMap κ D (ca / cs) * s) := by
      rw [sub_mul, hxs, map_sub, map_mul, IsScalarTower.algebraMap_apply κ D (Localization.AtPrime M)]
    have hm : algebraMap D (Localization.AtPrime M) (a - algebraMap κ D (ca / cs) * s) ∈
        maximalIdeal (Localization.AtPrime M) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hmemD
    have hsu : IsUnit (algebraMap D (Localization.AtPrime M) s) := IsLocalization.map_units _ s
    rcases (maximalIdeal.isMaximal _).isPrime.mem_or_mem (by rw [e]; exact hm) with h | h
    · exact h
    · exact absurd hsu ((mem_maximalIdeal _).mp h)
  haveI : Ring.KrullDimLE 1 (Localization.AtPrime M) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height M]
    exact_mod_cast hM
  have hTA0 : algebraMap D (Localization.AtPrime M) T ≠ 0 := fun h0 =>
    hT0 (hDA (h0.trans (map_zero _).symm))
  have hTAm : algebraMap D (Localization.AtPrime M) T ∈ maximalIdeal (Localization.AtPrime M) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hT
  have hresV := exists_constant_sub_mem_maximalIdeal (κ := κ) (A := Localization.AtPrime M) (V := V)
    ι hιinj hfrac hmax hresA _ hTA0 hTAm
  obtain ⟨φV, hφinj, hφres⟩ :=
    exists_injective_hahnExpansion (curvePointResidue hresV) (curvePointResidue_sub_mem hresV)
  let ψκ : D →ₐ[κ] V := { ψ with commutes' := fun _ => rfl }
  refine ⟨φV.comp ψκ, ?_, ?_, ?_⟩
  · intro h
    have h1 : ψ T = 0 := hφinj (by rw [map_zero]; exact h)
    exact hT0 (hψinj (by rw [h1, map_zero]))
  · rw [← HahnNorm.residue_eq_zero_iff]
    show residue (φV (ψ T)) = 0
    rw [hφres]
    exact curvePointResidue_eq hresV (by simpa using hψM T hT)
  · intro d c hdc
    show residue (φV (ψ d)) = c
    rw [hφres]
    apply curvePointResidue_eq hresV
    have hmem := hψM _ hdc
    rw [map_sub] at hmem
    exact hmem

end Desingularization.FunctorialResolution.FormalTubes.ArcLifting
