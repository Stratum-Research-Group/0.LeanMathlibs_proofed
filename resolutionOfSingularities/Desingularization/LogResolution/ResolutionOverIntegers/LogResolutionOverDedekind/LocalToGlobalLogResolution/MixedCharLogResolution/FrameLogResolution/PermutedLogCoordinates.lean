import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonnegOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

def precomp {r N : ℕ} (σ : Fin N ≃ Fin r) : (Fin r → ℤ) →+ (Fin N → ℤ) where
  toFun b := fun i => b (σ i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem precomp_apply {r N : ℕ} (σ : Fin N ≃ Fin r) (b : Fin r → ℤ) (i : Fin N) :
    precomp σ b i = b (σ i) := rfl

theorem precomp_injective {r N : ℕ} (σ : Fin N ≃ Fin r) {b b' : Fin r → ℤ}
    (h : precomp σ b = precomp σ b') : b = b' := by
  funext j
  have hj := congrFun h (σ.symm j)
  simpa [precomp_apply] using hj

theorem mem_map_precomp {r N : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (σ : Fin N ≃ Fin r) (a : Fin N → ℤ) :
    a ∈ Q.map (precomp σ) ↔ (fun j => a (σ.symm j)) ∈ Q := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    have e : (fun j => precomp σ b (σ.symm j)) = b := by
      funext j
      simp [precomp_apply]
    rw [e]
    exact hb
  · intro h
    exact ⟨_, h, by funext i; simp [precomp_apply]⟩

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem prod_pow_precomp {r N : ℕ} (e : Fin r → Kˣ) (σ : Fin N ≃ Fin r) (b : Fin r → ℤ) :
    (∏ i, e (σ i) ^ (precomp σ b) i : Kˣ) = ∏ j, e j ^ b j :=
  Equiv.prod_comp σ (fun j => e j ^ b j)

theorem setOf_prod_pow_map_precomp {r N : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (σ : Fin N ≃ Fin r) :
    {f : K | ∃ a ∈ Q.map (precomp σ), a ≠ 0 ∧ f = ((∏ i, e (σ i) ^ a i : Kˣ) : K)} =
      {f : K | ∃ a ∈ Q, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} := by
  ext f
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hne, rfl⟩
    refine ⟨b, hb, fun h => hne (by rw [h, map_zero]), by rw [prod_pow_precomp]⟩
  · rintro ⟨b, hb, hne, rfl⟩
    refine ⟨precomp σ b, ⟨b, hb, rfl⟩,
      fun h => hne (precomp_injective σ (by rw [h, map_zero])), by rw [prod_pow_precomp]⟩

noncomputable def logCoordinatesPerm {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {N : ℕ} (σ : Fin N ≃ Fin C.r) :
    LogCoordinates R πR where
  r := N
  c := C.c
  e := fun i => C.e (σ i)
  Q := C.Q.map (precomp σ)
  y := C.y
  fg := C.fg.map _
  sat := by
    intro a n hn h
    rw [mem_map_precomp] at h ⊢
    exact C.sat _ n hn h
  gen := by
    rw [eq_top_iff]
    intro a _
    have h1 : (fun j => a (σ.symm j)) ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by
      rw [C.gen]; trivial
    have h2 := AddSubgroup.mem_map_of_mem (precomp σ) h1
    rw [AddMonoidHom.map_closure] at h2
    have e : precomp σ (fun j => a (σ.symm j)) = a := by
      funext i
      simp [precomp_apply]
    rw [e] at h2
    rw [AddSubmonoid.coe_map]
    exact h2
  mem := by
    rintro _ ⟨b, hb, rfl⟩
    rw [prod_pow_precomp]
    exact C.mem b hb
  yR := C.yR
  maxl := by rw [C.maxl, setOf_prod_pow_map_precomp]
  dimq := by
    rw [← C.dimq]
    have hs : nonUnitMonomialIdeal R (fun i => C.e (σ i)) (C.Q.map (precomp σ)) = nonUnitMonomialIdeal R C.e C.Q := by
      unfold nonUnitMonomialIdeal
      congr 1
      ext x
      exact Set.ext_iff.1 (setOf_prod_pow_map_precomp C.e C.Q σ) (x : K)
    rw [hs]
  dim := by
    have hN : N = C.r := by simpa using Fintype.card_congr σ
    rw [C.dim, hN]
  mono := by
    intro m hm h0 hrad
    obtain ⟨a, ha, u, hu, rfl⟩ := C.mono m hm h0 hrad
    exact ⟨precomp σ a, ⟨a, ha, rfl⟩, u, hu, by rw [prod_pow_precomp]⟩
  inj := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ u hu h
    rw [prod_pow_precomp, prod_pow_precomp] at h
    rw [C.inj a ha b hb u hu h]
  bdry := by
    obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
    refine ⟨precomp σ a₀, ⟨a₀, ha₀, rfl⟩, ?_, by rw [prod_pow_precomp]; exact hrad⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := hord a ha
    exact ⟨n, ⟨_, hn, by rw [map_sub, map_nsmul]⟩⟩

theorem logCoordinatesPerm_chartUnits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {N : ℕ} (σ : Fin N ≃ Fin C.r)
    (i : Fin N) : (logCoordinatesPerm C σ).e i = C.e (σ i) := rfl

theorem logCoordinatesPerm_monoidRank {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {N : ℕ} (σ : Fin N ≃ Fin C.r) :
    (logCoordinatesPerm C σ).r = N := rfl

theorem mem_logCoordinatesPerm_monoid_iff {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) {N : ℕ}
    (σ : Fin N ≃ Fin C.r) (a : Fin N → ℤ) : a ∈ (logCoordinatesPerm C σ).Q ↔ ∀ i, 0 ≤ a i := by
  show a ∈ C.Q.map (precomp σ) ↔ _
  rw [mem_map_precomp, hS]
  constructor
  · intro h i
    simpa using h (σ i)
  · intro h j
    exact h _

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
