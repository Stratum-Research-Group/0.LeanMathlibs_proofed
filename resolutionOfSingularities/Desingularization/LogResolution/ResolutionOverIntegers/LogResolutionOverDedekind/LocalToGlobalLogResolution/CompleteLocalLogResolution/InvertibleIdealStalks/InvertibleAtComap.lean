import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem exists_mem_mul_mem_of_map_le {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) (hM : IsLocalization M S) (A B : Ideal R)
    (hA : Submodule.FG A)
    (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B) :
    ∃ u : R, u ∈ M ∧ ∀ a ∈ A, u * a ∈ B := by
  classical
  have := hM
  obtain ⟨G, hG⟩ := hA
  have key : ∀ a : R, ∃ u : R, u ∈ M ∧ (a ∈ A → u * a ∈ B) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
        hAB (Ideal.mem_map_of_mem _ ha)
      rw [IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)] at h1
      obtain ⟨⟨b, s⟩, hEq⟩ := h1
      rw [← map_mul] at hEq
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp hEq
      refine ⟨(c : R) * (s : R), M.mul_mem c.2 s.2, fun _ => ?_⟩
      have hcalc : (c : R) * (s : R) * a = (c : R) * (b : R) := by linear_combination hc
      rw [hcalc]
      exact Ideal.mul_mem_left B _ b.2
    · exact ⟨1, M.one_mem, fun hmem => absurd hmem ha⟩
  choose u huM huB using key
  refine ⟨∏ g ∈ G, u g, (Submonoid.prod_mem M fun g _ => huM g), ?_⟩
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
      have hzG : z ∈ G := Finset.mem_coe.mp hz
      have hzA : z ∈ A := by rw [← hG]; exact Submodule.subset_span hz
      rw [← Finset.mul_prod_erase G u hzG]
      have hre : u z * (∏ g ∈ G.erase z, u g) * z
          = (∏ g ∈ G.erase z, u g) * (u z * z) := by ring
      rw [hre]
      exact Ideal.mul_mem_left B _ (huB z hzA)
  | zero => rw [mul_zero]; exact B.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left B c hy

theorem isInvertibleAt_of_eq_span_nonZeroDivisor {X : Scheme.{u}} (a : X.IdealSheafData) (U : X.affineOpens) (f : Γ(X, U.1))
    (hf : f ∈ nonZeroDivisors Γ(X, U.1)) (hU : a.ideal U = Ideal.span {f}) (x : X) (hx : x ∈ U.1) :
    IsInvertibleAt a x := by
  refine ⟨(X.presheaf.germ U.1 x hx).hom f, ?_, ?_⟩
  · letI : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hx).hom.toAlgebra
    haveI := U.2.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.nonZeroDivisors_le_comap (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) hf
  · rw [stalkIdeal_eq_map_germ a x U hx, hU, Ideal.map_span, Set.image_singleton]

theorem exists_affine_span_nonZeroDivisor_of_isInvertibleAt {X : Scheme.{u}} [IsLocallyNoetherian X] (a : X.IdealSheafData) (x : X)
    (h : IsInvertibleAt a x) : ∃ (U : X.affineOpens) (f : Γ(X, U.1)), x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧
      a.ideal U = Ideal.span {f} := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have hU' : U ∈ X.affineOpens := hU
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU'⟩
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  set M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl with hMdef
  set I := a.ideal ⟨U, hU'⟩ with hIdef
  obtain ⟨f0, hf0, hI⟩ := h
  have hIx : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) I = Ideal.span {f0} := by
    rw [← hI]; exact (stalkIdeal_eq_map_germ a x ⟨U, hU'⟩ hxU).symm
  have hf0m : f0 ∈ Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) I :=
    hIx ▸ Ideal.mem_span_singleton_self f0
  rw [IsLocalization.mem_map_algebraMap_iff M] at hf0m
  obtain ⟨⟨⟨g, hgI⟩, s⟩, hgs⟩ := hf0m
  simp only at hgs
  have hsu : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x) (s : Γ(X, U))) :=
    IsLocalization.map_units _ s
  have hgx : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) I =
      Ideal.span {algebraMap Γ(X, U) (X.presheaf.stalk x) g} := by
    rw [hIx, ← hgs, Ideal.span_singleton_mul_right_unit hsu]
  have hgnz : algebraMap Γ(X, U) (X.presheaf.stalk x) g ∈ nonZeroDivisors (X.presheaf.stalk x) := by
    rw [← hgs]; exact mul_mem hf0 hsu.mem_nonZeroDivisors
  obtain ⟨t, htM, ht⟩ := exists_mem_mul_mem_of_map_le M hloc I (Ideal.span {g})
    (IsNoetherian.noetherian _) (le_of_eq (by rw [hgx, Ideal.map_span, Set.image_singleton]))
  let A : Ideal Γ(X, U) := LinearMap.ker (LinearMap.mulLeft Γ(X, U) g)
  have hA : ∀ y, y ∈ A ↔ g * y = 0 := fun y => by simp [A]
  obtain ⟨t', ht'M, ht'⟩ := exists_mem_mul_mem_of_map_le M hloc A ⊥ (IsNoetherian.noetherian _) (by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, Ideal.map_bot, Ideal.mem_bot]
    have h0 : algebraMap Γ(X, U) (X.presheaf.stalk x) g * algebraMap Γ(X, U) (X.presheaf.stalk x) y = 0 := by
      rw [← map_mul, (hA y).1 hy, map_zero]
    exact (mem_nonZeroDivisors_iff_left.1 hgnz) _ h0)
  set r := t * t' with hr
  have hrM : r ∈ M := M.mul_mem htM ht'M
  have hxr : x ∈ X.basicOpen r := by
    rw [X.mem_basicOpen r x hxU]
    exact IsLocalization.map_units (X.presheaf.stalk x) (⟨r, hrM⟩ : M)
  haveI hlocr := hU.isLocalization_basicOpen r
  refine ⟨X.affineBasicOpen (U := ⟨U, hU'⟩) r, algebraMap Γ(X, U) Γ(X, X.basicOpen r) g, hxr, ?_, ?_⟩
  · show algebraMap Γ(X, U) Γ(X, X.basicOpen r) g ∈ nonZeroDivisors Γ(X, X.basicOpen r)
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (Submonoid.powers r) y
    simp only at hcd
    have h1 : algebraMap Γ(X, U) Γ(X, X.basicOpen r) (c * g) = 0 := by
      rw [map_mul, ← hcd, mul_right_comm, hy, zero_mul]
    obtain ⟨m, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers r) Γ(X, X.basicOpen r) (c * g)).1 h1
    have h2 : (m : Γ(X, U)) * c ∈ A := (hA _).2 (by linear_combination hm)
    have h3 : t' * ((m : Γ(X, U)) * c) = 0 := by simpa using ht' _ h2
    have h4 : algebraMap Γ(X, U) Γ(X, X.basicOpen r) c = 0 := by
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers r)]
      refine ⟨⟨r * m, (Submonoid.powers r).mul_mem (Submonoid.mem_powers r) m.2⟩, ?_⟩
      show r * (m : Γ(X, U)) * c = 0
      have key : ∀ z : Γ(X, U), r * z * c = t * (t' * (z * c)) := fun z => by rw [hr]; ring
      rw [key, h3, mul_zero]
    rw [h4] at hcd
    exact (IsLocalization.map_units Γ(X, X.basicOpen r) d).mul_left_eq_zero.1 hcd
  · have e1 := a.map_ideal_basicOpen ⟨U, hU'⟩ r
    change Ideal.map (algebraMap Γ(X, U) Γ(X, X.basicOpen r)) I = _ at e1
    rw [← e1]
    show Ideal.map (algebraMap Γ(X, U) Γ(X, X.basicOpen r)) I =
      (Ideal.span {algebraMap Γ(X, U) Γ(X, X.basicOpen r) g} : Ideal Γ(X, X.basicOpen r))
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro i hi
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (ht i hi)
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      have hru : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen r) r) :=
        IsLocalization.map_units Γ(X, X.basicOpen r) (⟨r, Submonoid.mem_powers r⟩ : Submonoid.powers r)
      have htu : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen r) t) := by
        rw [hr, map_mul] at hru; exact isUnit_of_mul_isUnit_left hru
      obtain ⟨v, hv⟩ := htu
      refine ⟨↑v⁻¹ * algebraMap Γ(X, U) Γ(X, X.basicOpen r) c, ?_⟩
      rw [mul_assoc, ← map_mul, hc, map_mul, ← hv, ← mul_assoc, Units.inv_mul, one_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hgI

theorem isInvertibleAt_comap_iff {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j] (a : Y.IdealSheafData) (v : V) :
    IsInvertibleAt (a.comap j) v ↔ IsInvertibleAt a (j.base v) :=
  (isSncAt_iff_of_isIso_stalkMap V Y j v inferInstance).2 a

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback
