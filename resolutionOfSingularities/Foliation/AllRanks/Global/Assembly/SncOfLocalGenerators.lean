import Mathlib
import ResolutionCharZero.Coordinates.ChartRing
import ResolutionCharZero.Coordinates.ChartGeom
import ResolutionCharZero.Coordinates.EtaleCoords
import Foliation.Statement.AnyRankReduction
import Foliation.Curves.GaloisCharts.GoodDerivationFlatEtale

open AlgebraicGeometry CategoryTheory Opposite

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem derivation_mem_of_mem_sq_comap {A T : Type*} [CommRing A] [CommRing T] (r : A →+* T) (D : Derivation ℤ T T)
    (p : Ideal A) (P : Ideal T) (hpP : p ≤ P.comap r) {a : A} (ha : a ∈ p ^ 2) : D (r a) ∈ P := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on (C := fun a => D (r a) ∈ P) ha ?_ ?_
  · intro x hx y hy
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact P.add_mem (P.mul_mem_right _ (hpP hx)) (P.mul_mem_right _ (hpP hy))
  · intro x y hx hy
    rw [map_add, map_add]
    exact P.add_mem hx hy

theorem isSncAt_of_dual_derivation {A T : Type*} [CommRing A] [CommRing T] (r : A →+* T) (D : Derivation ℤ T T)
    (p : Ideal A) (P : Ideal T) [hP : P.IsPrime] (hpP : P.comap r = p) {n : ℕ} (s c : Fin n → A)
    (hc : ∀ i, s i ∉ p → c i = 0) (hsum : ∑ i, c i * s i ∈ p ^ 2) (j : Fin n) (hj : s j ∈ p)
    (v w y : T) (hv : r (s j) = v * y) (hw : y = w * r (s j)) (hy : D y = 1)
    (hother : ∀ i, i ≠ j → s i ∈ p → D (r (s i)) ∈ P) : c j ∈ p := by
  have hrj : r (s j) ∈ P := by rw [← hpP] at hj; exact hj
  have hyP : y ∈ P := by rw [hw]; exact P.mul_mem_left w hrj
  have h0 : y * (1 - w * v) = 0 := by linear_combination hw + w * hv
  have h1 := congrArg D h0
  rw [Derivation.leibniz, map_zero, hy, smul_eq_mul, smul_eq_mul, mul_one] at h1
  have h2 : 1 - w * v ∈ P := by
    rw [show 1 - w * v = -(y * D (1 - w * v)) by linear_combination h1]
    exact P.neg_mem (P.mul_mem_right _ hyP)
  have hvP : v ∉ P := by
    intro hv'
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have := P.add_mem h2 (P.mul_mem_left w hv')
    rwa [sub_add_cancel] at this
  have hS := derivation_mem_of_mem_sq_comap r D p P hpP.ge hsum
  rw [map_sum, map_sum] at hS
  simp only [map_mul, Derivation.leibniz, smul_eq_mul] at hS
  have hrest : ∑ i ∈ Finset.univ.erase j, (r (c i) * D (r (s i)) + r (s i) * D (r (c i))) ∈ P := by
    refine Ideal.sum_mem _ fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases hsi : s i ∈ p
    · have hri : r (s i) ∈ P := by rw [← hpP] at hsi; exact hsi
      exact P.add_mem (P.mul_mem_left _ (hother i hij hsi)) (P.mul_mem_right _ hri)
    · rw [hc i hsi]
      simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hS
  have hjt : r (c j) * D (r (s j)) + r (s j) * D (r (c j)) ∈ P := by
    have := P.sub_mem hS hrest
    rwa [add_sub_cancel_right] at this
  have hjt' : r (c j) * D (r (s j)) ∈ P := by
    have := P.sub_mem hjt (P.mul_mem_right (D (r (c j))) hrj)
    rwa [add_sub_cancel_right] at this
  rw [hv, Derivation.leibniz, hy, smul_eq_mul, smul_eq_mul, mul_one] at hjt'
  have hcv : r (c j) * v ∈ P := by
    have := P.sub_mem hjt' (P.mul_mem_left (r (c j)) (P.mul_mem_right (D v) hyP))
    rwa [mul_add, add_sub_cancel_right] at this
  rcases hP.mem_or_mem hcv with h | h
  · rw [← hpP]; exact h
  · exact absurd h hvP

section Geo
variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem primeIdealOf_fromSpec {V : X.Opens} (hV : IsAffineOpen V) (y : PrimeSpectrum Γ(X, V))
    (hy : hV.fromSpec y ∈ V) : hV.primeIdealOf ⟨hV.fromSpec y, hy⟩ = y := by
  apply hV.fromSpec.isOpenEmbedding.injective
  rw [hV.fromSpec_primeIdealOf]

theorem isSncAt_sections_of_sncPosition (q : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData)
    (hE : ∀ x : X, Hironaka.IsSNCPositionAt q E x) (V : X.Opens) (hV : IsAffineOpen V)
    (s : Fin E.length → Γ(X, V)) (hs : ∀ l, (E.get l).ideal ⟨V, hV⟩ = Ideal.span {s l})
    (p : Ideal Γ(X, V)) [hp : p.IsPrime] : Statement.IsSncAt s p := by
  intro c hc hsum j
  by_cases hj : s j ∈ p
  swap
  · rw [hc j hj]; exact p.zero_mem
  have hs' : ∀ (i : ℕ) (hi : i < E.length), (E[i]'hi).ideal ⟨V, hV⟩ = Ideal.span {s ⟨i, hi⟩} := by
    intro i hi
    have := hs ⟨i, hi⟩
    simpa using this
  let y : Spec Γ(X, V) := (⟨p, hp⟩ : PrimeSpectrum Γ(X, V))
  have hxV : hV.fromSpec y ∈ V := by
    have hr := hV.range_fromSpec
    have hm : hV.fromSpec y ∈ Set.range hV.fromSpec := ⟨y, rfl⟩
    rw [hr] at hm
    exact hm
  let x := hV.fromSpec y
  have hpx : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal = p := by
    rw [primeIdealOf_fromSpec hV y hxV]
  obtain ⟨U, hxU, m, c0, a, hinj, hnone, hsome⟩ := hE x
  obtain ⟨W, hWa, hxW, hWUV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ U ⊓ V from ⟨hxU, hxV⟩)
  have hWa : IsAffineOpen W := hWa
  have hWU : W ≤ U := hWUV.trans inf_le_left
  haveI : IsAffine (Scheme.Opens.toScheme W) := hWa
  have hWV : W ≤ V := hWUV.trans inf_le_right
  let r : Γ(X, V) →+* Γ(X, W) := (X.presheaf.map (homOfLE hWV).op).hom
  let P := (hWa.primeIdealOf ⟨x, hxW⟩).asIdeal
  have hPr : P.comap r = p := by
    have h1 := congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 X) (x := x) V hV W hWa hWV hxW)
    rw [← hpx]
    exact h1
  let c' := c0.restrict hWU
  letI : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := c'.algebra
  haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := c'.algebra_formallyEtale hWa
  have hder : ∀ t : Fin m, ∃ Dt : Derivation ℤ Γ(X, W) Γ(X, W),
      ∀ t' : Fin m, Dt (c'.coord t') = if t' = t then 1 else 0 := by
    intro t
    classical
    obtain ⟨Dt, hDt⟩ := Curves.GaloisCharts.derivation_extend_of_formallyEtale (R := ℤ) (S := MvPolynomial (ULift.{u} (Fin m)) k)
      (T := Γ(X, W)) (M := Γ(X, W))
      ((Algebra.linearMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W)).compDer
        ((MvPolynomial.pderiv (ULift.up t)).restrictScalars ℤ))
    refine ⟨Dt, fun t' => ?_⟩
    rw [← Hironaka.EtaleChart.chartRingHom_X c' t']
    change Dt (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) (MvPolynomial.X (ULift.up t'))) = _
    rw [hDt]
    change algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W)
      (MvPolynomial.pderiv (ULift.up t) (MvPolynomial.X (ULift.up t'))) = _
    rw [MvPolynomial.pderiv_X]
    by_cases h : t' = t
    · subst h; simp
    · have h' : (ULift.up t' : ULift.{u} (Fin m)) ≠ ULift.up t := fun e => h (congrArg ULift.down e)
      simp [h', h]
  have hloc : ∀ i : Fin E.length, s i ∈ p → ∃ t : Fin m, a i.1 = some t ∧ ∃ v w : Γ(X, W),
      r (s i) = v * c'.coord t ∧ c'.coord t = w * r (s i) := by
    intro i hi
    have hri : r (s i) ∈ P := by rw [← hPr] at hi; exact hi
    have hIW : (E[i.1]'i.2).ideal ⟨W, hWa⟩ = Ideal.span {r (s i)} := by
      rw [← Scheme.IdealSheafData.map_ideal (E[i.1]'i.2) (U := ⟨W, hWa⟩) (V := ⟨V, hV⟩) hWV, hs' i.1 i.2,
        Ideal.map_span, Set.image_singleton]
      rfl
    rcases ha : a i.1 with _ | t
    · exfalso
      have h1 := Hironaka.restrictIdeal_eq_top_of_le (E[i.1]'i.2) hWU (hnone i.1 i.2 ha)
      have e : (⊤ : (Scheme.Opens.toScheme W).Opens) ≤ (Scheme.Opens.ι W) ⁻¹ᵁ W := fun z _ => z.2
      have h2 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE (E[i.1]'i.2) (Scheme.Opens.ι W) ⟨W, hWa⟩
        ⟨⊤, isAffineOpen_top _⟩ e
      change (E[i.1]'i.2).comap (Scheme.Opens.ι W) = ⊤ at h1
      have hf : (Scheme.Opens.ι W).appLE W ⊤ e = (Scheme.Opens.topIso W).inv := by
        simp
        exact Scheme.presheaf_map_eq_of_parallel X _ _
      rw [h1, hIW, Ideal.map_span, Set.image_singleton, hf] at h2
      simp only [Scheme.IdealSheafData.ideal_top] at h2
      have hu : IsUnit ((Scheme.Opens.topIso W).inv.hom (r (s i))) := Ideal.span_singleton_eq_top.mp h2.symm
      have hu' : IsUnit (r (s i)) := by
        have := (Scheme.Opens.topIso W).hom.hom.isUnit_map hu
        rwa [Iso.inv_hom_id_apply] at this
      exact (hWa.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hri hu')
    · refine ⟨t, rfl, ?_⟩
      have h1 := Hironaka.restrictIdeal_coordIdeal_of_le hWU c0 (E[i.1]'i.2) {t} (hsome i.1 i.2 t ha)
      have h2 := Hironaka.EtaleChart.ideal_eq_span_coord c' hWa (E[i.1]'i.2) {t} h1
      rw [Finset.coe_singleton, Set.image_singleton, hIW] at h2
      have hA : r (s i) ∈ Ideal.span {c'.coord t} := h2 ▸ Ideal.subset_span rfl
      have hB : c'.coord t ∈ Ideal.span {r (s i)} := h2.symm ▸ Ideal.subset_span rfl
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hA
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hB
      exact ⟨v, w, hv.symm, hw.symm⟩
  obtain ⟨t, ha, v, w, hv, hw⟩ := hloc j hj
  obtain ⟨Dt, hDt⟩ := hder t
  haveI : P.IsPrime := (hWa.primeIdealOf ⟨x, hxW⟩).isPrime
  refine isSncAt_of_dual_derivation r Dt p P hPr s c hc hsum j hj v w (c'.coord t) hv hw (by rw [hDt, if_pos rfl]) ?_
  intro i hij hi
  obtain ⟨ti, hai, vi, wi, hvi, hwi⟩ := hloc i hi
  have hri : r (s i) ∈ P := by rw [← hPr] at hi; exact hi
  have hti : ti ≠ t := fun h => hij (Fin.ext (hinj i.1 i.2 j.1 j.2 t (h ▸ hai) ha))
  rw [hvi, Derivation.leibniz, hDt, if_neg hti, smul_zero, zero_add, smul_eq_mul]
  have hc' : c'.coord ti ∈ P := by rw [hwi]; exact P.mul_mem_left wi hri
  exact P.mul_mem_right _ hc'

end Geo

end Foliation.AllRanks.Global.Assembly
