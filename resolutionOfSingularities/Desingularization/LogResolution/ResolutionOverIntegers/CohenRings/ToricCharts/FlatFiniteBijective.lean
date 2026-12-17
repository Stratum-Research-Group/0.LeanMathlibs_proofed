import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricRecognition
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Flat.EquationalCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace FrobeniusTwist
open IsLocalRing

variable {p : ℕ} [Fact p.Prime]

theorem mem_jacobson_bot_of_apply_mem_maximalIdeal {M D : Type*} [CommRing M] [CommRing D] [IsLocalRing D] (ρ : M →+* D) (lf : D →+* M)
    (hfr : ∀ x : M, x ^ p = lf (ρ x)) {x : M} (hx : ρ x ∈ maximalIdeal D) :
    x ∈ Ideal.jacobson (⊥ : Ideal M) := by
  rw [Ideal.mem_jacobson_bot]
  intro y
  have h1 : IsUnit (ρ (x * y + 1)) := by
    rw [map_add, map_mul, map_one]
    by_contra hn
    have hm : ρ x * ρ y + 1 ∈ maximalIdeal D := (mem_maximalIdeal _).mpr hn
    have h2 : ρ x * ρ y ∈ maximalIdeal D := Ideal.mul_mem_right _ _ hx
    have h3 := (maximalIdeal D).sub_mem hm h2
    rw [add_sub_cancel_left] at h3
    exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  have h3 : IsUnit ((x * y + 1) ^ p) := by rw [hfr]; exact h1.map lf
  exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp h3

theorem surjective_of_finite_of_span_mod_maximalIdeal {M D : Type*} [CommRing M] [CommRing D] [IsLocalRing D] (ρ : M →+* D) (lf : D →+* M)
    (hfr : ∀ x : M, x ^ p = lf (ρ x)) (hfin : ρ.Finite) (J : Ideal M)
    (hJ : ∀ x ∈ J, ρ x ∈ maximalIdeal D) (hm : maximalIdeal D ≤ J.map ρ)
    (hspan : ∀ d : D, ∃ x, d - ρ x ∈ maximalIdeal D) : Function.Surjective ρ := by
  let _ := ρ.toAlgebra
  have hfg : (⊤ : Submodule M D).FG := hfin.1
  have hsm : ∀ d ∈ J.map ρ, d ∈ J • (⊤ : Submodule M D) := by
    intro d hd
    have key : ∀ e : D, e * d ∈ J • (⊤ : Submodule M D) := by
      refine Submodule.span_induction (p := fun d _ => ∀ e : D, e * d ∈ J • (⊤ : Submodule M D)) ?_ ?_ ?_ ?_ hd
      · rintro _ ⟨j, hj, rfl⟩ e
        have : e * ρ j = j • e := by rw [Algebra.smul_def, mul_comm]; rfl
        rw [this]
        exact Submodule.smul_mem_smul hj Submodule.mem_top
      · intro e; rw [mul_zero]; exact zero_mem _
      · intro a b _ _ ha hb e; rw [mul_add]; exact add_mem (ha e) (hb e)
      · intro c a _ ha e
        rw [smul_eq_mul, ← mul_assoc]; exact ha (e * c)
    simpa using key 1
  have hle : (⊤ : Submodule M D) ≤ Submodule.span M {1} ⊔ J • ⊤ := by
    intro d _
    obtain ⟨x, hx⟩ := hspan d
    have e : d = x • (1 : D) + (d - ρ x) := by
      rw [Algebra.smul_def, mul_one]; simp only [RingHom.algebraMap_toAlgebra]; ring
    rw [e]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) (hsm _ (hm hx))
  have hjac : J ≤ Ideal.jacobson ⊥ := fun x hx => mem_jacobson_bot_of_apply_mem_maximalIdeal ρ lf hfr (hJ x hx)
  have htop := Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac hle
  intro d
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (htop Submodule.mem_top)
  refine ⟨x, ?_⟩
  rw [Algebra.smul_def, mul_one] at hx
  exact hx

theorem injective_of_flat_of_surjective {A M D : Type*} [CommRing A] [CommRing M] [CommRing D] [IsLocalRing D] [Algebra A D]
    [Module.Flat A D] (ρ : M →+* D) (lf : D →+* M) (rg : A →+* M)
    (hfr : ∀ x : M, x ^ p = lf (ρ x)) (hrg : ∀ a, ρ (rg a) = algebraMap A D a)
    (hsurj : Function.Surjective ρ) (hK : (RingHom.ker ρ).FG) (P : Ideal A)
    (hP : ∀ a ∈ P, algebraMap A D a ∈ maximalIdeal D)
    (hbar : ∀ x, ρ x ∈ maximalIdeal D → x ∈ P.map rg) : Function.Injective ρ := by
  set K := RingHom.ker ρ
  have hJ : P.map rg ≤ Ideal.comap ρ (maximalIdeal D) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, hrg]
    exact hP a ha
  have hjac : P.map rg ≤ Ideal.jacobson ⊥ := fun x hx => mem_jacobson_bot_of_apply_mem_maximalIdeal ρ lf hfr (hJ hx)
  have hle : K ≤ P.map rg • K := by
    intro x hx
    have hx0 : ρ x = 0 := hx
    have hxJ : x ∈ P.map rg := hbar x (by rw [hx0]; exact zero_mem _)
    rw [Ideal.map, Submodule.mem_span_set'] at hxJ
    obtain ⟨n, f, g, hfg⟩ := hxJ
    choose a ha hga using fun i => (g i).2
    have hrel : ∑ i, a i • ρ (f i) = 0 := by
      rw [← hx0, ← hfg, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, map_mul, ← hga i, hrg, Algebra.smul_def, mul_comm]
    obtain ⟨κ, b, y, hy, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := D) hrel
    choose m hm using fun j => hsurj (y j)
    set k : Fin n → M := fun i => f i - ∑ j, rg (b i j) * m j with hk
    have hkK : ∀ i, k i ∈ K := by
      intro i
      show ρ (k i) = 0
      simp only [hk, map_sub, map_sum, map_mul, hrg, hm]
      have hyi : ρ (f i) = ∑ j, b i j • y j := hy i
      rw [hyi, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]
    have hxk : x = ∑ i, rg (a i) * k i := by
      have e1 : ∑ i, rg (a i) * k i = ∑ i, f i * rg (a i) - ∑ j, rg (∑ i, a i * b i j) * m j := by
        simp only [hk, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, map_sum, Finset.sum_mul, map_mul]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [e1]
      simp only [hb, map_zero, zero_mul, Finset.sum_const_zero, sub_zero]
      rw [← hfg]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, ← hga i]
    rw [hxk, Ideal.smul_eq_mul]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.mem_map_of_mem rg (ha i)) (hkK i)
  have hK0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (P.map rg) K hK hle hjac
  exact (RingHom.injective_iff_ker_eq_bot ρ).mpr hK0

theorem mem_map_of_apply_mem_maximalIdeal {A M D ι : Type*} [Fintype ι] [CommRing A] [CommRing M] [CommRing D] [IsLocalRing D]
    [Algebra A D] (ρ : M →+* D) (lf : D →+* M) (rg : A →+* M)
    (h1 : ∀ d, ρ (lf d) = d ^ p) (hrg : ∀ a, ρ (rg a) = algebraMap A D a)
    (h4 : ∀ a, lf (algebraMap A D a) = rg (a ^ p)) (P : Ideal A)
    (hP : ∀ a ∈ P, algebraMap A D a ∈ maximalIdeal D) (hm : maximalIdeal D ≤ P.map (algebraMap A D))
    (e : ι → A) (hgen : ∀ x : M, ∃ d : ι → D, x - ∑ i, lf (d i) * rg (e i) ∈ P.map rg)
    (hind : ∀ d : ι → D, ∑ i, d i ^ p * algebraMap A D (e i) ∈ maximalIdeal D → ∀ i, d i ∈ maximalIdeal D) :
    ∀ x, ρ x ∈ maximalIdeal D → x ∈ P.map rg := by
  have hJ : P.map rg ≤ Ideal.comap ρ (maximalIdeal D) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, hrg]
    exact hP a ha
  have hlf : ∀ d ∈ maximalIdeal D, lf d ∈ P.map rg := by
    have : (P.map (algebraMap A D)).map lf ≤ P.map rg := by
      rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, RingHom.comp_apply, h4, map_pow]
      exact Ideal.pow_mem_of_mem _ (Ideal.mem_map_of_mem rg ha) p (Fact.out : p.Prime).pos
    exact fun d hd => this (Ideal.mem_map_of_mem lf (hm hd))
  intro x hx
  obtain ⟨d, hd⟩ := hgen x
  have hy : ρ (∑ i, lf (d i) * rg (e i)) ∈ maximalIdeal D := by
    have := (maximalIdeal D).sub_mem hx (hJ hd)
    rwa [← map_sub, sub_sub_cancel] at this
  have hy' : ∑ i, d i ^ p * algebraMap A D (e i) ∈ maximalIdeal D := by
    simpa only [map_sum, map_mul, h1, hrg] using hy
  have hmem : ∑ i, lf (d i) * rg (e i) ∈ P.map rg :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hlf _ (hind d hy' i))
  have := (P.map rg).add_mem hd hmem
  rwa [sub_add_cancel] at this

theorem bijective_of_flat_of_finite {A M D ι : Type*} [Fintype ι] [CommRing A] [CommRing M] [CommRing D] [IsLocalRing D]
    [Algebra A D] [Module.Flat A D] [IsNoetherianRing M] (ρ : M →+* D) (lf : D →+* M) (rg : A →+* M)
    (h1 : ∀ d, ρ (lf d) = d ^ p) (hrg : ∀ a, ρ (rg a) = algebraMap A D a)
    (hfr : ∀ x : M, x ^ p = lf (ρ x)) (h4 : ∀ a, lf (algebraMap A D a) = rg (a ^ p))
    (hfin : ρ.Finite) (P : Ideal A)
    (hP : ∀ a ∈ P, algebraMap A D a ∈ maximalIdeal D) (hm : maximalIdeal D ≤ P.map (algebraMap A D))
    (e : ι → A) (hgen : ∀ x : M, ∃ d : ι → D, x - ∑ i, lf (d i) * rg (e i) ∈ P.map rg)
    (hind : ∀ d : ι → D, ∑ i, d i ^ p * algebraMap A D (e i) ∈ maximalIdeal D → ∀ i, d i ∈ maximalIdeal D)
    (hsp : ∀ d : D, ∃ c : ι → D, d - ∑ i, c i ^ p * algebraMap A D (e i) ∈ maximalIdeal D) :
    Function.Bijective ρ := by
  have hJ : P.map rg ≤ Ideal.comap ρ (maximalIdeal D) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, hrg]
    exact hP a ha
  have hsurj : Function.Surjective ρ := by
    refine surjective_of_finite_of_span_mod_maximalIdeal ρ lf hfr hfin (P.map rg) (fun x hx => hJ hx) ?_ ?_
    · rw [Ideal.map_map]
      have : ρ.comp rg = algebraMap A D := RingHom.ext hrg
      rw [this]
      exact hm
    · intro d
      obtain ⟨c, hc⟩ := hsp d
      refine ⟨∑ i, lf (c i) * rg (e i), ?_⟩
      simpa only [map_sum, map_mul, h1, hrg] using hc
  exact ⟨injective_of_flat_of_surjective ρ lf rg hfr hrg hsurj (IsNoetherian.noetherian _) P hP
    (mem_map_of_apply_mem_maximalIdeal ρ lf rg h1 hrg h4 P hP hm e hgen hind), hsurj⟩

end FrobeniusTwist
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
