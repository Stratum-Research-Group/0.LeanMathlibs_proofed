import Desingularization.WeakFactorization.ToricRealization.CombinatorialGenerators
import Desingularization.SemistableReduction.LogChartAlgebra.FacetFunctionals
import Desingularization.CommutativeAlgebra.FarkasWeyl
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.ToricRealization
open Desingularization.WeakFactorization Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution

def weightedPairing {r m : ℕ} (φ : Fin m → ((Fin r → ℤ) →+ ℤ)) (v : Fin m → ℚ) (a : Fin r → ℤ) : ℚ :=
  ∑ i, v i * (φ i a : ℚ)

theorem farkas {ι : Type} [Fintype ι] {r : ℕ} (ψ : ι → (Fin r → ℚ) →ₗ[ℚ] ℚ)
    (u : (Fin r → ℚ) →ₗ[ℚ] ℚ) (h : ∀ x, (∀ i, 0 ≤ ψ i x) → 0 ≤ u x) :
    ∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ u = ∑ i, c i • ψ i := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨c, hc0, hc⟩ := Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma r
    (Fintype.card ι) (fun j => ψ (e.symm j)) u
    (fun x hx => h x (fun i => by simpa using hx (e i)))
  refine ⟨fun i => c (e i), fun i => hc0 _, ?_⟩
  rw [hc, ← e.sum_comp]
  simp only [Equiv.symm_apply_apply]

theorem exists_common_denominator {α : Type} (s : Finset α) (f : α → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, ∃ z : ℕ, (n : ℚ) * f x = z := by
  classical
  refine ⟨∏ x ∈ s, (f x).den, Finset.prod_pos (fun x _ => Rat.den_pos (f x)), fun x hx => ?_⟩
  obtain ⟨k, hk⟩ : (f x).den ∣ ∏ y ∈ s, (f y).den := Finset.dvd_prod_of_mem (fun y => (f y).den) hx
  refine ⟨(f x).num.toNat * k, ?_⟩
  have h1 : (((f x).num.toNat : ℕ) : ℚ) = ((f x).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hf x))
  rw [hk, Nat.cast_mul, Nat.cast_mul, h1, ← Rat.mul_den_eq_num]
  ring

theorem saturation_eq_of_farkas {r m : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (φ : Fin m → ((Fin r → ℤ) →+ ℤ)) (S : Finset (Fin m))
    (hQ : ∀ a, a ∈ Q ↔ ∀ i ∈ S, 0 ≤ φ i a) (B : Finset (Fin m → ℤ)) (γ : (Fin m → ℤ) → (Fin r → ℤ))
    (hγ : ∀ b ∈ B, ∀ i ∈ S, φ i (γ b) = b i) {b : Fin m → ℤ} (hb : b ∈ B) (a : Fin r → ℤ) :
    a ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.saturationAddDifferences Q (γ '' (B : Set (Fin m → ℤ))) (γ b) ↔ ∀ v ∈ normalCone B S b, 0 ≤ weightedPairing φ v a := by
  classical
  constructor
  · rintro ⟨n, hn, hmem⟩ v hv
    obtain ⟨⟨hv0, hvS⟩, hvB⟩ := hv
    have key : ∀ y ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪
        (fun g => g - γ b) '' (γ '' (B : Set (Fin m → ℤ)))), 0 ≤ weightedPairing φ v y := by
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem x hx =>
        rcases hx with hxQ | ⟨_, ⟨b', hb', rfl⟩, rfl⟩
        · unfold weightedPairing
          apply Finset.sum_nonneg
          intro i _
          by_cases hi : i ∈ S
          · exact mul_nonneg (hv0 i) (by exact_mod_cast (hQ x).mp hxQ i hi)
          · rw [hvS i hi, zero_mul]
        · have hb'' : b' ∈ B := Finset.mem_coe.mp hb'
          have h1 := hvB b' hb''
          unfold ratPairing at h1
          unfold weightedPairing
          have hs : ∑ i, v i * ((φ i (γ b' - γ b) : ℤ) : ℚ) =
              ∑ i, (b' i : ℚ) * v i - ∑ i, (b i : ℚ) * v i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases hi : i ∈ S
            · rw [map_sub, hγ b' hb'' i hi, hγ b hb i hi]; push_cast; ring
            · rw [hvS i hi]; ring
          rw [hs]; linarith
      | zero => simp [weightedPairing]
      | add x y _ _ hx hy =>
        have hs : weightedPairing φ v (x + y) = weightedPairing φ v x + weightedPairing φ v y := by
          unfold weightedPairing
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_add]; push_cast; ring
        rw [hs]; exact add_nonneg hx hy
    have hna := key _ hmem
    have hs : weightedPairing φ v (n • a) = (n : ℚ) * weightedPairing φ v a := by
      unfold weightedPairing
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; ring
    rw [hs] at hna
    by_contra hneg
    push Not at hneg
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have := mul_neg_of_pos_of_neg hn' hneg
    linarith
  · intro ha
    let P : (Fin m → ℤ) → (Fin m → ℚ) →ₗ[ℚ] ℚ := fun c => ∑ i, (c i : ℚ) • LinearMap.proj i
    have hP : ∀ c x, P c x = ratPairing c x := by
      intro c x
      simp [P, ratPairing]
    let ψ : (Fin m ⊕ Fin m ⊕ {x // x ∈ B}) → (Fin m → ℚ) →ₗ[ℚ] ℚ :=
      Sum.elim (fun i => LinearMap.proj i)
        (Sum.elim (fun i => if i ∈ S then 0 else -LinearMap.proj i) (fun b' => P b'.1 - P b))
    let u : (Fin m → ℚ) →ₗ[ℚ] ℚ := ∑ i, ((φ i a : ℤ) : ℚ) • LinearMap.proj i
    have hu : ∀ x, u x = weightedPairing φ x a := by
      intro x
      simp [u, weightedPairing, mul_comm]
    obtain ⟨c, hc0, hc⟩ := farkas ψ u (by
      intro x hx
      rw [hu]
      apply ha
      refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, fun b' hb' => ?_⟩
      · simpa [ψ] using hx (Sum.inl i)
      · have h1 : 0 ≤ x i := by simpa [ψ] using hx (Sum.inl i)
        have h2 : 0 ≤ -x i := by simpa [ψ, hi] using hx (Sum.inr (Sum.inl i))
        linarith
      · have h3 := hx (Sum.inr (Sum.inr ⟨b', hb'⟩))
        simp only [ψ, Sum.elim_inr, LinearMap.sub_apply, hP] at h3
        linarith)
    have hcoord : ∀ i ∈ S, ((φ i a : ℤ) : ℚ) = c (Sum.inl i) +
        ∑ b' : {x // x ∈ B}, c (Sum.inr (Sum.inr b')) * (((b'.1 i : ℤ) : ℚ) - ((b i : ℤ) : ℚ)) := by
      intro i hi
      have h := LinearMap.congr_fun hc (Pi.single i 1)
      have hl : u (Pi.single i 1) = ((φ i a : ℤ) : ℚ) := by
        rw [hu]; simp [weightedPairing, Pi.single_apply]
      rw [hl] at h
      rw [h, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ j : Fin m, (c (Sum.inl j) • ψ (Sum.inl j)) (Pi.single i 1) = c (Sum.inl i) := by
        simp [ψ, Pi.single_apply]
      have h2 : ∑ j : Fin m, (c (Sum.inr (Sum.inl j)) • ψ (Sum.inr (Sum.inl j))) (Pi.single i 1) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        by_cases hj : j ∈ S
        · simp [ψ, hj]
        · have hji : j ≠ i := fun e => hj (e ▸ hi)
          simp [ψ, hj, Pi.single_apply, hji]
      have h3 : ∑ b' : {x // x ∈ B}, (c (Sum.inr (Sum.inr b')) • ψ (Sum.inr (Sum.inr b'))) (Pi.single i 1) =
          ∑ b' : {x // x ∈ B}, c (Sum.inr (Sum.inr b')) * (((b'.1 i : ℤ) : ℚ) - ((b i : ℤ) : ℚ)) := by
        refine Finset.sum_congr rfl (fun b' _ => ?_)
        simp [ψ, hP, ratPairing, Pi.single_apply]
      rw [h1, h2, h3, zero_add]
    obtain ⟨n, hn, hz⟩ := exists_common_denominator (Finset.univ : Finset {x // x ∈ B})
      (fun b' => c (Sum.inr (Sum.inr b'))) (fun _ => hc0 _)
    choose z hz using fun x => hz x (Finset.mem_univ x)
    let D : Fin r → ℤ := ∑ b' : {x // x ∈ B}, z b' • (γ b'.1 - γ b)
    have hq : n • a - D ∈ Q := by
      rw [hQ]
      intro i hi
      have hφ : ((φ i (n • a - D) : ℤ) : ℚ) = (n : ℚ) * c (Sum.inl i) := by
        have hD : ((φ i D : ℤ) : ℚ) = ∑ b' : {x // x ∈ B}, (z b' : ℚ) * (((b'.1 i : ℤ) : ℚ) - ((b i : ℤ) : ℚ)) := by
          simp only [D, map_sum, map_nsmul, map_sub]
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl (fun b' _ => ?_)
          rw [hγ _ b'.2 i hi, hγ b hb i hi, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
        rw [map_sub, Int.cast_sub, hD, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
        rw [hcoord i hi, mul_add, Finset.mul_sum]
        simp only [← hz, mul_assoc]
        ring
      have : (0 : ℚ) ≤ ((φ i (n • a - D) : ℤ) : ℚ) := by
        rw [hφ]; exact mul_nonneg (Nat.cast_nonneg _) (hc0 _)
      exact_mod_cast this
    have hD : D ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪
        (fun g => g - γ b) '' (γ '' (B : Set (Fin m → ℤ)))) := by
      refine AddSubmonoid.sum_mem _ (fun b' _ => AddSubmonoid.nsmul_mem _ ?_ _)
      exact AddSubmonoid.subset_closure (Or.inr ⟨γ b'.1, ⟨b'.1, Finset.mem_coe.mpr b'.2, rfl⟩, rfl⟩)
    refine ⟨n, hn, ?_⟩
    have he : n • a = (n • a - D) + D := by abel
    rw [he]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (Or.inl hq)) hD

theorem facet_classification {r m : ℕ} (φ : Fin m → ((Fin r → ℤ) →+ ℤ)) (S : Finset (Fin m)) (τ : Finset (Fin m → ℤ))
    (hinj : ∀ a, (∀ i ∈ S, φ i a = 0) → a = 0)
    (hperp : ∀ w : Fin m → ℤ, (∀ i, i ∉ S → w i = 0) → (∀ h ∈ τ, ∑ i, h i * w i = 0) → w = 0)
    (hτS : ∀ h ∈ τ, ∀ i, i ∉ S → h i = 0)
    (hdual : ∀ g ∈ τ, ∃ d : Fin r → ℤ, ∀ h ∈ τ, ∑ i, h i * φ i d = if h = g then 1 else 0)
    (f : (Fin r → ℤ) →+ ℤ) (hf : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsFacetFunctional {a | ∀ h ∈ τ, 0 ≤ ∑ i, h i * φ i a} f) :
    ∃ g ∈ τ, ∀ a, f a = ∑ i, g i * φ i a := by
  classical
  let L : (Fin m → ℤ) → ((Fin r → ℤ) →+ ℤ) := fun h => ∑ i, h i • φ i
  have hL : ∀ h a, L h a = ∑ i, h i * φ i a := by
    intro h a
    simp [L]
  choose! d hd using hdual
  have hLd : ∀ g ∈ τ, ∀ h ∈ τ, L h (d g) = if h = g then 1 else 0 := by
    intro g hg h hh
    rw [hL]
    exact hd g hg h hh
  have hinjL : ∀ a, (∀ h ∈ τ, L h a = 0) → a = 0 := by
    intro a ha
    apply hinj
    intro i hi
    have hw := hperp (fun j => if j ∈ S then φ j a else 0) (by intro j hj; simp [hj]) (by
      intro h hh
      rw [← ha h hh, hL]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj, hτS h hh j hj])
    simpa [hi] using congrFun hw i
  have hrepr : ∀ a, a = ∑ g ∈ τ, L g a • d g := by
    intro a
    rw [← sub_eq_zero]
    apply hinjL
    intro h hh
    have hs : ∑ g ∈ τ, L g a * L h (d g) = L h a := by
      rw [Finset.sum_eq_single_of_mem h hh]
      · rw [hLd h hh h hh, if_pos rfl, mul_one]
      · intro g hg hne
        rw [hLd g hg h hh, if_neg (Ne.symm hne), mul_zero]
    rw [map_sub, map_sum]
    simp only [map_zsmul, smul_eq_mul]
    rw [hs, sub_self]
  obtain ⟨hf0, ⟨a0, _, ha0⟩, hker⟩ := hf
  have hfa : ∀ a, f a = ∑ g ∈ τ, L g a * f (d g) := by
    intro a
    calc f a = f (∑ g ∈ τ, L g a • d g) := congrArg f (hrepr a)
      _ = ∑ g ∈ τ, L g a * f (d g) := by
        rw [map_sum]
        simp only [map_zsmul, smul_eq_mul]
  have hα : ∀ g ∈ τ, 0 ≤ f (d g) := by
    intro g hg
    apply hf0
    show ∀ h ∈ τ, 0 ≤ ∑ i, h i * φ i (d g)
    intro h hh
    rw [← hL, hLd g hg h hh]
    split_ifs <;> norm_num
  have hsum1 : ∑ g ∈ τ, L g a0 * f (d g) = 1 := by rw [← hfa, ha0]
  obtain ⟨g, hg, hgne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum1]; exact one_ne_zero)
  have hαg : 0 < f (d g) := lt_of_le_of_ne (hα g hg) (fun h0 => hgne (by rw [← h0, mul_zero]))
  have hzero : ∀ x ∈ {a : Fin r → ℤ | ∀ h ∈ τ, 0 ≤ ∑ i, h i * φ i a}, f x = 0 → L g x = 0 := by
    intro x hx hfx
    have hx' : ∀ h ∈ τ, 0 ≤ L h x := by
      intro h hh
      rw [hL]
      exact hx h hh
    rw [hfa x] at hfx
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun h hh => mul_nonneg (hx' h hh) (hα h hh))).mp hfx g hg
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact h1
    · exact absurd h1 hαg.ne'
  have honly : ∀ g' ∈ τ, g' ≠ g → f (d g') = 0 := by
    intro g' hg' hne
    obtain ⟨a1, ha1, a2, ha2, hf1, hf2, hb⟩ := hker (f (d g') • d g - f (d g) • d g') (by
      rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
    have h1 := hzero a1 ha1 hf1
    have h2 := hzero a2 ha2 hf2
    have h3 := congrArg (L g) hb
    rw [map_sub, map_sub, map_zsmul, map_zsmul, hLd g hg g hg, hLd g' hg' g hg, h1, h2,
      if_pos rfl, if_neg (Ne.symm hne)] at h3
    simpa using h3
  have hsingle : ∀ a, ∑ g' ∈ τ, L g' a * f (d g') = L g a * f (d g) := fun a =>
    Finset.sum_eq_single_of_mem g hg (fun g' hg' hne => by rw [honly g' hg' hne, mul_zero])
  have hαg1 : f (d g) = 1 := by
    have h1 := hsum1
    rw [hsingle] at h1
    exact Int.eq_one_of_mul_eq_one_left (hα g hg) h1
  refine ⟨g, hg, fun a => ?_⟩
  rw [hfa a, hsingle, hαg1, mul_one, hL]

end Desingularization.WeakFactorization.ToricRealization
