import Desingularization.LogResolution.ThickLocalUniformization.SeriesLimitEvaluation
open IsLocalRing MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives
open Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem exists_sub_algebraMap_mem_pow (c : AdicCompletion (maximalIdeal R) R) (n : ℕ) : ∃ r : R,
    c - algebraMap R (AdicCompletion (maximalIdeal R) R) r ∈
      (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) ^ n := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R c
  exact ⟨s n, ExtensionToCompletion.mk_sub_algebraMap_mem_map_pow _ (IsNoetherian.noetherian _) s n⟩

theorem mem_maximalIdeal_pow_of_algebraMap_mem_pow (r : R) (n : ℕ)
    (h : algebraMap R (AdicCompletion (maximalIdeal R) R) r ∈
      (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) ^ n) :
    r ∈ maximalIdeal R ^ n := by
  rw [← Ideal.map_pow] at h
  have hle : (maximalIdeal R ^ n).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) ≤
      RingHom.ker (AdicCompletion.evalₐ (maximalIdeal R) n).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show AdicCompletion.evalₐ (maximalIdeal R) n
      (algebraMap R (AdicCompletion (maximalIdeal R) R) a) = 0
    rw [AlgHom.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  have h2 : AdicCompletion.evalₐ (maximalIdeal R) n
      (algebraMap R (AdicCompletion (maximalIdeal R) R) r) = 0 := hle h
  rw [AlgHom.commutes] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

theorem not_isUnit_of_mem {c : AdicCompletion (maximalIdeal R) R}
    (h : c ∈ Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) :
    ¬ IsUnit c := by
  rw [← AdicCompletion.maximalIdeal_eq_map] at h
  exact h

theorem isLocalRing_of_isUnit_coe (B : Subring (AdicCompletion (maximalIdeal R) R))
    (hu : ∀ b : B, IsUnit (b : AdicCompletion (maximalIdeal R) R) → IsUnit b) : IsLocalRing B := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun b => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (b : AdicCompletion (maximalIdeal R) R) with h | h
  · exact Or.inl (hu _ h)
  · exact Or.inr (hu (1 - b) (by simpa using h))

variable (B : Subring (AdicCompletion (maximalIdeal R) R)) (hB : ∀ r : R, algebraMap R _ r ∈ B)

theorem coe_mem_pow_of_mem_map_pow (n : ℕ) (b : B)
    (h : b ∈ ((maximalIdeal R).map ((algebraMap R _).codRestrict B hB)) ^ n) :
    (b : AdicCompletion (maximalIdeal R) R) ∈
      (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) ^ n := by
  have := Ideal.mem_map_of_mem B.subtype h
  rwa [Ideal.map_pow, Ideal.map_map] at this

theorem exists_sub_mem_map_maximalIdeal_pow (h1 : ∀ b : B, ∃ r : R, b - (algebraMap R _).codRestrict B hB r ∈
      (maximalIdeal R).map ((algebraMap R _).codRestrict B hB)) (k : ℕ) (b : B) :
    ∃ r : R, b - (algebraMap R _).codRestrict B hB r ∈
      ((maximalIdeal R).map ((algebraMap R _).codRestrict B hB)) ^ k := by
  set ι := (algebraMap R (AdicCompletion (maximalIdeal R) R)).codRestrict B hB
  have step : ∀ k : ℕ, ∀ x ∈ ((maximalIdeal R) ^ k).map ι, ∃ r ∈ (maximalIdeal R) ^ k,
      x - ι r ∈ ((maximalIdeal R).map ι) ^ (k + 1) := by
    intro k x hx
    refine Submodule.span_induction (p := fun x _ => ∃ r ∈ (maximalIdeal R) ^ k,
      x - ι r ∈ ((maximalIdeal R).map ι) ^ (k + 1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp⟩
    · exact ⟨0, zero_mem _, by simp⟩
    · rintro x y _ _ ⟨r, hr, h⟩ ⟨s, hs, h'⟩
      refine ⟨r + s, add_mem hr hs, ?_⟩
      have e : x + y - ι (r + s) = (x - ι r) + (y - ι s) := by rw [map_add]; ring
      rw [e]; exact add_mem h h'
    · rintro a x _ ⟨r, hr, h⟩
      obtain ⟨t, ht⟩ := h1 a
      refine ⟨t * r, Ideal.mul_mem_left _ _ hr, ?_⟩
      have e : a • x - ι (t * r) = a * (x - ι r) + (a - ι t) * ι r := by
        rw [map_mul, smul_eq_mul]; ring
      rw [e]
      refine add_mem (Ideal.mul_mem_left _ _ h) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul ht (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hr)
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, -, hs⟩ := step k _ (by rw [Ideal.map_pow]; exact hr)
    refine ⟨r + s, ?_⟩
    have e : b - ι (r + s) = b - ι r - ι s := by rw [map_add]; ring
    rw [e]; exact hs

theorem dvd_of_coe_dvd [IsNoetherianRing B] [IsLocalRing B]
    (h1 : ∀ (k : ℕ) (b : B), ∃ r : R, b - (algebraMap R _).codRestrict B hB r ∈
      ((maximalIdeal R).map ((algebraMap R _).codRestrict B hB)) ^ k)
    (b c : B) (h : (b : AdicCompletion (maximalIdeal R) R) ∣ c) : b ∣ c := by
  set ι := (algebraMap R (AdicCompletion (maximalIdeal R) R)).codRestrict B hB
  set M := (maximalIdeal R).map ι
  have cap : ∀ (n : ℕ) (x : B), (x : AdicCompletion (maximalIdeal R) R) ∈
      (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) ^ n →
      x ∈ M ^ n := by
    intro n x hx
    obtain ⟨r, hr⟩ := h1 n x
    have h2 : algebraMap R (AdicCompletion (maximalIdeal R) R) r ∈
        (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) ^ n := by
      have h3 := coe_mem_pow_of_mem_map_pow B hB n _ hr
      have e : algebraMap R (AdicCompletion (maximalIdeal R) R) r =
          x - ((x - ι r : B) : AdicCompletion (maximalIdeal R) R) := by
        rw [AddSubgroupClass.coe_sub]
        show _ = _ - (_ - algebraMap R (AdicCompletion (maximalIdeal R) R) r)
        ring
      rw [e]; exact sub_mem hx h3
    have h4 : ι r ∈ M ^ n := by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (mem_maximalIdeal_pow_of_algebraMap_mem_pow r n h2)
    have e : x = (x - ι r) + ι r := by ring
    rw [e]; exact add_mem hr h4
  have hM : M ≠ ⊤ := by
    intro hM
    have : (1 : B) ∈ M ^ 1 := by rw [pow_one, hM]; trivial
    have h2 := coe_mem_pow_of_mem_map_pow B hB 1 _ this
    rw [pow_one] at h2
    exact not_isUnit_of_mem h2 (by simp)
  obtain ⟨q, hq⟩ := h
  have hH : IsHausdorff M (B ⧸ Ideal.span {b}) := IsHausdorff.of_isLocalRing M _ hM
  have : Ideal.Quotient.mk (Ideal.span {b}) c = 0 := by
    refine hH.haus _ fun n => ?_
    obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_pow q n
    have h2 : c - b * ι r ∈ M ^ n := cap n _ (by
      have e : ((c - b * ι r : B) : AdicCompletion (maximalIdeal R) R) =
          b * (q - algebraMap R (AdicCompletion (maximalIdeal R) R) r) := by
        rw [AddSubgroupClass.coe_sub, Subring.coe_mul, hq]
        show _ - _ * algebraMap R (AdicCompletion (maximalIdeal R) R) r = _
        ring
      rw [e]; exact Ideal.mul_mem_left _ _ hr)
    rw [SModEq.zero]
    have e : Ideal.Quotient.mk (Ideal.span {b}) c =
        (c - b * ι r) • (1 : B ⧸ Ideal.span {b}) := by
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
      have : c - (c - b * ι r) = b * ι r := by ring
      rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b)
    rw [e]; exact Submodule.smul_mem_smul h2 trivial
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
end

theorem mem_sup_sq_of_sub_initialValue_mem {κ A B : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A} [CommRing B] (ι : A →+* B)
    (M K : Ideal B) (hMK : M ≤ K) (hι : ∀ a ∈ I, ι a ∈ M) (P : ImplicitPresentation κ I) (w : Fin P.m → B) (Φ : Fin P.r → B)
    (hw : ∀ a, w a ∈ K) (hΦ1 : ∀ l, Φ l - ι (algebraMap κ A (P.φ l 0)) ∈ K)
    (hΦ2 : ∀ l, Φ l - ι (algebraMap κ A (P.φ l 0)) - ∑ i, ι (algebraMap κ A (P.φ l (Finsupp.single i 1))) *
      (ι (P.y₀ (P.arg l i)) + w (P.arg l i)) ∈ K ^ 2)
    (hG : ∀ j, eval₂ ι (Sum.elim (fun a => ι (P.y₀ a) + w a) Φ) (P.G j) = 0) (a : Fin P.m) : w a ∈ M ⊔ K ^ 2 := by
  classical
  obtain ⟨u, hu⟩ := P.hJ
  set bA : Fin P.m ⊕ Fin P.r → A := Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) with hbA
  set b : Fin P.m ⊕ Fin P.r → B := ι ∘ bA with hb
  have hev : ∀ p : MvPolynomial (Fin P.m ⊕ Fin P.r) A, ι (aeval bA p) = eval₂ ι b p := by
    intro p; rw [aeval_def, eval₂_comp_left]; simp [hb]
  set δ : Fin P.m ⊕ Fin P.r → B := Sum.elim w fun l => Φ l - ι (algebraMap κ A (P.φ l 0)) with hδ
  have hδK : ∀ v, δ v ∈ K := by rintro (a | l); exacts [hw a, hΦ1 l]
  have hvals : Sum.elim (fun a => ι (P.y₀ a) + w a) Φ = b + δ := by
    funext v; rcases v with a | l <;> simp [hb, hδ, hbA]
  set M0 : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun (j a : Fin P.m) =>
      aeval bA (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval bA (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0
    with hM0
  have hrow : ∀ j, ((ι.mapMatrix M0).mulVec w) j ∈ M ⊔ K ^ 2 := by
    intro j
    have T1 := hasTaylorEstimate (J := K) (f := ι) (b := b) (P.G j) 1 δ 0 hδK (fun _ => K.zero_mem)
      (fun v => by simpa using hδK v)
    rw [← hvals, hG j, add_zero] at T1
    have h0 : eval₂ ι b (P.G j) ∈ M := by rw [← hev]; exact hι _ (P.hG j)
    have hMa : ∀ a, ι (M0 j a) = eval₂ ι b (pderiv (Sum.inl a) (P.G j)) +
        ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
          ∑ i, if P.arg l i = a then ι (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0 := by
      intro a
      simp only [hM0, Matrix.of_apply, map_add, map_sum, map_mul, hev, apply_ite ι, map_zero]
    have key2 : ((ι.mapMatrix M0).mulVec w) j = ∑ a, eval₂ ι b (pderiv (Sum.inl a) (P.G j)) * w a +
        ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
          ∑ i, ι (algebraMap κ A (P.φ l (Finsupp.single i 1))) * w (P.arg l i) := by
      have e0 : ((ι.mapMatrix M0).mulVec w) j = ∑ a, ι (M0 j a) * w a := by
        simp [Matrix.mulVec, dotProduct]
      rw [e0, Finset.sum_congr rfl (fun a _ => by rw [hMa a])]
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_ite, ite_mul, Finset.sum_ite_eq, mul_assoc]
    have key1 : ∑ v, eval₂ ι b (pderiv v (P.G j)) * (δ v - (0 : Fin P.m ⊕ Fin P.r → B) v) =
        ∑ a, eval₂ ι b (pderiv (Sum.inl a) (P.G j)) * w a +
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) * (Φ l - ι (algebraMap κ A (P.φ l 0))) := by
      rw [Fintype.sum_sum_type]; simp [hδ]
    have h3 : ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) * ((Φ l - ι (algebraMap κ A (P.φ l 0))) -
        ∑ i, ι (algebraMap κ A (P.φ l (Finsupp.single i 1))) * w (P.arg l i)) ∈ M ⊔ K ^ 2 := by
      refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ?_
      have h4 : ∑ i, ι (algebraMap κ A (P.φ l (Finsupp.single i 1))) * ι (P.y₀ (P.arg l i)) ∈ M :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hι _ (P.harg l i))
      have h5 := Submodule.add_mem_sup h4 (hΦ2 l)
      convert h5 using 1
      simp only [mul_add, Finset.sum_add_distrib]; ring
    rw [key1] at T1
    have h6 := sub_mem (neg_mem (Submodule.add_mem_sup h0 T1)) h3
    convert h6 using 1
    rw [key2]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have h7 := mulVec_apply_mem (M ⊔ K ^ 2) (ι.mapMatrix M0).adjugate _ hrow a
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h7
  have h8 : ι u * (ι.mapMatrix M0).det - 1 ∈ M := by
    have : ι (u * M0.det - 1) ∈ M := hι _ hu
    rwa [map_sub, map_mul, map_one, RingHom.map_det] at this
  have e : w a = ι u * ((ι.mapMatrix M0).det • w) a - (ι u * (ι.mapMatrix M0).det - 1) * w a := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact sub_mem (Ideal.mul_mem_left _ _ h7) (Submodule.mem_sup_left (Ideal.mul_mem_right _ _ h8))

end Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives
