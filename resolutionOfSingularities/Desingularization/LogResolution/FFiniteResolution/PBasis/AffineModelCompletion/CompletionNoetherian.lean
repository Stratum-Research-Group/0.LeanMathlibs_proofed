import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem isNoetherianRing_of_isAdicComplete_of_forall_sub_mem_pow {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] (ι : R →+* S) {m : ℕ}
    (Z : Fin m → S) [IsAdicComplete (Ideal.span (Set.range Z)) S]
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ Ideal.span (Set.range Z) ^ N) : IsNoetherianRing S := by
  classical
  set J := Ideal.span (Set.range Z) with hJ
  set I := MvPolynomial.idealOfVars (Fin m) R with hI
  let f : MvPolynomial (Fin m) R →+* S := MvPolynomial.eval₂Hom ι Z
  have hmap : I.map f = J := by
    rw [hI, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    ext k
    simp [f]
  have hmapn : ∀ n, (I ^ n).map f = J ^ n := fun n => by rw [Ideal.map_pow, hmap]
  have hle : ∀ n, I ^ n ≤ (J ^ n).comap f := fun n => Ideal.map_le_iff_le_comap.1 (le_of_eq (hmapn n))
  have hIn : ∀ n, (I ^ n • ⊤ : Submodule (MvPolynomial (Fin m) R) (MvPolynomial (Fin m) R)) = I ^ n := by
    intro n; rw [smul_eq_mul, Ideal.mul_top]
  let g : ∀ n, AdicCompletion I (MvPolynomial (Fin m) R) →+* S ⧸ J ^ n := fun n =>
    (Ideal.quotientMap (J ^ n) f (hle n)).comp (AdicCompletion.evalₐ I n).toRingHom
  have hg_mk : ∀ n (c : AdicCompletion.AdicCauchySequence I (MvPolynomial (Fin m) R)),
      g n (AdicCompletion.mk I _ c) = Ideal.Quotient.mk (J ^ n) (f (c.val n)) := by
    intro n c
    simp only [g, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
  have hg : ∀ {a b : ℕ} (hab : a ≤ b), (Ideal.Quotient.factorPow J hab).comp (g b) = g a := by
    intro a b hab
    ext x
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I _ x
    rw [RingHom.comp_apply, hg_mk, hg_mk]
    rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    apply hle a
    have := (c.property hab)
    rw [SModEq.sub_mem, hIn] at this
    rw [← neg_sub]
    exact (Ideal.neg_mem_iff _).2 this
  let Φ := IsAdicComplete.liftRingHom J g hg
  have hLiftModNextPow : ∀ n, ∀ d ∈ J ^ n, ∃ Q ∈ I ^ n, d - f Q ∈ J ^ (n + 1) := by
    intro n d hd
    rw [← hmapn n] at hd
    change d ∈ Ideal.span _ at hd
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨q, hq, by simp⟩
    | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨Q1, h1, e1⟩ := hx
      obtain ⟨Q2, h2, e2⟩ := hy
      refine ⟨Q1 + Q2, Ideal.add_mem _ h1 h2, ?_⟩
      rw [map_add, show x + y - (f Q1 + f Q2) = (x - f Q1) + (y - f Q2) by ring]
      exact Ideal.add_mem _ e1 e2
    | smul a x hxs hx =>
      obtain ⟨Q, hQ, e⟩ := hx
      have hxJ : x ∈ J ^ n := by rw [← hmapn n]; exact hxs
      obtain ⟨r, hr⟩ := hdec 1 a
      rw [pow_one] at hr
      refine ⟨MvPolynomial.C r * Q, Ideal.mul_mem_left _ _ hQ, ?_⟩
      rw [smul_eq_mul, map_mul, show f (MvPolynomial.C r) = ι r from MvPolynomial.eval₂Hom_C _ _ _,
        show a * x - ι r * f Q = x * (a - ι r) + ι r * (x - f Q) by ring]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ e)
      rw [pow_succ]
      exact Ideal.mul_mem_mul hxJ hr
  have hsurj : Function.Surjective Φ := by
    intro s
    have stepB : ∀ n (Q : MvPolynomial (Fin m) R), s - f Q ∈ J ^ n →
        ∃ Q', Q' - Q ∈ I ^ n ∧ s - f Q' ∈ J ^ (n + 1) := by
      intro n Q hQ
      obtain ⟨Q1, h1, e1⟩ := hLiftModNextPow n _ hQ
      refine ⟨Q + Q1, by simpa using h1, ?_⟩
      rw [map_add, show s - (f Q + f Q1) = s - f Q - f Q1 by ring]
      exact e1
    choose F hF1 hF2 using stepB
    let seq : (n : ℕ) → {Q : MvPolynomial (Fin m) R // s - f Q ∈ J ^ n} := fun n =>
      Nat.rec ⟨0, by simp⟩ (fun n q => ⟨F n q.1 q.2, hF2 n q.1 q.2⟩) n
    have hseq : ∀ n, (seq (n + 1)).1 = F n (seq n).1 (seq n).2 := fun n => rfl
    let c : AdicCompletion.AdicCauchySequence I (MvPolynomial (Fin m) R) :=
      AdicCompletion.AdicCauchySequence.mk I _ (fun n => (seq n).1) (by
        intro n
        rw [SModEq.sub_mem, hIn, hseq, ← neg_sub]
        exact (Ideal.neg_mem_iff _).2 (hF1 n _ _))
    refine ⟨AdicCompletion.mk I _ c, ?_⟩
    rw [IsHausdorff.eq_iff_smodEq (I := J)]
    intro n
    have hJn : (J ^ n • ⊤ : Submodule S S) = J ^ n := by rw [smul_eq_mul, Ideal.mul_top]
    rw [SModEq.sub_mem, hJn, ← Ideal.Quotient.eq]
    show Ideal.Quotient.mk (J ^ n) (IsAdicComplete.liftRingHom J g hg (AdicCompletion.mk I _ c)) = _
    rw [IsAdicComplete.mk_liftRingHom, hg_mk, Ideal.Quotient.eq, ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (seq n).2
  have : IsNoetherianRing (AdicCompletion I (MvPolynomial (Fin m) R)) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv (Fin m) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ Φ hsurj

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  (i : R →+* Ω) (j : S →+* Ω) (ι : R →+* S) {m : ℕ} (z : Fin m → R)
variable {w i j ι z}

theorem CompletionSetting.isNoetherianRing (_h : CompletionSetting w i j ι z) [IsNoetherianRing R]
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N) (hcompl : IsAdicComplete (parameterIdeal ι z) S) :
    IsNoetherianRing S :=
  haveI : IsAdicComplete (Ideal.span (Set.range (ι ∘ z))) S := hcompl
  isNoetherianRing_of_isAdicComplete_of_forall_sub_mem_pow ι (ι ∘ z) hdec

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
