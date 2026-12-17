import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SpecLogResolutionTorsionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.SubringOfLocalizationAway
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.JacobianDerivations Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace JacobianLogResolution

theorem specHasLogResolutionAfterBlowup_of_ringEquiv (hLocalLogResCompleteInt : LocalLogResolutionOfCompleteIntersection.{u}) (κ : Type u) [Field κ] [CharZero κ]
    (m N : ℕ) {S : Type u} [CommRing S] (e : S ≃+* MvPolynomialOverPowerSeries κ m N) (t : Fin m → S)
    (ht : ∀ i, e (t i) = tVarOverPowerSeries κ N i) {l : ℕ} (F : Fin l → S) (D : Fin l → IntDerivation S) (s : Fin l → Fin m ⊕ Fin N)
    (hD : ∀ j x, (pderivOverPowerSeries κ m N (s j)).1 (e x) = e ((D j).1 x)) (π : S) (M : ℕ)
    {ι : Type} (col : ι → Fin N) (hcol : Function.Injective col) (x : ι → S) (hx : ∀ i, e (x i) = X (col i))
    (hs' : ∀ j i, s j ≠ Sum.inr (col i))
    (h1 : ∀ i, t i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F))
    (h2 : π ^ M ∈ Ideal.span {jacobianDet D F} ⊔ Ideal.span (Set.range F)) :
    SpecHasLogResolutionAfterBlowup (S ⧸ Ideal.span (Set.range F)) (Ideal.Quotient.mk _ π) (fun i => Ideal.Quotient.mk _ (x i)) := by
  have hm : (Ideal.span (Set.range F)).map (e : S →+* MvPolynomialOverPowerSeries κ m N) = Ideal.span (Set.range fun i => e (F i)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hs : ∀ x z : S, z ∈ Ideal.span {x} ⊔ Ideal.span (Set.range F) →
      e z ∈ Ideal.span {e x} ⊔ Ideal.span (Set.range fun i => e (F i)) := fun x z hz => by
    have := Ideal.mem_map_of_mem (e : S →+* MvPolynomialOverPowerSeries κ m N) hz
    rwa [Ideal.map_sup, hm, Ideal.map_span, Set.image_singleton] at this
  have hj : jacobianDet (pderivOverPowerSeries κ m N ∘ s) (fun i => e (F i)) = e (jacobianDet D F) := jacobianDet_map_ringEquiv e D (pderivOverPowerSeries κ m N ∘ s) hD F
  have g1 : ∀ i, tVarOverPowerSeries κ N i ∈ Ideal.span {e π} ⊔ Ideal.span (Set.range fun i => e (F i)) := fun i => ht i ▸ hs π _ (h1 i)
  have g2 : e π ^ M ∈ Ideal.span {jacobianDet (pderivOverPowerSeries κ m N ∘ s) (fun i => e (F i))} ⊔ Ideal.span (Set.range fun i => e (F i)) := by
    rw [hj, ← map_pow]; exact hs _ _ h2
  have h := hLocalLogResCompleteInt κ m N l (fun i => e (F i)) s (e π) M ι col hcol hs' g1 g2
  refine specHasLogResolutionOfRingEquiv _ _ (Ideal.quotientEquiv _ _ e hm.symm).symm _ _ ι _ _ ?_ (fun i => ?_) h
  · rw [Ideal.quotientEquiv_symm_mk, RingEquiv.symm_apply_apply]
  · rw [Ideal.quotientEquiv_symm_mk, ← hx i, RingEquiv.symm_apply_apply]

theorem specHasLogResolutionAfterBlowup_of_mul_eq (hLocalLogResCompleteInt : LocalLogResolutionOfCompleteIntersection.{u}) (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ) [IsNoetherianRing (MvPolynomialOverPowerSeries κ m N)]
    {B₂ : Type u} [CommRing B₂] (ψ₀ : MvPolynomialOverPowerSeries κ m N →+* B₂)
    {l r : ℕ} (F : Fin l → MvPolynomialOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (π : MvPolynomialOverPowerSeries κ m N) (M : ℕ) (c y : Fin r → MvPolynomialOverPowerSeries κ m N)
    (ξ : Fin r → B₂) (hF : ∀ i, ψ₀ (F i) = 0) (hξ : ∀ k, ψ₀ (c k) * ξ k = ψ₀ (y k))
    (hsurj : Function.Surjective (eval₂Hom ψ₀ ξ))
    (hc : ∀ k, ∃ k', c k ∣ c k' ∧ y k' = π ^ M) (hj : ∃ k, jacobianDet (pderivOverPowerSeries κ m N ∘ s) F ∣ c k)
    (ht : ∀ i, ∃ k, c k = π ∧ y k = tVarOverPowerSeries κ N i)
    (hker : ∀ a, ψ₀ a = 0 → ∃ n : ℕ, (∏ k, c k) ^ n * a ∈ Ideal.span (Set.range F))
    {ι : Type} (col : ι → Fin N) (hcol : Function.Injective col) (hs' : ∀ j i, s j ≠ Sum.inr (col i)) :
    SpecHasLogResolutionAfterBlowup B₂ (ψ₀ π) (fun i => ψ₀ (X (col i))) := by
  classical
  set F' : Fin (l + r) → MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N) :=
    Fin.append (fun i => C (F i)) fun k => C (c k) * X k - C (y k) with hF'
  set I := Ideal.span (Set.range F') with hId
  have hI1 : ∀ k, C (c k) * X k - C (y k) ∈ I := fun k =>
    Ideal.subset_span ⟨Fin.natAdd l k, by simp [hF']⟩
  have hI2 : ∀ a ∈ Ideal.span (Set.range F), C a ∈ I := fun a ha => by
    have : (Ideal.span (Set.range F)).map (C : _ →+* MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N)) ≤ I := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨Fin.castAdd r i, by simp [hF']⟩
    exact this (Ideal.mem_map_of_mem _ ha)
  let q := Ideal.Quotient.mk I
  have hdv : ∀ k, q (C (c k)) ∣ q (C π) ^ M := fun k => by
    obtain ⟨k', h1, h2⟩ := hc k
    have : q (C (c k')) * q (X k') = q (C π) ^ M := by
      rw [← map_mul, ← map_pow, ← map_pow, ← h2]; exact Ideal.Quotient.eq.2 (hI1 k')
    exact (map_dvd q (map_dvd C h1)).trans ⟨_, this.symm⟩
  have hP : q (C (∏ k, c k)) ∣ q (C π) ^ (M * r) := by
    rw [map_prod, map_prod, pow_mul]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => hdv k).trans ?_
    simp
  have havoid : ∀ (j : Fin (l + r)) (i : ι),
      (Fin.append (fun j => Sum.map id (Fin.natAdd r) (s j)) (fun k => Sum.inr (Fin.castAdd N k)) :
        Fin (l + r) → Fin m ⊕ Fin (r + N)) j ≠ Sum.inr (Fin.natAdd r (col i)) := fun j i => by
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      intro hE
      rcases hsj : s j with a | b
      · rw [hsj] at hE; simp at hE
      · rw [hsj] at hE
        simp only [Sum.map_inr, Sum.inr.injEq] at hE
        exact hs' j i (by rw [hsj, (Fin.natAdd_inj r).1 hE])
    | right k =>
      rw [Fin.append_right]
      intro hE
      exact castAdd_ne_natAdd k (col i) (Sum.inr.inj hE)
  have hloc := specHasLogResolutionAfterBlowup_of_ringEquiv hLocalLogResCompleteInt κ m (r + N) (mvPolynomialEquivAddVars κ m N r) (fun i => C (tVarOverPowerSeries κ N i)) (mvPolynomialEquivAddVars_C_tVarOverPowerSeries κ m N r) F'
    (Fin.append (fun j => extendDerMvPolynomial (pderivOverPowerSeries κ m N (s j)) 0) fun k => extendDerMvPolynomial zeroDer (Pi.single k 1))
    (Fin.append (fun j => Sum.map id (Fin.natAdd r) (s j)) fun k => Sum.inr (Fin.castAdd N k)) (fun j x => by
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_left]; exact pderivOverPowerSeries_natAdd_mvPolynomialEquivAddVars κ m N r (s j) x
      | right k => rw [Fin.append_right, Fin.append_right]; exact pderivOverPowerSeries_castAdd_mvPolynomialEquivAddVars κ m N r k x)
    (C π) (M + M * r) (fun i => Fin.natAdd r (col i)) (fun a b hab => hcol ((Fin.natAdd_inj r).1 hab))
    (fun i => C (X (col i))) (fun i => mvPolynomialEquivAddVars_C_X κ m N r (col i)) havoid (fun i => by
      obtain ⟨k, h1, h2⟩ := ht i
      have := hI1 k
      rw [h1, h2] at this
      have e : (C (tVarOverPowerSeries κ N i) : MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N)) = C π * X k - (C π * X k - C (tVarOverPowerSeries κ N i)) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right this)) (by
      rw [hF', jacobianDet_append]
      obtain ⟨k, hk⟩ := hj
      have h1 : q (C (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F * ∏ k, c k)) ∣ q (C π ^ (M + M * r)) := by
        rw [map_mul, map_mul, map_pow, pow_add]
        exact mul_dvd_mul ((map_dvd q (map_dvd C hk)).trans (hdv k)) hP
      obtain ⟨w, hw⟩ := h1
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [← map_mul] at hw
      have h2 := Ideal.Quotient.eq.1 hw
      have e : (C π : MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N)) ^ (M + M * r) =
        C (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F * ∏ k, c k) * w + (C π ^ (M + M * r) - C (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F * ∏ k, c k) * w) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right h2))
  have hle : ∀ G ∈ I, eval₂Hom ψ₀ ξ G = 0 := fun G hG => by
    have : I ≤ RingHom.ker (eval₂Hom ψ₀ ξ) := by
      rw [hId, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun k => ?_) i
      · simp [hF', hF]
      · simp [hF', hξ]
    exact this hG
  let ψ := Ideal.Quotient.lift I (eval₂Hom ψ₀ ξ) hle
  obtain ⟨n, hn⟩ := exists_uniform_pow_mul_eq_zero_of_map_eq_zero ψ (q (C π)) fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, a, ha⟩ := exists_C_prod_pow_mul_sub_C_mem c y I hI1 G
    have hG : eval₂Hom ψ₀ ξ G = 0 := hx
    have h0 : ψ₀ a = 0 := by
      have := hle _ ha
      rw [map_sub, map_mul, hG, mul_zero, zero_sub, neg_eq_zero] at this
      simpa using this
    obtain ⟨e, he⟩ := hker a h0
    have h1 : q (C (∏ k, c k)) ^ (e + d) * q G = 0 := by
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      have := I.add_mem (I.mul_mem_left (C (∏ k, c k) ^ e) ha) (hI2 _ he)
      convert this using 1
      simp only [map_mul, map_pow]; ring
    obtain ⟨w, hw⟩ := pow_dvd_pow_of_dvd hP (e + d)
    exact ⟨M * r * (e + d), by rw [pow_mul, hw, mul_right_comm, h1, zero_mul]⟩
  have hs : Function.Surjective ψ := fun z => by
    obtain ⟨G, hG⟩ := hsurj z
    exact ⟨q G, hG⟩
  have := (specHasLogResolutionIffQuotientTorsion _ _ ψ (q (C π)) n ι (fun i => q (C (X (col i)))) hs hn).1 hloc
  have e1 : ψ (q (C π)) = ψ₀ π := by simp [ψ, q]
  have e2 : (fun i => ψ (q (C (X (col i))))) = fun i => ψ₀ (X (col i)) := funext fun i => by simp [ψ, q]
  rwa [e1, e2] at this

theorem specHasLogResolutionAfterBlowup_of_jacobianDet_dvd (hLocalLogResCompleteInt : LocalLogResolutionOfCompleteIntersection.{u}) (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ) [IsNoetherianRing (MvPolynomialOverPowerSeries κ m N)]
    {B B₂ : Type u} [CommRing B] [CommRing B₂]
    (φ : MvPolynomialOverPowerSeries κ m N →+* B) (hφ : Function.Surjective φ) (β : B →+* B₂) (c π : B) (hL : Desingularization.LogResolution.JacobianResolution.IntermediateLocalization.IsIntermediateLocalizationAway β c) (M : ℕ)
    {l : ℕ} (F : Fin l → MvPolynomialOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (h : MvPolynomialOverPowerSeries κ m N) (hF : ∀ i, φ (F i) = 0)
    (hh : ∀ g, φ g = 0 → h * g ∈ Ideal.span (Set.range F)) (hc : β c ∣ β π ^ M)
    (hx : β (φ (h * jacobianDet (pderivOverPowerSeries κ m N ∘ s) F)) ∣ β π ^ M)
    (ht : ∀ i, φ (tVarOverPowerSeries κ N i) ∈ Ideal.span {π}) {ι : Type} (col : ι → Fin N) (hcol : Function.Injective col)
    (hs' : ∀ j i, s j ≠ Sum.inr (col i)) :
    SpecHasLogResolutionAfterBlowup B₂ (β π) (fun i => β (φ (X (col i)))) := by
  classical
  let _ := β.toAlgebra
  obtain ⟨r, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (show Algebra.FiniteType B B₂ from hL.ft)
  choose n₀ y₀ hy₀ using fun k => hL.den (f (X k))
  obtain ⟨n, hn⟩ : ∃ n, ∀ k, n₀ k ≤ n := ⟨Finset.univ.sup n₀, fun k => Finset.le_sup (Finset.mem_univ k)⟩
  choose σ hσ using hφ
  choose τ hτ using fun i => Ideal.mem_span_singleton'.1 (ht i)
  set J := jacobianDet (pderivOverPowerSeries κ m N ∘ s) F with hJ
  have hu : β c ^ (n + 1) * β (φ (h * J)) * β π ∣ β π ^ (M * (n + 1) + M + 1) := by
    rw [pow_succ (β π), pow_add (β π), pow_mul]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hc _) hx) dvd_rfl
  obtain ⟨u, hu⟩ := hu
  set cu := σ c ^ (n + 1) * (h * J) * σ π with hcu
  have key := specHasLogResolutionAfterBlowup_of_mul_eq hLocalLogResCompleteInt κ m N (β.comp φ) F s (σ π) (M * (n + 1) + M + 1)
    (Fin.append (fun _ : Fin r => σ c ^ n) (Fin.cons cu fun _ : Fin m => σ π : Fin (m + 1) → _))
    (Fin.append (fun k : Fin r => σ (c ^ (n - n₀ k) * y₀ k))
      (Fin.cons (σ π ^ (M * (n + 1) + M + 1)) fun i : Fin m => tVarOverPowerSeries κ N i : Fin (m + 1) → _))
    (Fin.append (fun k : Fin r => f (X k)) (Fin.cons u fun i : Fin m => β (τ i) : Fin (m + 1) → _))
    (fun i => by simp [hF]) (fun k => ?_) (fun z => ?_) (fun k => ⟨Fin.natAdd r 0, ?_, by simp⟩)
    ⟨Fin.natAdd r 0, by simp only [Fin.append_right, Fin.cons_zero]; exact ⟨σ c ^ (n + 1) * h * σ π, by rw [hcu]; ring⟩⟩
    (fun i => ⟨Fin.natAdd r i.succ, by simp, by simp⟩) (fun a ha => ?_) col hcol hs'
  · simpa [hσ] using key
  · refine Fin.addCases (fun k => ?_) (fun k => Fin.cases ?_ (fun i => ?_) k) k
    · simp only [Fin.append_left, RingHom.comp_apply, map_pow, hσ, map_mul, ← hy₀]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn k)]
    · simp only [Fin.append_right, Fin.cons_zero, RingHom.comp_apply, hcu]
      rw [map_mul φ, map_mul φ, map_pow φ, map_pow φ, hσ, hσ, map_mul β, map_mul β, map_pow β, map_pow β, hu]
    · simp only [Fin.append_right, Fin.cons_succ, RingHom.comp_apply, hσ, ← hτ, map_mul]
      ring
  · obtain ⟨G, rfl⟩ := hf z
    induction G using MvPolynomial.induction_on with
    | C a => exact ⟨C (σ a), by rw [eval₂Hom_C, RingHom.comp_apply, hσ]; exact (f.commutes a).symm⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, ha, hb, map_add]⟩
    | mul_X a k ha =>
      obtain ⟨a', ha⟩ := ha
      exact ⟨a' * X (Fin.castAdd _ k), by rw [map_mul, ha, map_mul, eval₂Hom_X', Fin.append_left]⟩
  · simp only [Fin.append_right, Fin.cons_zero]
    refine Fin.addCases (fun k => ?_) (fun k => Fin.cases ?_ (fun i => ?_) k) k
    · rw [Fin.append_left]; exact ⟨σ c * (h * J) * σ π, by rw [hcu]; ring⟩
    · simp
    · simp only [Fin.append_right, Fin.cons_succ]; exact ⟨σ c ^ (n + 1) * (h * J), by rw [hcu]; ring⟩
  · obtain ⟨j, hj⟩ := hL.ker (φ a) ha
    have h1 := hh (σ c ^ j * a) (by rw [map_mul, map_pow, hσ, hj])
    obtain ⟨w, hw⟩ : cu ∣ ∏ k, (Fin.append (fun _ : Fin r => σ c ^ n)
        (Fin.cons cu fun _ : Fin m => σ π : Fin (m + 1) → _) : Fin (r + (m + 1)) → _) k := by
      have := Finset.dvd_prod_of_mem (Fin.append (fun _ : Fin r => σ c ^ n)
        (Fin.cons cu fun _ : Fin m => σ π : Fin (m + 1) → _) : Fin (r + (m + 1)) → _) (Finset.mem_univ (Fin.natAdd r 0))
      simpa only [Fin.append_right, Fin.cons_zero] using this
    refine ⟨j + 1, ?_⟩
    rw [hw]
    have := Ideal.mul_mem_left _ ((σ c ^ n * (h * J) * σ π * w) ^ j * (σ c ^ (n + 1) * J * σ π * w)) h1
    convert this using 1
    rw [hcu]; ring

end JacobianLogResolution

theorem localLogResolutionOfLocalizedCompleteIntersection : LocalLogResolutionOfLocalizedCompleteIntersection.{u} := by
  intro hLocalLogResCompleteInt κ _ _ m N B B₂ _ _ φ hφ β c π hL M l F s h hF hh hc hx ht ι col hcol hs'
  exact JacobianLogResolution.specHasLogResolutionAfterBlowup_of_jacobianDet_dvd hLocalLogResCompleteInt κ m N φ hφ β c π hL M F s h hF hh hc hx ht col hcol hs'

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
