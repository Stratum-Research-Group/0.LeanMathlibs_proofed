import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
open MvPolynomial Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.IntermediateLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace QuotientRingLogResolution

theorem mvPolynomialPolynomialRingEquiv_C_X (κ : Type u) [Field κ] (m N r : ℕ) (j : Fin N) :
    mvPolynomialPolynomialRingEquiv κ m N r (C (X j : PolynomialRingOverPowerSeries κ m N)) = X (Fin.natAdd r j) := by
  show (renameEquiv (PowerSeriesRing κ m) finSumFinEquiv) ((sumAlgEquiv (PowerSeriesRing κ m) (Fin r) (Fin N)).symm (C (X j))) = _
  rw [sumAlgEquiv_symm_C_X]
  simp

theorem specHasLogResolutionAfterBlowup_quotient_of_ringEquiv (hSpecLogResJacobian : SpecHasLogResolutionOfJacobian.{u}) (hI : SpecHasLogResolutionOfRingEquiv.{u}) (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (hκ : (frobenius κ p).Finite) (m N : ℕ) {S : Type u} [CommRing S] (e : S ≃+* PolynomialRingOverPowerSeries κ m N) (t : Fin m → S)
    (ht : ∀ i, e (t i) = parameter κ N i) {l : ℕ} (F : Fin l → S) (D : Fin l → IntDerivation S) (π : S) (M : ℕ)
    {ι : Type} (col : ι → Fin N) (hcol : Function.Injective col) (x : ι → S) (hx : ∀ i, e (x i) = X (col i))
    (hD : ∀ j i, (D j).1 (x i) = 0)
    (h1 : ∀ i, t i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F))
    (h2 : π ^ M ∈ Ideal.span {jacobianDet D F} ⊔ Ideal.span (Set.range F)) :
    SpecHasLogResolutionAfterBlowup (S ⧸ Ideal.span (Set.range F)) (Ideal.Quotient.mk _ π) (fun i => Ideal.Quotient.mk _ (x i)) := by
  have hm : (Ideal.span (Set.range F)).map (e : S →+* PolynomialRingOverPowerSeries κ m N) = Ideal.span (Set.range fun i => e (F i)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hs : ∀ x z : S, z ∈ Ideal.span {x} ⊔ Ideal.span (Set.range F) →
      e z ∈ Ideal.span {e x} ⊔ Ideal.span (Set.range fun i => e (F i)) := fun x z hz => by
    have := Ideal.mem_map_of_mem (e : S →+* PolynomialRingOverPowerSeries κ m N) hz
    rwa [Ideal.map_sup, hm, Ideal.map_span, Set.image_singleton] at this
  have hk : ∀ j i, (Derivation.mapRingEquiv e (D j)).1 (X (col i)) = 0 := fun j i => by
    change e ((D j).1 (e.symm (X (col i)))) = 0
    rw [← hx i, RingEquiv.symm_apply_apply, hD, map_zero]
  have h := hSpecLogResJacobian p κ hκ m N l (fun i => e (F i)) (fun j => Derivation.mapRingEquiv e (D j)) (e π) M ι col hcol hk
    (fun i => ht i ▸ hs π _ (h1 i)) (by rw [jacobianDet_mapRingEquiv, ← map_pow]; exact hs _ _ h2)
  refine hI _ _ (Ideal.quotientEquiv _ _ e hm.symm).symm _ _ ι _ _ ?_ (fun i => ?_) h
  · rw [Ideal.quotientEquiv_symm_mk, RingEquiv.symm_apply_apply]
  · rw [Ideal.quotientEquiv_symm_mk, ← hx i, RingEquiv.symm_apply_apply]

theorem specHasLogResolutionAfterBlowup_of_adjoin_quotients (hSpecLogResJacobian : SpecHasLogResolutionOfJacobian.{u}) (hI : SpecHasLogResolutionOfRingEquiv.{u}) (hT : SpecHasLogResolutionIffQuotientTorsion.{u}) (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (hκ : (frobenius κ p).Finite) (m N : ℕ) {B₂ : Type u} [CommRing B₂] (ψ₀ : PolynomialRingOverPowerSeries κ m N →+* B₂)
    {l r : ℕ} (F : Fin l → PolynomialRingOverPowerSeries κ m N) (D : Fin l → IntDerivation (PolynomialRingOverPowerSeries κ m N)) (π : PolynomialRingOverPowerSeries κ m N) (M : ℕ) (c y : Fin r → PolynomialRingOverPowerSeries κ m N)
    (ξ : Fin r → B₂) (hF : ∀ i, ψ₀ (F i) = 0) (hξ : ∀ k, ψ₀ (c k) * ξ k = ψ₀ (y k))
    (hsurj : Function.Surjective (eval₂Hom ψ₀ ξ))
    (hc : ∀ k, ∃ k', c k ∣ c k' ∧ y k' = π ^ M) (hj : ∃ k, jacobianDet D F ∣ c k)
    (ht : ∀ i, ∃ k, c k = π ∧ y k = parameter κ N i)
    (hker : ∀ a, ψ₀ a = 0 → ∃ n : ℕ, (∏ k, c k) ^ n * a ∈ Ideal.span (Set.range F))
    {ι : Type} (col : ι → Fin N) (hcol : Function.Injective col) (hD : ∀ j i, (D j).1 (X (col i)) = 0) :
    SpecHasLogResolutionAfterBlowup B₂ (ψ₀ π) (fun i => ψ₀ (X (col i))) := by
  classical
  set F' : Fin (l + r) → MvPolynomial (Fin r) (PolynomialRingOverPowerSeries κ m N) :=
    Fin.append (fun i => C (F i)) fun k => C (c k) * X k - C (y k) with hF'
  set D' : Fin (l + r) → IntDerivation (MvPolynomial (Fin r) (PolynomialRingOverPowerSeries κ m N)) :=
    Fin.append (fun j => mvPolynomialExtension (D j) 0) fun k => mvPolynomialExtension zeroDerivation (Pi.single k 1) with hD'
  set I := Ideal.span (Set.range F') with hId
  have hI1 : ∀ k, C (c k) * X k - C (y k) ∈ I := fun k =>
    Ideal.subset_span ⟨Fin.natAdd l k, by simp [hF']⟩
  have hI2 : ∀ a ∈ Ideal.span (Set.range F), C a ∈ I := fun a ha => by
    have : (Ideal.span (Set.range F)).map (C : _ →+* MvPolynomial (Fin r) (PolynomialRingOverPowerSeries κ m N)) ≤ I := by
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
  have hkill : ∀ j i, (D' j).1 (C (X (col i))) = 0 := fun j i => by
    induction j using Fin.addCases with
    | left j => simp only [hD', Fin.append_left, mvPolynomialExtension_C, hD, map_zero]
    | right k => simp only [hD', Fin.append_right, mvPolynomialExtension_C]; simp [zeroDerivation]
  have hloc := specHasLogResolutionAfterBlowup_quotient_of_ringEquiv hSpecLogResJacobian hI p κ hκ m (r + N) (mvPolynomialPolynomialRingEquiv κ m N r) (fun i => C (parameter κ N i)) (mvPolynomialPolynomialRingEquiv_C_parameter κ m N r) F' D'
    (C π) (M + M * r) (fun i => Fin.natAdd r (col i)) (fun a b hab => hcol (Fin.ext (by simpa using congrArg Fin.val hab)))
    (fun i => C (X (col i))) (fun i => mvPolynomialPolynomialRingEquiv_C_X κ m N r (col i)) hkill (fun i => by
      obtain ⟨k, h1, h2⟩ := ht i
      have := hI1 k
      rw [h1, h2] at this
      have e : (C (parameter κ N i) : MvPolynomial (Fin r) (PolynomialRingOverPowerSeries κ m N)) = C π * X k - (C π * X k - C (parameter κ N i)) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right this)) (by
      rw [hF', hD', jacobianDet_append]
      obtain ⟨k, hk⟩ := hj
      have h1 : q (C (jacobianDet D F * ∏ k, c k)) ∣ q (C π ^ (M + M * r)) := by
        rw [map_mul, map_mul, map_pow, pow_add]
        exact mul_dvd_mul ((map_dvd q (map_dvd C hk)).trans (hdv k)) hP
      obtain ⟨w, hw⟩ := h1
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [← map_mul] at hw
      have h2 := Ideal.Quotient.eq.1 hw
      have e : (C π : MvPolynomial (Fin r) (PolynomialRingOverPowerSeries κ m N)) ^ (M + M * r) =
        C (jacobianDet D F * ∏ k, c k) * w + (C π ^ (M + M * r) - C (jacobianDet D F * ∏ k, c k) * w) := by ring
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
  obtain ⟨n, hn⟩ := exists_uniform_pow_mul_eq_zero_of_ker ψ (q (C π)) fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, a, ha⟩ := exists_prod_pow_mul_sub_C_mem c y I hI1 G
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
  have := (hT _ _ ψ (q (C π)) n ι (fun i => q (C (X (col i)))) hs hn).1 hloc
  have e1 : ψ (q (C π)) = ψ₀ π := by simp [ψ, q]
  have e2 : (fun i => ψ (q (C (X (col i))))) = fun i => ψ₀ (X (col i)) := funext fun i => by simp [ψ, q]
  rwa [e1, e2] at this

theorem specHasLogResolutionAfterBlowup_of_jacobian_dvd_pow (hSpecLogResJacobian : SpecHasLogResolutionOfJacobian.{u}) (hI : SpecHasLogResolutionOfRingEquiv.{u}) (hT : SpecHasLogResolutionIffQuotientTorsion.{u}) (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (hκ : (frobenius κ p).Finite) (m N : ℕ) {B B₂ : Type u} [CommRing B] [CommRing B₂]
    (φ : PolynomialRingOverPowerSeries κ m N →+* B) (hφ : Function.Surjective φ) (β : B →+* B₂) (c π : B) (hL : IsIntermediateLocalizationAway β c) (M : ℕ)
    {l : ℕ} (F : Fin l → PolynomialRingOverPowerSeries κ m N) (D : Fin l → IntDerivation (PolynomialRingOverPowerSeries κ m N)) (h : PolynomialRingOverPowerSeries κ m N) (hF : ∀ i, φ (F i) = 0)
    (hh : ∀ g, φ g = 0 → h * g ∈ Ideal.span (Set.range F)) (hc : β c ∣ β π ^ M) (hx : β (φ (h * jacobianDet D F)) ∣ β π ^ M)
    (ht : ∀ i, φ (parameter κ N i) ∈ Ideal.span {π}) {ι : Type} (col : ι → Fin N) (hcol : Function.Injective col)
    (hD : ∀ j i, (D j).1 (X (col i)) = 0) :
    SpecHasLogResolutionAfterBlowup B₂ (β π) (fun i => β (φ (X (col i)))) := by
  classical
  let _ := β.toAlgebra
  obtain ⟨r, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (show Algebra.FiniteType B B₂ from hL.ft)
  choose n₀ y₀ hy₀ using fun k => hL.den (f (X k))
  obtain ⟨n, hn⟩ : ∃ n, ∀ k, n₀ k ≤ n := ⟨Finset.univ.sup n₀, fun k => Finset.le_sup (Finset.mem_univ k)⟩
  choose σ hσ using hφ
  choose τ hτ using fun i => Ideal.mem_span_singleton'.1 (ht i)
  have hu : β c ^ (n + 1) * β (φ (h * jacobianDet D F)) * β π ∣ β π ^ (M * (n + 1) + M + 1) := by
    rw [pow_succ (β π), pow_add (β π), pow_mul]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hc _) hx) dvd_rfl
  obtain ⟨u, hu⟩ := hu
  set cu := σ c ^ (n + 1) * (h * jacobianDet D F) * σ π with hcu
  have key := specHasLogResolutionAfterBlowup_of_adjoin_quotients hSpecLogResJacobian hI hT p κ hκ m N (β.comp φ) F D (σ π) (M * (n + 1) + M + 1)
    (Fin.append (fun _ : Fin r => σ c ^ n) (Fin.cons cu fun _ : Fin m => σ π : Fin (m + 1) → _))
    (Fin.append (fun k : Fin r => σ (c ^ (n - n₀ k) * y₀ k))
      (Fin.cons (σ π ^ (M * (n + 1) + M + 1)) fun i : Fin m => parameter κ N i : Fin (m + 1) → _))
    (Fin.append (fun k : Fin r => f (X k)) (Fin.cons u fun i : Fin m => β (τ i) : Fin (m + 1) → _))
    (fun i => by simp [hF]) (fun k => ?_) (fun z => ?_) (fun k => ⟨Fin.natAdd r 0, ?_, by simp⟩)
    ⟨Fin.natAdd r 0, by simp only [Fin.append_right, Fin.cons_zero]; exact ⟨σ c ^ (n + 1) * h * σ π, by rw [hcu]; ring⟩⟩
    (fun i => ⟨Fin.natAdd r i.succ, by simp, by simp⟩) (fun a ha => ?_) col hcol hD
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
    · rw [Fin.append_left]; exact ⟨σ c * (h * jacobianDet D F) * σ π, by rw [hcu]; ring⟩
    · simp
    · simp only [Fin.append_right, Fin.cons_succ]; exact ⟨σ c ^ (n + 1) * (h * jacobianDet D F), by rw [hcu]; ring⟩
  · obtain ⟨j, hj⟩ := hL.ker (φ a) ha
    have h1 := hh (σ c ^ j * a) (by rw [map_mul, map_pow, hσ, hj])
    obtain ⟨w, hw⟩ : cu ∣ ∏ k, (Fin.append (fun _ : Fin r => σ c ^ n)
        (Fin.cons cu fun _ : Fin m => σ π : Fin (m + 1) → _) : Fin (r + (m + 1)) → _) k := by
      have := Finset.dvd_prod_of_mem (Fin.append (fun _ : Fin r => σ c ^ n)
        (Fin.cons cu fun _ : Fin m => σ π : Fin (m + 1) → _) : Fin (r + (m + 1)) → _) (Finset.mem_univ (Fin.natAdd r 0))
      simpa only [Fin.append_right, Fin.cons_zero] using this
    refine ⟨j + 1, ?_⟩
    rw [hw]
    have := Ideal.mul_mem_left _ ((σ c ^ n * (h * jacobianDet D F) * σ π * w) ^ j * (σ c ^ (n + 1) * jacobianDet D F * σ π * w)) h1
    convert this using 1
    rw [hcu]; ring

end QuotientRingLogResolution

theorem specHasLogResolution_of_localization_sub (hI : SpecHasLogResolutionOfRingEquiv.{u}) (hT : SpecHasLogResolutionIffQuotientTorsion.{u}) : SpecHasLogResolutionOfLocalizationSub.{u} := by
  intro hSpecLogResJacobian p _ κ _ _ hκ m N B B₂ _ _ φ hφ β c π hL M l F D h hF hh hc hx ht ι col hcol hD
  exact QuotientRingLogResolution.specHasLogResolutionAfterBlowup_of_jacobian_dvd_pow hSpecLogResJacobian hI hT p κ hκ m N φ hφ β c π hL M F D h hF hh hc hx ht col hcol hD

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
