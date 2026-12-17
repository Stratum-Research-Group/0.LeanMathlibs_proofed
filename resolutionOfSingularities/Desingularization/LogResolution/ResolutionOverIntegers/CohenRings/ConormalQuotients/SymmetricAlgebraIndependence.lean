import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.ConormalQuotientProjective
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SymmetricAlgebraIndependence
open MvPolynomial IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularQuotientLocalFreeness

theorem exists_not_mem_mul_mem_mul_of_mem_sq {R : Type u} [CommRing R] [IsRegularRing R] (J Q : Ideal R) [IsRegularRing (R ⧸ J)] [hQ : Q.IsPrime]
    (hJQ : J ≤ Q) {x : R} (hx : x ∈ J) (hx2 : x ∈ Q ^ 2) : ∃ v ∉ Q, v * x ∈ Q * J := by
  obtain ⟨Q', _, rfl⟩ : ∃ Q' : Ideal (R ⧸ J), ∃ _ : Q'.IsPrime, Q = Q'.comap (Ideal.Quotient.mk J) :=
    ⟨Q.map (Ideal.Quotient.mk J), Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]), by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.2 hJQ]⟩
  have := isRegularLocalRing_localization_quotient_map J Q'
  set Q := Q'.comap (Ideal.Quotient.mk J)
  obtain ⟨s, y, ⟨hy, hli⟩, hJ, -⟩ := kerOfRegularQuotientGeneratedByParameters (Localization.AtPrime Q) (J.map (algebraMap R _))
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hJ ▸ Ideal.mem_map_of_mem (algebraMap R _) hx)
  have h2 : algebraMap R (Localization.AtPrime Q) x ∈ maximalIdeal _ ^ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx2
  have h0 : ∑ l, residue _ (a l) • (maximalIdeal _).toCotangent ⟨y l, hy l⟩ = 0 := by
    have : ∑ l, residue _ (a l) • (maximalIdeal _).toCotangent ⟨y l, hy l⟩ =
        (maximalIdeal _).toCotangent (∑ l, a l • ⟨y l, hy l⟩) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl
    rw [this, Ideal.toCotangent_eq_zero]
    simpa [← ha] using h2
  refine exists_notMem_mul_mem_of_algebraMap_mem_map Q (Q * J) x ?_
  rw [Ideal.map_mul, Localization.AtPrime.map_eq_maximalIdeal, ← ha, hJ]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul
    ((residue_eq_zero_iff _).1 (Fintype.linearIndependent_iff.1 hli _ h0 l)) (Ideal.subset_span ⟨l, rfl⟩)

variable {A : Type u} [CommRing A] {m k : ℕ}

theorem sum_C_mul_mem_of_sum_mul_C_mem_mul_map_sup {ι : Type} [Fintype ι] (I N : Ideal A) (y : ι → A) (e : ι → A)
    (hgen : I ≤ Ideal.span (Set.range y) ⊔ N) (hrel : ∀ c : ι → A, ∑ j, c j * y j ∈ N → ∑ j, e j * c j ∈ I)
    (Q : Ideal (MvPolynomial (Fin m) A)) (hIQ : I.map C ≤ Q) (c : ι → MvPolynomial (Fin m) A)
    (h : ∑ j, c j * C (y j) ∈ Q * I.map C ⊔ N.map C) : ∑ j, C (e j) * c j ∈ Q := by
  classical
  have h1 : ∀ z ∈ Q * I.map C ⊔ N.map (C : A →+* MvPolynomial (Fin m) A),
      ∃ q : ι → MvPolynomial (Fin m) A, (∀ j, q j ∈ Q) ∧ z - ∑ j, q j * C (y j) ∈ N.map C := by
    have hI : ∀ w ∈ I.map (C : A →+* MvPolynomial (Fin m) A), ∃ d : ι → MvPolynomial (Fin m) A,
        w - ∑ j, d j * C (y j) ∈ N.map C := fun w hw => by
      have := Ideal.map_mono (f := (C : A →+* MvPolynomial (Fin m) A)) hgen hw
      rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp] at this
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 this
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
      exact ⟨d, by simpa using hb⟩
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    refine Submodule.mul_induction_on (C := fun a => ∃ q : ι → MvPolynomial (Fin m) A, (∀ j, q j ∈ Q) ∧
      a - ∑ j, q j * C (y j) ∈ N.map C) ha (fun q hq w hw => ?_) (fun _ _ ⟨q, h1, h2⟩ ⟨q', h1', h2'⟩ => ?_) |>.imp
        fun q hq => ⟨hq.1, by have := add_mem hq.2 hb; convert this using 1; ring⟩
    · obtain ⟨d, hd⟩ := hI w hw
      refine ⟨fun j => q * d j, fun j => Q.mul_mem_right _ hq, ?_⟩
      have := Ideal.mul_mem_left _ q hd
      simpa [mul_sub, Finset.mul_sum, mul_assoc] using this
    · refine ⟨q + q', fun j => add_mem (h1 j) (h1' j), ?_⟩
      have := add_mem h2 h2'
      convert this using 1
      simp [add_mul, Finset.sum_add_distrib]; ring
  obtain ⟨q, hq, hz⟩ := h1 _ h
  have h2 : ∑ j, C (e j) * (c j - q j) ∈ I.map (C : A →+* MvPolynomial (Fin m) A) := by
    refine mem_map_C_iff.2 fun d => ?_
    have := hrel (fun j => coeff d (c j - q j)) (by
      have := mem_map_C_iff.1 hz d
      rw [← Finset.sum_sub_distrib, coeff_sum] at this
      convert this using 2 with j
      rw [← sub_mul, mul_comm _ (C _), coeff_C_mul, mul_comm])
    simpa [coeff_sum, coeff_C_mul] using this
  have := add_mem (hIQ h2) (Q.sum_mem (t := Finset.univ) fun j _ => Q.mul_mem_left (C (e j)) (hq j))
  simpa [← Finset.sum_add_distrib, mul_sub] using this

theorem add_sum_mul_mem_sq_of_idempotent_mod_sq {B : Type u} [CommRing B] (Q : Ideal B) (e : Fin m → Fin m → B) (Z n b : Fin m → B) (x : B)
    (h1 : ∀ l, b l - ∑ j, e l j * b j ∈ Q) (hg : ∀ i, Z i - ∑ j, e j i * Z j ∈ Q)
    (hE : ∀ i s, ∑ j, e i j * e j s - e i s ∈ Q ^ 2)
    (h : x + ∑ j, b j * (∑ i, e i j * (n i - Z i) + Z j) ∈ Q ^ 2) : x + ∑ i, (∑ j, e i j * b j) * n i ∈ Q ^ 2 := by
  have ha : ∑ j, (b j - ∑ s, e j s * b s) * (Z j - ∑ i, e i j * Z i) ∈ Q ^ 2 :=
    Ideal.sum_mem _ fun j _ => by rw [sq]; exact Ideal.mul_mem_mul (h1 j) (hg j)
  have hb : ∑ s, ∑ i, b s * Z i * (∑ j, e i j * e j s - e i s) ∈ Q ^ 2 :=
    Ideal.sum_mem _ fun s _ => Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hE i s)
  have e0 : ∑ j, (∑ s, e j s * b s) * Z j = ∑ s, ∑ i, b s * Z i * e i s := by
    simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e1 : ∑ j, (∑ s, e j s * b s) * ∑ i, e i j * Z i = ∑ s, ∑ i, b s * Z i * ∑ j, e i j * e j s := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ i, (∑ j, e i j * b j) * n i = ∑ j, b j * ∑ i, e i j * n i := by
    simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have := add_mem (sub_mem h ha) hb
  simp only [mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, e0, e1] at this
  rw [e2]; convert this using 1; ring

set_option maxHeartbeats 800000 in
theorem coeffs_mem_of_sum_mem_sq [IsRegularRing A] (I : Ideal A) [IsRegularRing (A ⧸ I)] (FF : Fin k → A) (n : Fin m → A)
    (E : Matrix (Fin m) (Fin m) A) (hF : ∀ j, FF j ∈ I) (hn : ∀ j, n j ∈ I)
    (hgen : I ≤ Ideal.span (Set.range n) ⊔ I ^ 2 ⊔ Ideal.span (Set.range FF))
    (ψ : I.Cotangent →ₗ[A ⧸ I] (Fin k → A ⧸ I)) (hψ : ∀ j, ψ (I.toCotangent ⟨FF j, hF j⟩) = Pi.single j 1)
    (hE : ∀ i j, (E * E - E) i j ∈ I ^ 2)
    (hrel : ∀ c : Fin m → A, ∑ j, c j * n j ∈ I ^ 2 ⊔ Ideal.span (Set.range FF) → ∀ i, ∑ j, E i j * c j ∈ I)
    (Q : Ideal (MvPolynomial (Fin m) A)) [hQ : Q.IsPrime] (hIQ : I.map C ≤ Q) (hg : ∀ i, X i - ∑ j, C (E j i) * X j ∈ Q)
    (c : Fin k → MvPolynomial (Fin m) A) (b : Fin m → MvPolynomial (Fin m) A)
    (h : ∑ i, c i * C (FF i) + ∑ j, b j * (∑ i, C (E i j) * (C (n i) - X i) + X j) ∈ Q ^ 2) :
    (∀ i, c i ∈ Q) ∧ ∀ j, b j ∈ Q := by
  classical
  have : IsRegularRing (MvPolynomial (Fin m) A ⧸ I.map C) :=
    IsRegularRing.of_ringEquiv (quotientEquivQuotientMvPolynomial (σ := Fin m) I).toRingEquiv
  have hC : ∀ {a}, a ∈ I → (C a : MvPolynomial (Fin m) A) ∈ Q := fun ha => hIQ (Ideal.mem_map_of_mem _ ha)
  have hC2 : ∀ {a}, a ∈ I ^ 2 → (C a : MvPolynomial (Fin m) A) ∈ Q ^ 2 := fun ha =>
    Ideal.pow_right_mono hIQ 2 (Ideal.map_pow C I 2 ▸ Ideal.mem_map_of_mem _ ha)
  have hfe : ∀ j, (∑ i, C (E i j) * (C (n i) - X i) + X j : MvPolynomial (Fin m) A) =
      ∑ i, C (E i j) * C (n i) + (X j - ∑ i, C (E i j) * X i) := fun j => by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have hf : ∀ j, (∑ i, C (E i j) * (C (n i) - X i) + X j : MvPolynomial (Fin m) A) ∈ Q := fun j => by
    rw [hfe]; exact add_mem (Q.sum_mem fun i _ => Q.mul_mem_left _ (hC (hn i))) (hg j)
  have h1 : ∀ l, b l - ∑ j, C (E l j) * b j ∈ Q := fun l => by
    have hd : ∀ z ∈ Q ^ 2, pderiv l z ∈ Q := fun z hz => by
      rw [sq] at hz
      refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
      rw [Derivation.leibniz]; exact add_mem (Q.mul_mem_right _ hx) (Q.mul_mem_right _ hy)
    have := hd _ h
    simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at this
    have h3 := sub_mem (sub_mem this (Q.sum_mem (t := Finset.univ) fun i _ => Q.mul_mem_right (pderiv l (c i)) (hC (hF i))))
      (Q.sum_mem (t := Finset.univ) fun j _ => Q.mul_mem_right (pderiv l (b j)) (hf j))
    convert h3 using 1
    simp [pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_comm]
    ring
  have h2 : ∑ i, c i * C (FF i) + ∑ i, (∑ j, C (E i j) * b j) * C (n i) ∈ Q ^ 2 := by
    exact add_sum_mul_mem_sq_of_idempotent_mod_sq Q (fun i j => C (E i j)) X (fun i => C (n i)) b _ h1 hg (fun i s => by
      simpa [Matrix.mul_apply] using hC2 (hE i s)) h
  have hFI : ∀ c : Fin k → MvPolynomial (Fin m) A, ∑ i, c i * C (FF i) ∈ I.map (C : A →+* _) := fun c =>
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hF i))
  obtain ⟨v, hv, hv2⟩ := exists_not_mem_mul_mem_mul_of_mem_sq (I.map C) Q hIQ (add_mem (hFI c)
    (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hn i)))) h2
  have hb : ∀ l, b l ∈ Q := fun l => by
    have h3 := sum_C_mul_mem_of_sum_mul_C_mem_mul_map_sup I (I ^ 2 ⊔ Ideal.span (Set.range FF)) n (E l) (by rwa [← sup_assoc]) (fun c hc => hrel c hc l) Q hIQ
      (fun i => v * ∑ j, C (E i j) * b j) (by
        have hN : v * ∑ i, c i * C (FF i) ∈ (I ^ 2 ⊔ Ideal.span (Set.range FF)).map (C : A →+* MvPolynomial (Fin m) A) :=
          Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
            (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))))
        have := sub_mem (Ideal.mem_sup_left hv2) (Ideal.mem_sup_right (S := Q * I.map C) hN)
        rw [mul_add, add_sub_cancel_left, Finset.mul_sum] at this
        simpa only [mul_assoc] using this)
    have h4 : v * ∑ i, C (E l i) * ∑ j, C (E i j) * b j ∈ Q := by
      simpa [Finset.mul_sum, mul_left_comm] using h3
    have h5 := add_mem (add_mem (h1 l) (Q.sum_mem (t := Finset.univ) fun i _ => Q.mul_mem_left (C (E l i)) (h1 i)))
      ((hQ.mem_or_mem h4).resolve_left hv)
    simpa [mul_sub] using h5
  refine ⟨fun l => ?_, hb⟩
  obtain ⟨w, hw, hw2⟩ := exists_not_mem_mul_mem_mul_of_mem_sq (I.map C) Q hIQ (hFI c)
    ((Submodule.add_mem_iff_left _ (Ideal.sum_mem _ fun j _ => by rw [sq]; exact Ideal.mul_mem_mul (hb j) (hf j))).1 h)
  choose e he using fun j => Ideal.Quotient.mk_surjective (ψ (I.toCotangent ⟨n j, hn j⟩) l)
  have h6 := sum_C_mul_mem_of_sum_mul_C_mem_mul_map_sup I (I ^ 2) (Sum.elim FF n) (Sum.elim (Pi.single l 1) e)
    (by rw [Set.Sum.elim_range, Ideal.span_union]; refine hgen.trans ?_
        exact sup_le (sup_le (le_sup_right.trans le_sup_left) le_sup_right) (le_sup_left.trans le_sup_left))
    (fun d hd => by
      have h0 : I.toCotangent (∑ i, d (Sum.inl i) • ⟨FF i, hF i⟩ + ∑ j, d (Sum.inr j) • ⟨n j, hn j⟩) = 0 :=
        (Ideal.toCotangent_eq_zero _ _).2 (by simpa using hd)
      have h7 := congrArg (fun z => ψ z l) h0
      have sm : ∀ (a : A) (z : I), ψ (I.toCotangent (a • z)) = Ideal.Quotient.mk I a • ψ (I.toCotangent z) :=
        fun a z => by rw [map_smul, ← ψ.map_smul]; rfl
      simp only [map_add, map_sum, sm, hψ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← he, map_zero,
        Pi.zero_apply] at h7
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← h7]
      simp [Pi.single_apply, mul_comm, eq_comm])
    Q hIQ (Sum.elim (fun i => w * c i) 0)
    (by simpa [Finset.mul_sum, mul_assoc] using Ideal.mem_sup_left (T := (I ^ 2).map C) hw2)
  exact (hQ.mem_or_mem (by simpa [Pi.single_apply, apply_ite] using h6)).resolve_left hw

noncomputable def equivMvPolynomial (Λ : Type u) [CommRing Λ] (r N₀ m' : ℕ) :
    PresentationRing Λ r (N₀ + m') ≃ₐ[Λ] MvPolynomial (Fin m') (PresentationRing Λ r N₀) :=
  (renameEquiv Λ (((Equiv.refl (Fin r)).sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumComm _ _)))).trans (sumAlgEquiv Λ (Fin m') (Fin r ⊕ Fin N₀))
theorem equivMvPolynomial_symInclusion {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ} (a : PresentationRing Λ r N₀) :
    equivMvPolynomial Λ r N₀ m' (symInclusion (m' := m') a) = C a := by
  have : ((equivMvPolynomial Λ r N₀ m').toAlgHom.comp symInclusion) = IsScalarTower.toAlgHom Λ _ _ := by
    ext (i | i) : 1 <;> simp [equivMvPolynomial, symInclusion, sumAlgEquiv_X_inr]
  exact DFunLike.congr_fun this a
theorem equivMvPolynomial_symVar {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ} (j : Fin m') : equivMvPolynomial Λ r N₀ m' (symVar j) = X j := by
  simp [equivMvPolynomial, symVar, sumAlgEquiv_X_inl]
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SymmetricAlgebraIndependence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open MvPolynomial IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SymmetricAlgebraIndependence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularQuotientLocalFreeness

theorem symmetricAlgebraFamilyIndepModSq : SymmetricAlgebraFamilyIndepModSq.{u} := by
  intro Λ _ r N₀ m' k II FF n E hR hIdealLeMaximal _ hF hn hgen hind hE _ hrel 𝔔 h𝔔 hle
  obtain ⟨-, ψ, hψ⟩ := ConormalProjectivity.conormalQuotientByIndependentFamilyProjective _ II k FF hF hR hIdealLeMaximal hind
  set e := equivMvPolynomial Λ r N₀ m'
  let Q := 𝔔.comap (e.symm : MvPolynomial (Fin m') (PresentationRing Λ r N₀) →+* PresentationRing Λ r (N₀ + m'))
  have hQ : ∀ x, e x ∈ Q ↔ x ∈ 𝔔 := fun x => by simp [Q]
  have hI : ∀ a ∈ II, symInclusion (m' := m') a ∈ 𝔔 := fun a ha => hle (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
  have hg : ∀ i, symVar i - ∑ j, symInclusion (m' := m') (E j i) * symVar j ∈ 𝔔 := fun i =>
    hle (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
  set y : Fin (k + m') → PresentationRing Λ r (N₀ + m') := Fin.append (fun i => symInclusion (m' := m') (FF i)) (symGenerator n E) with hy
  have key : ∀ c : Fin (k + m') → PresentationRing Λ r (N₀ + m'), ∑ j, c j * y j ∈ 𝔔 ^ 2 → ∀ j, c j ∈ 𝔔 := fun c hc => by
    have h2 : e (∑ j, c j * y j) ∈ Q ^ 2 := by
      have := Ideal.mem_map_of_mem e.toRingEquiv.toRingHom hc
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => (hQ x).2 hx) 2 this
    have := coeffs_mem_of_sum_mem_sq II FF n E hF hn hgen ψ hψ hE hrel Q
      (Ideal.map_le_iff_le_comap.2 fun a ha => by simpa [e, equivMvPolynomial_symInclusion] using (hQ _).2 (hI a ha))
      (fun i => by simpa [e, equivMvPolynomial_symInclusion, equivMvPolynomial_symVar] using (hQ _).2 (hg i))
      (fun i => e (c (Fin.castAdd m' i))) (fun j => e (c (Fin.natAdd k j)))
      (by simpa [Fin.sum_univ_add, hy, symGenerator, e, equivMvPolynomial_symInclusion, equivMvPolynomial_symVar] using h2)
    exact fun j => Fin.addCases (fun i => (hQ _).1 (this.1 i)) (fun i => (hQ _).1 (this.2 i)) j
  have hyQ : ∀ j, y j ∈ 𝔔 := fun j => Fin.addCases (fun i => by simpa [hy] using hI _ (hF i)) (fun j => by
    have := add_mem (𝔔.sum_mem (t := Finset.univ) fun i _ => 𝔔.mul_mem_left (symInclusion (m' := m') (E i j)) (hI _ (hn i))) (hg j)
    rw [hy, Fin.append_right, symGenerator]
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib]; ring) j
  refine ⟨fun j => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔔 _).2 (hyQ j), fun c hc j => ?_⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔔.primeCompl c
  choose a ha using hd
  have h1 : algebraMap _ (Localization.AtPrime 𝔔) (∑ j, a j * y j) ∈ (𝔔 ^ 2).map (algebraMap _ _) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have := Ideal.mul_mem_left _ (algebraMap _ _ (d : PresentationRing Λ r (N₀ + m'))) hc
    simpa [ha, Algebra.smul_def, Finset.mul_sum, mul_assoc] using this
  obtain ⟨v, hv, hv2⟩ := exists_notMem_mul_mem_of_algebraMap_mem_map 𝔔 _ _ h1
  have h2 := (h𝔔.mem_or_mem (key (fun j => v * a j) (by simpa [Finset.mul_sum, mul_assoc] using hv2) j)).resolve_left hv
  have h3 := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔔) 𝔔 _).2 h2
  rw [ha, Algebra.smul_def] at h3
  exact ((maximalIdeal.isMaximal _).isPrime.mem_or_mem h3).resolve_left
    fun h => d.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔔 _).1 h)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
