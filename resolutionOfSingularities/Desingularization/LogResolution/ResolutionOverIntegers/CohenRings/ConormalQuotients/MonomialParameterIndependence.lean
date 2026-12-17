import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.SymmetricAlgebraRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.RegularSystemOfParametersPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.CotangentIndependence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras IsLocalRing
universe u

section
variable {P : Type*} [CommRing P] {A : Type*} [CommRing A] [Algebra A P]

lemma derivation_apply_mem_of_mem_sq (D : Derivation A P P) (Q : Ideal P) {x : P} (hx : x ∈ Q ^ 2) : D x ∈ Q := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hy) (Ideal.mul_mem_right _ _ hz)
  · rw [map_add]; exact Ideal.add_mem _ hy hz

lemma exists_mul_mem_of_mem_map_localization (Q : Ideal P) [Q.IsPrime] (J : Ideal P) {x : P}
    (hx : algebraMap P (Localization.AtPrime Q) x ∈ J.map (algebraMap P (Localization.AtPrime Q))) :
    ∃ u, u ∉ Q ∧ u * x ∈ J := by
  rw [IsLocalization.mem_map_algebraMap_iff Q.primeCompl] at hx
  obtain ⟨⟨y, s⟩, hys⟩ := hx
  rw [← map_mul, IsLocalization.eq_iff_exists Q.primeCompl] at hys
  obtain ⟨c, hc⟩ := hys
  refine ⟨(c : P) * s, Q.primeCompl.mul_mem c.2 s.2, ?_⟩
  have : (c : P) * s * x = c * y := by rw [← hc]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ y.2

theorem independentInCotangentSpace_of_derivation (Q : Ideal P) [Q.IsPrime] {k : ℕ} (a : Fin k → P) (ha : ∀ j, a j ∈ Q)
    (D : Fin k → Derivation A P P) (hoff : ∀ i j, i ≠ j → D i (a j) ∈ Q) (hdiag : ∀ i, D i (a i) ∉ Q) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun j => algebraMap P (Localization.AtPrime Q) (a j)) := by
  have hmem : ∀ x ∈ Q, algebraMap P (Localization.AtPrime Q) x ∈ maximalIdeal (Localization.AtPrime Q) :=
    fun x hx => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q x).2 hx
  refine ⟨fun j => hmem _ (ha j), fun c hc => ?_⟩
  obtain ⟨S, hS⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ c
  choose b hb using fun j => hS j (Finset.mem_univ j)
  have hsum : algebraMap P (Localization.AtPrime Q) (∑ j, b j * a j) ∈
      (Q ^ 2).map (algebraMap P (Localization.AtPrime Q)) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have : algebraMap P (Localization.AtPrime Q) (∑ j, b j * a j) =
        algebraMap P (Localization.AtPrime Q) S * ∑ j, c j * algebraMap P _ (a j) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hb j, Algebra.smul_def]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hc
  obtain ⟨u, hu, huw⟩ := exists_mul_mem_of_mem_map_localization Q _ hsum
  have hw : (∑ j, b j * a j) ∈ Q := Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (ha j)
  intro i
  have h1 : D i (∑ j, b j * a j) ∈ Q := by
    have h0 := derivation_apply_mem_of_mem_sq (D i) Q huw
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have h0' : u * D i (∑ j, b j * a j) ∈ Q := by
      have := Ideal.sub_mem _ h0 (Ideal.mul_mem_right (D i u) Q hw)
      simpa using this
    exact ((Ideal.IsPrime.mem_or_mem inferInstance h0').resolve_left hu)
  have h2 : D i (∑ j, b j * a j) - b i * D i (a i) ∈ Q := by
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hrest : ∑ j ∈ Finset.univ.erase i, D i (b j * a j) ∈ Q := by
      refine Ideal.sum_mem _ fun j hj => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hoff i j (Finset.ne_of_mem_erase hj).symm))
        (Ideal.mul_mem_right _ _ (ha j))
    have : b i * D i (a i) + a i * D i (b i) + ∑ j ∈ Finset.univ.erase i, D i (b j * a j) - b i * D i (a i) =
        a i * D i (b i) + ∑ j ∈ Finset.univ.erase i, D i (b j * a j) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ha i)) hrest
  have h3 : b i * D i (a i) ∈ Q := by simpa using Ideal.sub_mem _ h1 h2
  have hbi : b i ∈ Q := (Ideal.IsPrime.mem_or_mem inferInstance h3).resolve_right (hdiag i)
  have hbm := hmem _ hbi
  rw [hb i, Algebra.smul_def] at hbm
  rw [mem_maximalIdeal, mem_nonunits_iff] at hbm ⊢
  intro hci
  exact hbm ((IsLocalization.map_units (Localization.AtPrime Q) S).mul hci)

theorem independentInCotangentSpace_of_isLocalHom {R R' : Type*} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (f : R →+* R')
    [IsLocalHom f] {k : ℕ} (a : Fin k → R) (ha : ∀ j, a j ∈ maximalIdeal R)
    (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun j => f (a j))) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace a := by
  refine ⟨ha, fun c hc => ?_⟩
  have hmap : ∀ x ∈ maximalIdeal R, f x ∈ maximalIdeal R' := fun x hx =>
    (map_mem_nonunits_iff f x).2 hx
  have hc' : (∑ j, f (c j) * f (a j)) ∈ maximalIdeal R' ^ 2 := by
    have : Ideal.map f (maximalIdeal R ^ 2) ≤ maximalIdeal R' ^ 2 := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hmap) 2
    have h := this (Ideal.mem_map_of_mem f hc)
    simpa [map_sum, map_mul] using h
  intro j
  have := hf.2 (fun j => f (c j)) hc' j
  exact (map_mem_nonunits_iff f (c j)).1 this

end

section
variable {Λ : Type u} [CommRing Λ]

lemma monomialParameterFamily_apply {r N m : ℕ} (p : ℕ) (α : Fin r → ℕ) (t : Fin m → Λ) (y₀ : Fin N) (y' : Fin m → Fin N)
    (j : Fin (1 + m)) :
    monomialParameterFamily p α t (MvPolynomial.X (Sum.inr y₀) : PresentationRing Λ r N) (fun l => MvPolynomial.X (Sum.inr (y' l))) j =
      MvPolynomial.C (Fin.append ![(p : Λ)] t j) - monomialX α * MvPolynomial.X (Sum.inr (Fin.append ![y₀] y' j)) := by
  refine Fin.addCases (fun j0 => ?_) (fun l => ?_) j
  · have : j0 = 0 := Subsingleton.elim _ _
    subst this
    simp [monomialParameterFamily, Fin.append_left]
  · simp [monomialParameterFamily, Fin.append_right]

lemma pderiv_monomialX_inr {r N : ℕ} (α : Fin r → ℕ) (y : Fin N) :
    MvPolynomial.pderiv (Sum.inr y) (monomialX (Λ := Λ) (N := N) α) = 0 := by
  classical
  unfold monomialX
  refine Finset.prod_induction _ (fun x => MvPolynomial.pderiv (Sum.inr y) x = 0) (fun a b ha hb => ?_) ?_
    (fun i _ => ?_)
  · rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  · exact MvPolynomial.pderiv_one
  · rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_apply, if_neg Sum.inl_ne_inr, smul_zero, smul_zero]

lemma pderiv_monomialParameterFamily {r N m : ℕ} (p : ℕ) (α : Fin r → ℕ) (t : Fin m → Λ) (y₀ : Fin N) (y' : Fin m → Fin N)
    (hinj : Function.Injective (Fin.append ![y₀] y' : Fin (1 + m) → Fin N)) (i j : Fin (1 + m)) :
    MvPolynomial.pderiv (Sum.inr (Fin.append ![y₀] y' i))
      (monomialParameterFamily p α t (MvPolynomial.X (Sum.inr y₀) : PresentationRing Λ r N) (fun l => MvPolynomial.X (Sum.inr (y' l))) j) =
      if i = j then -monomialX α else 0 := by
  classical
  rw [monomialParameterFamily_apply, map_sub, MvPolynomial.pderiv_C, Derivation.leibniz, pderiv_monomialX_inr, MvPolynomial.pderiv_X,
    Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · have : (Sum.inr (Fin.append ![y₀] y' j) : Fin r ⊕ Fin N) ≠ Sum.inr (Fin.append ![y₀] y' i) :=
      fun e => h (hinj (Sum.inr_injective e)).symm
    rw [if_neg this, if_neg h]; simp

theorem isRegularLocalRing_and_isPartOfRegularSystemOfParameters {m : ℕ} [IsLocalRing Λ] [IsNoetherianRing Λ] (p : Λ) (t : Fin m → Λ)
    (hmax : maximalIdeal Λ = Ideal.span (insert p (Set.range t)))
    (hdim : ringKrullDim Λ = ((m + 1 : ℕ) : WithBot ℕ∞)) :
    Ideal.span (Set.range (Fin.append ![p] t)) = maximalIdeal Λ ∧ IsRegularLocalRing Λ ∧
      IsPartOfRegularSystemOfParameters (Fin.append ![p] t) := by
  have hspan : Ideal.span (Set.range (Fin.append ![p] t)) = maximalIdeal Λ := by
    rw [hmax]; congr 1
    ext x; simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.addCases (fun j0 => ?_) (fun l => ?_) j
      · left; have : j0 = 0 := Subsingleton.elim _ _
        subst this; simp [Fin.append_left]
      · right; exact ⟨l, by simp [Fin.append_right]⟩
    · rintro (rfl | ⟨l, rfl⟩)
      · exact ⟨Fin.castAdd m 0, by simp [Fin.append_left]⟩
      · exact ⟨Fin.natAdd 1 l, by simp [Fin.append_right]⟩
  have hreg : IsRegularLocalRing Λ := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← hspan, hdim]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := Λ) (Set.finite_range (Fin.append ![p] t))
    have h2 : (Set.range (Fin.append ![p] t)).ncard ≤ 1 + m := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have : (Ideal.span (Set.range (Fin.append ![p] t))).spanFinrank ≤ m + 1 := by
      exact (h1.trans h2).trans (le_of_eq (Nat.add_comm 1 m))
    exact_mod_cast this
  refine ⟨hspan, hreg, ?_⟩
  have hm : ∀ l, Fin.append ![p] t l ∈ maximalIdeal Λ := fun l => hspan ▸ Ideal.subset_span ⟨l, rfl⟩
  refine ⟨hm, ?_⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rintro z -
    obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ z
    have key : ∀ y, y ∈ Ideal.span (Set.range (Fin.append ![p] t)) → ∀ (hy : y ∈ maximalIdeal Λ),
        (maximalIdeal Λ).toCotangent ⟨y, hy⟩ ∈ Submodule.span (ResidueField Λ)
          (Set.range fun l => (maximalIdeal Λ).toCotangent ⟨_, hm l⟩) := by
      intro y hy'
      induction hy' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        intro _; exact Submodule.subset_span ⟨l, rfl⟩
      | zero =>
        intro h0
        have : (⟨0, h0⟩ : maximalIdeal Λ) = 0 := rfl
        rw [this, map_zero]; exact Submodule.zero_mem _
      | add x y hx hy ihx ihy =>
        intro h
        have e : (⟨x + y, h⟩ : maximalIdeal Λ) = ⟨x, hspan ▸ hx⟩ + ⟨y, hspan ▸ hy⟩ := rfl
        rw [e, map_add]; exact Submodule.add_mem _ (ihx _) (ihy _)
      | smul a x hx ihx =>
        intro h
        have e : (⟨a • x, h⟩ : maximalIdeal Λ) = a • ⟨x, hspan ▸ hx⟩ := rfl
        rw [e, map_smul]; exact Submodule.smul_of_tower_mem _ a (ihx _)
    exact key y (hspan ▸ hy) hy
  · have h := (IsRegularLocalRing.iff_finrank_cotangentSpace Λ).1 hreg
    rw [hdim] at h
    have h' : Module.finrank (ResidueField Λ) (CotangentSpace Λ) = m + 1 := by exact_mod_cast h
    rw [Fintype.card_fin]
    change _ = Module.finrank (ResidueField Λ) (CotangentSpace Λ)
    rw [h']; omega

theorem independentInCotangentSpace_C_of_mem_prime {r N m : ℕ} [IsLocalRing Λ] [IsNoetherianRing Λ] (p : Λ) (t : Fin m → Λ)
    (hmax : maximalIdeal Λ = Ideal.span (insert p (Set.range t)))
    (hdim : ringKrullDim Λ = ((m + 1 : ℕ) : WithBot ℕ∞)) (Q : Ideal (PresentationRing Λ r N)) [Q.IsPrime]
    (hQ : ∀ j, (MvPolynomial.C (Fin.append ![p] t j) : PresentationRing Λ r N) ∈ Q) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun j => algebraMap (PresentationRing Λ r N) (Localization.AtPrime Q)
      (MvPolynomial.C (Fin.append ![p] t j))) := by
  obtain ⟨hspan, hreg, hrsp⟩ := isRegularLocalRing_and_isPartOfRegularSystemOfParameters p t hmax hdim
  have hQComapMaximal : Q.comap (MvPolynomial.C : Λ →+* PresentationRing Λ r N) = maximalIdeal Λ := by
    symm
    refine (maximalIdeal.isMaximal Λ).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hQ j
  let e : Λ ≃ₐ[Λ] Localization.AtPrime (maximalIdeal Λ) := IsLocalization.atUnits Λ (maximalIdeal Λ).primeCompl
    (by
      intro x hx
      rw [IsUnit.mem_submonoid_iff]
      by_contra h
      exact hx ((mem_maximalIdeal x).2 (mem_nonunits_iff.2 h)))
  have hreg' : IsRegularLocalRing (Localization.AtPrime (maximalIdeal Λ)) :=
    IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  have hrsp' : IsPartOfRegularSystemOfParameters (fun l => algebraMap Λ (Localization.AtPrime (maximalIdeal Λ)) (Fin.append ![p] t l)) := by
    have := RegularParametersOfPolynomialRing.isPartOfRegularSystemOfParameters_map_ringEquiv e.toRingEquiv _ hrsp
    convert this using 2 with l
    exact (e.commutes _).symm
  let φ : PresentationRing Λ r N ≃+* MvPolynomial (Fin (r + N)) Λ :=
    (MvPolynomial.renameEquiv Λ finSumFinEquiv).toRingEquiv
  have hφC : ∀ x : Λ, φ (MvPolynomial.C x) = MvPolynomial.C x := fun x => by
    simp [φ, MvPolynomial.rename_C]
  let Q'' : Ideal (MvPolynomial (Fin (r + N)) Λ) := Q.comap (φ.symm : MvPolynomial (Fin (r + N)) Λ →+* PresentationRing Λ r N)
  have hQ'' : Q''.comap MvPolynomial.C = maximalIdeal Λ := by
    rw [← hQComapMaximal]; ext x
    simp only [Q'', Ideal.mem_comap]
    have : φ.symm (MvPolynomial.C x) = MvPolynomial.C x := by rw [RingEquiv.symm_apply_eq, hφC]
    change φ.symm (MvPolynomial.C x) ∈ Q ↔ _
    rw [this]
  obtain ⟨hr1, hp1⟩ := RegularParametersOfPolynomialRing.isRegularLocalRing_mvPolynomial_and_parameters (r + N) Λ (maximalIdeal Λ) Q'' (1 + m) (Fin.append ![p] t) hQ'' hreg' hrsp'
  have := RegularParametersOfPolynomialRing.isRegularLocalRing_and_parameters_of_ringEquiv φ Q Q'' rfl (fun l => (MvPolynomial.C (Fin.append ![p] t l) : PresentationRing Λ r N))
    ⟨hr1, by simpa only [hφC] using hp1⟩
  exact (RegularParametersOfPolynomialRing.isPartOfRegularSystemOfParameters_iff _).1 this.2

theorem independentInCotangentSpace_monomialParameterFamily [IsLocalRing Λ] [IsNoetherianRing Λ] {m : ℕ} (p₀ : ℕ) (t : Fin m → Λ)
    (hmax : maximalIdeal Λ = Ideal.span (insert (p₀ : Λ) (Set.range t)))
    (hdim : ringKrullDim Λ = ((m + 1 : ℕ) : WithBot ℕ∞)) (r N : ℕ) (α : Fin r → ℕ) (y₀ : Fin N)
    (y' : Fin m → Fin N) (hinj : Function.Injective (Fin.append ![y₀] y' : Fin (1 + m) → Fin N))
    (Q : Ideal (PresentationRing Λ r N)) [Q.IsPrime]
    (hQ : ∀ k, monomialParameterFamily p₀ α t (MvPolynomial.X (Sum.inr y₀)) (fun l => MvPolynomial.X (Sum.inr (y' l))) k ∈ Q) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun k => algebraMap (PresentationRing Λ r N) (Localization.AtPrime Q)
      (monomialParameterFamily p₀ α t (MvPolynomial.X (Sum.inr y₀)) (fun l => MvPolynomial.X (Sum.inr (y' l))) k)) := by
  classical
  by_cases hX : monomialX (Λ := Λ) (N := N) α ∈ Q
  · have hX' : ∏ i, (MvPolynomial.X (Sum.inl i) : PresentationRing Λ r N) ^ α i ∈ Q := hX
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 hX'
    have hα : α i ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hi
      exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 hi)
    have hXi : (MvPolynomial.X (Sum.inl i) : PresentationRing Λ r N) ∈ Q := Ideal.IsPrime.mem_of_pow_mem inferInstance _ hi
    have hconst : ∀ j, (MvPolynomial.C (Fin.append ![(p₀ : Λ)] t j) : PresentationRing Λ r N) ∈ Q := fun j => by
      have h1 := hQ j
      rw [monomialParameterFamily_apply] at h1
      have h2 := Q.add_mem h1 (Q.mul_mem_right (MvPolynomial.X (Sum.inr (Fin.append ![y₀] y' j))) hX)
      rwa [sub_add_cancel] at h2
    let ev : PresentationRing Λ r N →ₐ[Λ] PresentationRing Λ r N :=
      MvPolynomial.aeval (fun v : Fin r ⊕ Fin N => if v = Sum.inl i then (0 : PresentationRing Λ r N) else MvPolynomial.X v)
    let J : Ideal (PresentationRing Λ r N) := Ideal.span {MvPolynomial.X (Sum.inl i)}
    have hJQ : J ≤ Q := by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hXi
    have hmk : (Ideal.Quotient.mkₐ Λ J).comp ev = Ideal.Quotient.mkₐ Λ J := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, ev, MvPolynomial.aeval_X]
      split_ifs with hv
      · subst hv
        rw [map_zero, eq_comm, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      · rfl
    have hdiff : ∀ x, ev x - x ∈ Q := fun x => by
      apply hJQ
      rw [← Ideal.Quotient.eq]
      have := congrArg (fun g => g x) hmk
      simpa using this
    have hevQ : Q = Q.comap ev.toRingHom := by
      ext x
      change x ∈ Q ↔ ev x ∈ Q
      constructor
      · intro hx; simpa using Q.add_mem (hdiff x) hx
      · intro hx; simpa using Q.sub_mem hx (hdiff x)
    have hevC : ∀ c : Λ, ev (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
      simp [ev]
    have hevX : ev (monomialX α) = 0 := by
      unfold monomialX
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [map_pow, MvPolynomial.aeval_X, if_pos rfl, zero_pow hα])
    refine independentInCotangentSpace_of_isLocalHom (Localization.localRingHom Q Q ev.toRingHom hevQ) _
      (fun j => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).2 (hQ j)) ?_
    have hc := independentInCotangentSpace_C_of_mem_prime (r := r) (N := N) (p₀ : Λ) t hmax hdim Q hconst
    convert hc using 2 with j
    rw [Localization.localRingHom_to_map]
    congr 1
    change ev _ = _
    rw [monomialParameterFamily_apply, map_sub, map_mul, hevX, zero_mul, sub_zero, hevC]
  · exact independentInCotangentSpace_of_derivation Q _ hQ (fun i => MvPolynomial.pderiv (Sum.inr (Fin.append ![y₀] y' i)))
      (fun i j h => by rw [pderiv_monomialParameterFamily p₀ α t y₀ y' hinj, if_neg h]; exact Q.zero_mem)
      (fun i => by
        rw [pderiv_monomialParameterFamily p₀ α t y₀ y' hinj, if_pos rfl]
        exact fun h => hX (by simpa using h))

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.CotangentIndependence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc IsLocalRing
universe v

theorem monomialParameterFamilyIndepModSq (Λ : Type v) [CommRing Λ] [IsLocalRing Λ] {κ : Type v} [Field κ] {p₀ : ℕ} [Fact p₀.Prime]
    [CharP κ p₀] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red s t φ) : MonomialParameterFamilyIndepModSq Λ hB := by
  intro r N α y₀ y' hinj Q _ hQ
  have := hB.noeth
  exact CotangentIndependence.independentInCotangentSpace_monomialParameterFamily p₀ t hB.maxl hB.dim r N α y₀ y' hinj Q hQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
