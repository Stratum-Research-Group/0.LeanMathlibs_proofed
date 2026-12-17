import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedAndNormalProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicIndependence
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.aeval_finCons {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {n : ℕ} (x : B) (b : Fin n → B)
    (P : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial.aeval (Fin.cons x b : Fin (n + 1) → B) P =
      Polynomial.eval₂ (MvPolynomial.aeval b).toRingHom x (MvPolynomial.finSuccEquiv k n P) := by
  have key : (MvPolynomial.aeval (Fin.cons x b : Fin (n + 1) → B)).toRingHom =
      (Polynomial.eval₂RingHom (MvPolynomial.aeval b).toRingHom x).comp
        (MvPolynomial.finSuccEquiv k n).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  exact congrArg (fun f : MvPolynomial (Fin (n + 1)) k →+* B => f P) key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.not_algebraicIndependent_of_map_eq_zero {k B C : Type u} [CommRing k] [CommRing B] [IsDomain B] [CommRing C] [Algebra k B] [Algebra k C]
    (ψ : B →ₐ[k] C) {n : ℕ} (hB : ∀ f : Fin (n + 1) → B, ¬ AlgebraicIndependent k f) {x : B} (hx0 : x ≠ 0)
    (hx : ψ x = 0) (g : Fin n → C) (hg : ∀ i, ∃ b, ψ b = g i) : ¬ AlgebraicIndependent k g := by
  intro hind
  choose b hb using hg
  have h1 := hB (Fin.cons x b)
  rw [algebraicIndependent_iff] at h1
  push Not at h1
  obtain ⟨P, hP, hP0⟩ := h1
  set Qp := MvPolynomial.finSuccEquiv k n P with hQp
  have hQ0 : Qp ≠ 0 := by
    intro h
    apply hP0
    rw [hQp] at h
    exact (MvPolynomial.finSuccEquiv k n).injective (h.trans (map_zero _).symm)
  obtain ⟨Q1, hQ, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Qp hQ0 0
  rw [map_zero, sub_zero] at hQ hndvd
  have hc : Q1.coeff 0 ≠ 0 := fun h => hndvd (Polynomial.X_dvd_iff.2 h)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.aeval_finCons, ← hQp, hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hP
  have hE : Polynomial.eval₂ (MvPolynomial.aeval b).toRingHom x Q1 = 0 :=
    (mul_eq_zero.1 hP).resolve_left (pow_ne_zero _ hx0)
  have h2 := congrArg ψ hE
  rw [map_zero] at h2
  have h3 : ψ (Polynomial.eval₂ (MvPolynomial.aeval b).toRingHom x Q1) =
      Polynomial.eval₂ (ψ.toRingHom.comp (MvPolynomial.aeval b).toRingHom) (ψ x) Q1 :=
    Polynomial.hom_eval₂ Q1 (MvPolynomial.aeval b).toRingHom ψ.toRingHom x
  rw [h3, hx, Polynomial.eval₂_at_zero] at h2
  have h4 : (ψ.toRingHom.comp (MvPolynomial.aeval b).toRingHom) (Q1.coeff 0) =
      MvPolynomial.aeval g (Q1.coeff 0) := by
    change ψ (MvPolynomial.aeval b (Q1.coeff 0)) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => ψ (b i)) = g from funext hb]
  rw [h4] at h2
  exact hc ((algebraicIndependent_iff.1 hind) _ h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.not_algebraicIndependent_of_trdeg_le {k B : Type u} [CommRing k] [Nontrivial k] [CommRing B] [Algebra k B] {n : ℕ}
    (h : Algebra.trdeg k B ≤ n) : ∀ f : Fin (n + 1) → B, ¬ AlgebraicIndependent k f := by
  intro f hf
  have hf' : AlgebraicIndependent k (f ∘ Equiv.ulift) := hf.comp _ Equiv.ulift.injective
  have hle := hf'.cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin] at hle
  have h2 := hle.trans h
  have h3 : (n + 1 : ℕ) ≤ n := by exact_mod_cast h2
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.exists_nat_of_natCast_eq_add_one {T : Cardinal.{u}} {N : ℕ} (h : (N : Cardinal.{u}) = T + 1) : ∃ m : ℕ, N = m + 1 ∧ T = m := by
  have hT : T < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add) (by rw [← h]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hT
  refine ⟨m, ?_, rfl⟩
  exact_mod_cast h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.exists_algebraicIndependent_mem_of_trdeg_eq {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K)
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A) {m : ℕ} (hm : Algebra.trdeg k K = m) :
    ∃ g : Fin m → K, AlgebraicIndependent k g ∧ ∀ i, g i ∈ A := by
  have : Nontrivial k := (algebraMap k K).domain_nontrivial
  have : Algebra.IsAlgebraic (Algebra.adjoin k (A : Set K)) K := ⟨fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA x
    refine ⟨Polynomial.C ⟨b, Algebra.subset_adjoin hb⟩ * Polynomial.X - Polynomial.C ⟨a, Algebra.subset_adjoin ha⟩,
      ?_, ?_⟩
    · intro h
      have := congrArg (fun f => Polynomial.coeff f 1) h
      simp at this
      exact hb0 (congrArg Subtype.val this)
    · simp
      field_simp
      ring⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (A : Set K)
  have hc : Cardinal.mk t = m := by rw [ht.cardinalMk_eq_trdeg, hm]
  have : Finite t := Cardinal.lt_aleph0_iff_finite.mp (by rw [hc]; exact Cardinal.natCast_lt_aleph0)
  have : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t = m := by rw [Cardinal.mk_fintype] at hc; exact_mod_cast hc
  let e : Fin m ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨fun i => (e i : K), ht.1.comp e e.injective, fun i => hts (e i).2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicIndependence
