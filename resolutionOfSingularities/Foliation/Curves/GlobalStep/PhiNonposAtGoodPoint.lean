import Foliation.Curves.GlobalStep.DivisorialIsIzumiDivisorial
import Foliation.Curves.GlobalStep.StandardValuationFacts

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels IsLocalRing WithZero

universe u

section

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem withTopToMultiplicative_zero : withTopToMultiplicative (0 : WithTop ℤ) = 1 := by
  rw [← WithTop.coe_zero, withTopToMultiplicative_coe, neg_zero, exp_zero]

noncomputable def fractionRingValuation (S : Subalgebra k L) [IsFractionRing S L] (μ : AddValuation L (WithTop ℤ)) :
    Valuation (FractionRing S) ℤᵐ⁰ :=
  (addValuationToValuation μ).comap (FractionRing.algEquiv S L).toRingEquiv.toRingHom

theorem fractionRingValuation_apply (S : Subalgebra k L) [IsFractionRing S L] (μ : AddValuation L (WithTop ℤ))
    (x : FractionRing S) : fractionRingValuation S μ x = withTopToMultiplicative (μ (FractionRing.algEquiv S L x)) := rfl

theorem fractionRingValuation_algebraMap (S : Subalgebra k L) [IsFractionRing S L] (μ : AddValuation L (WithTop ℤ)) (r : S) :
    fractionRingValuation S μ (algebraMap S (FractionRing S) r) = withTopToMultiplicative (μ (r : L)) := by
  rw [fractionRingValuation_apply, AlgEquiv.commutes]; rfl

noncomputable def fractionRingValuationSubringEquiv (S : Subalgebra k L) [IsFractionRing S L] (μ : AddValuation L (WithTop ℤ))
    (O1 : Subalgebra k L) (hO1 : ∀ x, x ∈ O1 ↔ 0 ≤ μ x) :
    (fractionRingValuation S μ).valuationSubring ≃+* O1 where
  toFun x := ⟨FractionRing.algEquiv S L x, (hO1 _).2 (by
      have := x.2; rw [Valuation.mem_valuationSubring_iff, fractionRingValuation_apply, withTopToMultiplicative_le_one_iff] at this; exact this)⟩
  invFun y := ⟨(FractionRing.algEquiv S L).symm y, by
      rw [Valuation.mem_valuationSubring_iff, fractionRingValuation_apply, AlgEquiv.apply_symm_apply, withTopToMultiplicative_le_one_iff]
      exact (hO1 _).1 y.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem fractionRingValuationSubringEquiv_coe (S : Subalgebra k L) [IsFractionRing S L] (μ : AddValuation L (WithTop ℤ))
    (O1 : Subalgebra k L) (hO1 : ∀ x, x ∈ O1 ↔ 0 ≤ μ x) (x : (fractionRingValuation S μ).valuationSubring) :
    ((fractionRingValuationSubringEquiv S μ O1 hO1 x : O1) : L) = FractionRing.algEquiv S L x := rfl

theorem isNonunitIn_of_mem_maximalIdeal {S : Subalgebra k L} [IsLocalRing S] {r : S} (hr : r ∈ maximalIdeal S) :
    IsNonunitIn (S : Set L) (r : L) := by
  by_contra hnu
  unfold IsNonunitIn at hnu; push Not at hnu
  obtain ⟨h0, hinv⟩ := hnu
  exact ((IsLocalRing.mem_maximalIdeal _).1 hr)
    (IsUnit.of_mul_eq_one (a := r) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h0)))

theorem mem_maximalIdeal_of_isNonunitIn {S : Subalgebra k L} [IsLocalRing S] {r : S} (hr : IsNonunitIn (S : Set L) (r : L)) :
    r ∈ maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨w, rfl⟩
  rcases hr with h | h
  · have := w.ne_zero; exact this (Subtype.ext h)
  · apply h
    have e : ((w : S) : L)⁻¹ = ((w⁻¹ : Sˣ) : S) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (fun h0 => w.ne_zero (Subtype.ext h0))]
      exact congrArg Subtype.val w.inv_mul
    rw [e]; exact Subtype.mem _

theorem izumiDivisorial_fractionRingValuation [CharZero k] (S : Subalgebra k L) [IsRegularLocalRing S] [Algebra.EssFiniteType k S]
    [IsFractionRing S L] (μ : AddValuation L (WithTop ℤ)) (hdiv : IsDivisorial k μ)
    (hdom : ValuationDominates μ (S : Set L)) : Algebra.IsDivisorialAtRegularCentre k S (fractionRingValuation S μ) := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero' k
  obtain ⟨hk, -, A', hfg, -, hfrac, P', hP', hP1, hO⟩ := hdiv
  haveI := hP'
  have hO1 : ∀ x : L, x ∈ localizationAt A' P' ↔ 0 ≤ μ x := by
    intro x
    rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hP', ← hO]; rfl
  haveI : IsLocalRing (localizationAt A' P') := Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Localizations.isLocalSubalgebra_localizationAt hP')
  obtain ⟨n, hn⟩ := trdeg_finite_of_fg_fractionField A' hfrac hfg
  obtain ⟨h, d, hh, hd, hs⟩ := ringKrullDim_add_trdeg_residueField S n hn
  obtain ⟨d', hd', hs'⟩ := trdeg_residueField_of_height_one A' hfrac hfg P' hP1 n hn
  have h1 : ∀ r : S, fractionRingValuation S μ (algebraMap S (FractionRing S) r) ≤ 1 := fun r => by
    rw [fractionRingValuation_algebraMap, withTopToMultiplicative_le_one_iff]; exact (hdom r r.2).1
  have hm : ∀ r ∈ maximalIdeal S, fractionRingValuation S μ (algebraMap S (FractionRing S) r) < 1 := fun r hr => by
    rw [fractionRingValuation_algebraMap, withTopToMultiplicative_lt_one_iff]
    exact ((hdom r r.2).2).2 (isNonunitIn_of_mem_maximalIdeal hr)
  refine ⟨h1, hm, ?_, ?_⟩
  · intro c hc
    rw [fractionRingValuation_algebraMap]
    show withTopToMultiplicative (μ (algebraMap k L c)) = 1
    rw [hk c hc, withTopToMultiplicative_zero]
  · letI := (Algebra.residueFieldMapToValuation (fractionRingValuation S μ) h1 hm).toAlgebra
    refine ⟨h, hh, ?_⟩
    let σ0 := fractionRingValuationSubringEquiv S μ (localizationAt A' P') hO1
    let σ := IsLocalRing.ResidueField.mapEquiv σ0
    letI : Algebra (ResidueField S) (ResidueField (localizationAt A' P')) :=
      (σ.toRingHom.comp (Algebra.residueFieldMapToValuation (fractionRingValuation S μ) h1 hm)).toAlgebra
    let eA : ResidueField (fractionRingValuation S μ).valuationSubring ≃ₐ[ResidueField S] ResidueField (localizationAt A' P') :=
      AlgEquiv.ofRingEquiv (f := σ) (fun x => rfl)
    have key : ∀ r : S, algebraMap (ResidueField S) (ResidueField (localizationAt A' P')) (residue S r) =
        residue (localizationAt A' P') (⟨(r : L), (hO1 _).2 (hdom r r.2).1⟩ : localizationAt A' P') := by
      intro r
      show σ (Algebra.residueFieldMapToValuation (fractionRingValuation S μ) h1 hm (residue S r)) = _
      show residue (localizationAt A' P') (σ0 (Algebra.toValuationSubringOfLeOne (fractionRingValuation S μ) h1 r)) = _
      congr 1
      apply Subtype.ext
      show FractionRing.algEquiv S L (algebraMap S (FractionRing S) r) = (r : L)
      rw [AlgEquiv.commutes]; rfl
    haveI : IsScalarTower k (ResidueField S) (ResidueField (localizationAt A' P')) :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        rw [IsScalarTower.algebraMap_apply k S (ResidueField S), IsScalarTower.algebraMap_apply k (localizationAt A' P'),
          ResidueField.algebraMap_eq, ResidueField.algebraMap_eq, key]
        rfl)
    haveI : FaithfulSMul k (ResidueField S) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    haveI : FaithfulSMul (ResidueField S) (ResidueField (localizationAt A' P')) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    have hadd := trdeg_add_eq k (ResidueField S) (A := ResidueField (localizationAt A' P'))
    rw [eA.trdeg_eq]
    rw [hd, hd'] at hadd
    have hlt : Algebra.trdeg (ResidueField S) (ResidueField (localizationAt A' P')) < Cardinal.aleph0 := by
      calc _ ≤ (d : Cardinal) + Algebra.trdeg (ResidueField S) (ResidueField (localizationAt A' P')) := le_add_self
        _ = d' := hadd
        _ < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    obtain ⟨m, hm'⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hm'] at hadd ⊢
    have : d + m = d' := by exact_mod_cast hadd
    have hm2 : m = h - 1 := by omega
    rw [hm2]

noncomputable def restrictDerivationOfMapsTo (S : Subalgebra k L) (θ : Derivation k L L) (hθ : ∀ s ∈ S, θ s ∈ S) :
    Derivation k S S :=
  Derivation.mk'
    { toFun := fun x => ⟨θ x, hθ x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))

theorem restrictDerivationOfMapsTo_coe (S : Subalgebra k L) (θ : Derivation k L L) (hθ : ∀ s ∈ S, θ s ∈ S) (x : S) :
    ((restrictDerivationOfMapsTo S θ hθ x : S) : L) = θ x := rfl

theorem restrictDerivationOfMapsTo_iterate (S : Subalgebra k L) (θ : Derivation k L L) (hθ : ∀ s ∈ S, θ s ∈ S) (N : ℕ) (x : S) :
    (((⇑(restrictDerivationOfMapsTo S θ hθ))^[N] x : S) : L) = (⇑θ)^[N] (x : L) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', restrictDerivationOfMapsTo_coe, ih]

theorem one_add_le_of_lt_withTop {a b : WithTop ℤ} (ha : a ≠ ⊤) (h : a < b) : ((1 : ℤ) : WithTop ℤ) + a ≤ b := by
  induction a using WithTop.recTopCoe with
  | top => exact absurd rfl ha
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe b =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      have : a < b := by exact_mod_cast h
      omega

end

theorem derivationOrderNonposAtGoodRegularPoint : DerivationOrderNonposAtGoodRegularPoint.{u} := by
  intro k L _ _ _ _ S hreg hess hfrac μ hdiv hdom θ hθS hgood
  haveI := hreg; haveI := hess
  haveI : IsFractionRing S L := Localizations.isFractionRing_of_spansFractionField hfrac
  by_contra hne
  push Not at hne
  rcases hgood with ⟨s, hs, hu⟩ | hnil
  · unfold IsNonunitIn at hu; push Not at hu
    obtain ⟨h0, hinv⟩ := hu
    have hs0 : s ≠ 0 := by rintro rfl; exact h0 (map_zero θ)
    have hd := hdom (θ s) (hθS s hs)
    have hnp : ¬ 0 < μ (θ s) := by
      intro hp
      rcases hd.2.1 hp with h | h
      · exact h0 h
      · exact h hinv
    exact hnp (lt_of_le_of_lt (hdom s hs).1 (hne s hs0))
  · have hdv := izumiDivisorial_fractionRingValuation S μ hdiv hdom
    have hD : ∀ f : S, fractionRingValuation S μ (algebraMap S (FractionRing S) (restrictDerivationOfMapsTo S θ hθS f)) ≤
        WithZero.exp (-1 : ℤ) * fractionRingValuation S μ (algebraMap S (FractionRing S) f) := by
      intro f
      rw [fractionRingValuation_algebraMap, fractionRingValuation_algebraMap, restrictDerivationOfMapsTo_coe]
      by_cases hf : (f : L) = 0
      · rw [hf, map_zero, AddValuation.map_zero, withTopToMultiplicative_top]; exact _root_.zero_le
      · rw [show WithZero.exp (-1 : ℤ) = withTopToMultiplicative ((1 : ℤ) : WithTop ℤ) by rw [withTopToMultiplicative_coe], ← withTopToMultiplicative_add]
        apply withTopToMultiplicative_anti
        exact one_add_le_of_lt_withTop (by rwa [ne_eq, AddValuation.top_iff]) (hne _ hf)
    obtain ⟨N, hN⟩ := Algebra.nilpotentCotangentOfDerivationRaisesValuation k S (fractionRingValuation S μ) hdv (restrictDerivationOfMapsTo S θ hθS) hD
    obtain ⟨z, hz, hznu, hzN⟩ := hnil N
    have hzm : (⟨z, hz⟩ : S) ∈ maximalIdeal S := mem_maximalIdeal_of_isNonunitIn hznu
    have h2 := hN _ hzm
    have hle : maximalIdeal S ≤ maximalIdealOf k S := fun x hx =>
      Ideal.subset_span (isNonunitIn_of_mem_maximalIdeal hx)
    apply hzN
    refine ⟨_, Ideal.pow_right_mono hle 2 h2, ?_⟩
    rw [restrictDerivationOfMapsTo_iterate]

end Foliation.Curves.GlobalStep
