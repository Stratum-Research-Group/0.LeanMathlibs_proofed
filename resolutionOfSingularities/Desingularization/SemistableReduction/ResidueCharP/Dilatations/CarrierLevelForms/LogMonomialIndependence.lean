import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleOfUnramified
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleOfRangeEq
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

set_option maxHeartbeats 1000000 in
theorem formallyUnramified_of_span_nonunits_of_separable (hB : SpecLocalizationProperties vk) {P R : Subalgebra vk.integer K} (hPR : P ≤ R) (hloc : IsLocalSubalgebra R) (hEssFiniteType : Algebra.EssFiniteType vk.integer R)
    {G0 : Set K} (hG0P : G0 ⊆ P) (hG0 : G0 ⊆ nonunitsIn R) (hmax : nonunitsIn R ⊆ span R G0)
    {d : ℕ} {W : Fin d → K} (hW : ∀ i, W i ∈ P)
    (hsep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
      IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))) :
    @Algebra.FormallyUnramified P R _ _ (Subalgebra.inclusion hPR).toRingHom.toAlgebra := by
  classical
  let _ : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  have : IsScalarTower vk.integer P R := IsScalarTower.of_algebraMap_eq fun c => rfl
  have : IsLocalRing R := hB.loc_iff.1 hloc
  set q : Ideal P := (maximalIdeal R).comap (algebraMap P R) with hqdef
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have memq : ∀ b : P, b ∈ q ↔ ¬ IsUnitIn R (b : K) := by
    intro b
    rw [hqdef, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    rfl
  have hunit : ∀ y : q.primeCompl, IsUnit (algebraMap P R y) := by
    intro y
    have h1 : ¬ (y : P) ∈ q := y.2
    rw [memq, not_not] at h1
    rw [← hB.isU_iff]; exact h1
  let _ : Algebra (Localization.AtPrime q) R :=
    (IsLocalization.lift (M := q.primeCompl) (S := Localization.AtPrime q) hunit).toAlgebra
  have : IsScalarTower P (Localization.AtPrime q) R :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq hunit x).symm)
  have : IsScalarTower vk.integer (Localization.AtPrime q) R := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply vk.integer P (Localization.AtPrime q), ← IsScalarTower.algebraMap_apply]
    rfl
  have : IsLocalHom (algebraMap (Localization.AtPrime q) R) := by
    constructor
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    have h1 : algebraMap (Localization.AtPrime q) R (IsLocalization.mk' (Localization.AtPrime q) a s) =
        algebraMap P R a * ↑(hunit s).unit⁻¹ := IsLocalization.lift_mk' hunit a s
    rw [h1] at hz
    have ha : IsUnit (algebraMap P R a) := by
      have := hz.mul (hunit s).unit.isUnit
      rwa [mul_assoc, Units.inv_mul, mul_one] at this
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    intro hq
    have hq' : a ∈ q := hq
    rw [hqdef, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at hq'
    exact hq' ha
  have hEFT' : Algebra.EssFiniteType (Localization.AtPrime q) R := Algebra.EssFiniteType.of_comp vk.integer _ _
  have hmap : (maximalIdeal (Localization.AtPrime q)).map (algebraMap (Localization.AtPrime q) R) =
      maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact ((mem_maximalIdeal z).1 hz) (IsLocalHom.map_nonunit z hu)
    · intro x hx
      have hxN : (x : K) ∈ nonunitsIn R := ⟨x.2, fun hU => ((mem_maximalIdeal x).1 hx) ((hB.isU_iff x).1 hU)⟩
      have h1 := hmax hxN
      rw [mem_span_iff (fun g hg => hPR (hG0P hg)) x.2] at h1
      refine (Ideal.span_le.2 ?_) h1
      intro z hz
      have hzP : (z : K) ∈ P := hG0P hz
      have hz' : z = algebraMap (Localization.AtPrime q) R (algebraMap P (Localization.AtPrime q) ⟨z, hzP⟩) := by
        rw [← IsScalarTower.algebraMap_apply]; rfl
      rw [hz']
      apply Ideal.mem_map_of_mem
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q, memq]
      exact (hG0 hz).2
  have : Algebra.IsSeparable (ResidueField (Localization.AtPrime q)) (ResidueField R) := by
    constructor
    intro z
    obtain ⟨f, rfl⟩ := residue_surjective z
    obtain ⟨Q, hQo, hQ, hQ'⟩ := hsep (f : K) f.2
    obtain ⟨Q, rfl⟩ := exists_map_integer_eq_of_coeff_le_one Q hQo
    rw [MvPolynomial.aeval_map_algebraMap] at hQ
    rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] at hQ'
    let w : Fin d → ResidueField (Localization.AtPrime q) := fun i =>
      residue _ (algebraMap P (Localization.AtPrime q) ⟨W i, hW i⟩)
    let WR : Fin d → R := fun i => ⟨W i, hPR (hW i)⟩
    have coe_eq : ∀ Q' : MvPolynomial (Option (Fin d)) vk.integer,
        ((MvPolynomial.aeval (fun o => Option.elim o f WR) Q' : R) : K) =
          MvPolynomial.aeval (fun o => Option.elim o (f : K) W) Q' := by
      intro Q'
      rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
      congr 2; funext o; cases o <;> rfl
    have key : ∀ Q' : MvPolynomial (Option (Fin d)) vk.integer,
        Polynomial.aeval (residue R f) (MvPolynomial.aeval
          (fun o => Option.elim o (Polynomial.X : Polynomial (ResidueField (Localization.AtPrime q)))
            fun i => Polynomial.C (w i)) Q') =
          residue R (MvPolynomial.aeval (fun o => Option.elim o f WR) Q') := by
      intro Q'
      let φ : Polynomial (ResidueField (Localization.AtPrime q)) →ₐ[vk.integer] ResidueField R :=
        (Polynomial.aeval (residue R f)).restrictScalars vk.integer
      let ψ : R →ₐ[vk.integer] ResidueField R := Ideal.Quotient.mkₐ vk.integer (maximalIdeal R)
      change φ _ = ψ _
      rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
      congr 2; funext o
      cases o with
      | none => simp [φ, ψ]; rfl
      | some i =>
        simp only [Option.elim, φ, AlgHom.coe_restrictScalars', Polynomial.aeval_C, w]
        rw [ResidueField.algebraMap_residue, ← IsScalarTower.algebraMap_apply]
        rfl
    have hg := key Q
    rw [(residue_eq_zero_iff (MvPolynomial.aeval (fun o => Option.elim o f WR) Q)).2 (by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff, coe_eq]; exact hQ.2)] at hg
    have hg' := key (MvPolynomial.pderiv none Q)
    rw [← derivative_aeval_option_elim] at hg'
    refine isSeparable_of_aeval_derivative_ne_zero _ hg ?_
    rw [hg']
    intro h0
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff, coe_eq] at h0
    exact h0 hQ'
  have : Algebra.FormallyUnramified (Localization.AtPrime q) R :=
    Algebra.FormallyUnramified.of_map_maximalIdeal hmap
  have : Algebra.FormallyUnramified P (Localization.AtPrime q) :=
    Algebra.FormallyUnramified.of_isLocalization q.primeCompl
  exact Algebra.FormallyUnramified.comp P (Localization.AtPrime q) R

theorem essFiniteType_of_mem_spec (hB : SpecLocalizationProperties vk) {C R : Subalgebra vk.integer K} (hC : C.FG) (hR : R ∈ spec C) : Algebra.EssFiniteType vk.integer R := by
  have hCR : C ≤ R := (hB.spec_iff.1 hR).2.1
  obtain ⟨p, hpP, -, -, hIsLoc⟩ := hB.atPrime hCR hR
  let _ : Algebra C R := (Subalgebra.inclusion hCR).toRingHom.toAlgebra
  have : IsScalarTower vk.integer C R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType vk.integer C := (Subalgebra.fg_iff_finiteType C).1 hC
  have : IsLocalization.AtPrime R p := hIsLoc
  have : Algebra.EssFiniteType C R := Algebra.EssFiniteType.of_isLocalization R p.primeCompl
  exact Algebra.EssFiniteType.comp vk.integer C R

theorem logMonomialsLinearIndependent_of_le_trdeg {R : Subalgebra vk.integer K} (hfr : IsFractionSubalgebra R) (hEssFiniteType : Algebra.EssFiniteType vk.integer R)
    {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ R)
    (hun : @Algebra.FormallyUnramified (monoidTermAlgebra (vk := vk) e Q y W) R _ _ (Subalgebra.inclusion hPR).toRingHom.toAlgebra)
    (hdim : ((r + c + d : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg k K) : LogMonomialsLinearIndependent (k := k) e Q y W := by
  classical
  set P := monoidTermAlgebra (vk := vk) e Q y W with hPdef
  set x : Fin r ⊕ Fin c ⊕ Fin d → K := Sum.elim (fun i => (e i : K)) (Sum.elim y W)
  set E := IntermediateField.adjoin k (Set.range x)
  have hPE : P ≤ E.toSubalgebra.restrictScalars vk.integer :=
    monoidTermAlgebra_le _ _ _ _ _ (fun q _ => E.mul_mem (E.algebraMap_mem q.1) (laurentMonomial_mem_adjoin e y W q.2))
      (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr (Sum.inl i))))
      (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr (Sum.inr i))))
  let _ : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified P R := hun
  have : IsFractionRing R K := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hfr
  have : Algebra.FormallyUnramified R K := Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors R)
  have : IsScalarTower P R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P R K
  let _ : Algebra P E := ((algebraMap P K).codRestrict E fun z => hPE z.2).toAlgebra
  have : IsScalarTower P E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified E K := Algebra.FormallyUnramified.of_restrictScalars P E K
  have : Algebra.EssFiniteType vk.integer R := hEssFiniteType
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  have : Algebra.EssFiniteType vk.integer K := Algebra.EssFiniteType.comp vk.integer R K
  have : IsScalarTower vk.integer E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp vk.integer E K
  have hsep : Algebra.IsSeparable E K := (Algebra.FormallyUnramified.iff_isSeparable E K).1 inferInstance
  have halg : Algebra.IsAlgebraic E K := inferInstance
  have hcard : Fintype.card (Fin r ⊕ Fin c ⊕ Fin d) = r + c + d := by
    simp [Fintype.card_sum, add_assoc]
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range x)) E K
  have hTranscendenceBasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x (by
    rw [Cardinal.mk_fintype, hcard]; simpa using hdim)
  exact logMonomialsLinearIndependent_of_algebraicIndependent e Q y W hTranscendenceBasis.1

theorem fg_away_of_fg {A : Subalgebra vk.integer K} (hA : A.FG) (f : K) : (away A f).FG := by
  obtain ⟨s, hs, hsA⟩ := Subalgebra.fg_def.1 hA
  refine Subalgebra.fg_def.2 ⟨s ∪ {f⁻¹}, hs.union (Set.finite_singleton _), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => ?_) (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
    have : z ∈ A := by rw [← hsA]; exact Algebra.subset_adjoin hz
    exact Algebra.subset_adjoin (Or.inl this)
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => ?_) (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
    rw [SetLike.mem_coe, ← hsA] at hz
    exact Algebra.adjoin_mono Set.subset_union_left hz

set_option maxHeartbeats 850000 in
theorem exists_isAffineChart_isEtaleInclusion_of_unramified (hB : SpecLocalizationProperties vk) (hU : EtaleOfFormallyUnramifiedInjective vk) {P C Bl : Subalgebra vk.integer K} (hPfg : P.FG) (hPn : IsIntegrallyClosed P)
    (hC : C.FG) (hCf : IsFractionSubalgebra C) (hBl : Bl ∈ spec C) (hP : P ≤ Bl)
    (hun : @Algebra.FormallyUnramified P Bl _ _ (Subalgebra.inclusion hP).toRingHom.toAlgebra) :
    ∃ A₁, IsAffineChart A₁ ∧ C ≤ A₁ ∧ Bl ∈ spec A₁ ∧ ∃ h : P ≤ A₁, IsEtaleInclusion P A₁ h := by
  classical
  set A := C ⊔ P with hAdef
  have hCA : C ≤ A := le_sup_left
  have h : P ≤ A := le_sup_right
  have hCB : C ≤ Bl := (hB.spec_iff.1 hBl).2.1
  have hAR : A ≤ Bl := sup_le hCB hP
  have hR : Bl ∈ spec A := hB.mid hBl hCA hAR
  have hAfg : A.FG := hC.sup hPfg
  obtain ⟨p, hpP, hp, -, hIsLoc⟩ := hB.atPrime hAR hR
  let _ : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let _ : Algebra A Bl := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  let _ : Algebra P Bl := (Subalgebra.inclusion hP).toRingHom.toAlgebra
  have : IsScalarTower P A Bl := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower vk.integer P A := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType vk.integer A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer P A
  have : IsLocalization.AtPrime Bl p := hIsLoc
  have : Algebra.FormallyUnramified P Bl := hun
  let e : Localization.AtPrime p ≃ₐ[P] Bl :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) Bl).restrictScalars P
  have : Algebra.IsUnramifiedAt P p := Algebra.FormallyUnramified.of_equiv e.symm
  obtain ⟨f, hfp, hfU⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := P) p
  have hfR : IsUnitIn Bl (f : K) := by
    have := (hp f).not.1 hfp; exact not_not.1 this
  have hf0 : (f : K) ≠ 0 := hfR.2.1
  set B := away A (f : K) with hBdef
  have hAB : A ≤ B := le_away A (f : K)
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  let _ : Algebra P B := (Subalgebra.inclusion (h.trans hAB)).toRingHom.toAlgebra
  have : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsLocalization.Away f B := isLocalization_away hB f hf0
  let e2 : Localization.Away f ≃ₐ[P] B :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) B).restrictScalars P
  have : Algebra.FormallyUnramified P B := Algebra.FormallyUnramified.of_equiv e2
  have : Algebra.FiniteType vk.integer P := (Subalgebra.fg_iff_finiteType P).1 hPfg
  have hBfg : B.FG := fg_away_of_fg hAfg _
  have : Algebra.FiniteType vk.integer B := (Subalgebra.fg_iff_finiteType B).1 hBfg
  have : IsScalarTower vk.integer P B := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType P B := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer P B
  have hinj : Function.Injective (algebraMap P B) := Subalgebra.inclusion_injective _
  have het : Algebra.Etale P B := hU P B hinj inferInstance
  have hBBl : B ≤ Bl := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hAR hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hfR.2.2
  have hfrac : IsFractionSubalgebra B := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hCf x
    exact ⟨a, hAB (hCA ha), b, hAB (hCA hb), hb0, rfl⟩
  refine ⟨B, ⟨hBfg, hfrac, ?_⟩, hCA.trans hAB, hB.mid hR hAB hBBl, h.trans hAB, het⟩
  intro z hz
  let vK : B →ₐ[P] K := { toRingHom := B.val.toRingHom, commutes' := fun _ => rfl }
  have hrange : ∀ t : K, t ∈ vK.range ↔ t ∈ B := fun t =>
    ⟨by rintro ⟨b, rfl⟩; exact b.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩
  let ψ : B →+* vK.range :=
    { toFun := fun t => ⟨t, (hrange _).2 t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hz' : IsIntegral vK.range z := by
    obtain ⟨p, hm, hp⟩ := hz
    refine ⟨p.map ψ, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp
  refine (hrange z).1 (Desingularization.SemistableReduction.LevelSubrings.mem_algHom_range_of_isIntegral_of_etale vK (fun z w hzw => Subtype.ext hzw) ?_ z hz')
  intro t
  obtain ⟨u, hu, w, hw, hw0, rfl⟩ := hfrac t
  exact ⟨⟨u, hu⟩, ⟨w, hw⟩, hw0, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
