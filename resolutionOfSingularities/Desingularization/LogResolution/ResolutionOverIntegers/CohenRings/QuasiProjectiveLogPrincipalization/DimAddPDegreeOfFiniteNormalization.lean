import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimensionFormula
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzRegularity
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

namespace DepthDimension

theorem hasPDegree_of_ringEquiv {p : ℕ} {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) {n : ℕ}
    (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p A n) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p B n := by
  obtain ⟨t, ht⟩ := h
  have hm : ∀ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => e (t i)) I = e (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I) := fun I => by
    simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
  refine ⟨fun i => e (t i), fun f => ?_⟩
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun b hb => ?_⟩
  · rw [← e.apply_symm_apply f, ha]; simp [hm]
  · have := hu (fun I => e.symm (b I)) (by rw [hb]; simp [hm])
    funext I; rw [← this]; simp

theorem dimAddPDegreeEq_unique {p : ℕ} [Fact p.Prime] {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {R : Subalgebra Λ K}
    {δ δ' : ℕ} (h : ChartDistance.DimAddPDegreeEq p R δ) (h' : ChartDistance.DimAddPDegreeEq p R δ') : δ = δ' := by
  obtain ⟨_, _, d, b, hb, he⟩ := h
  obtain ⟨_, _, d', b', hb', he'⟩ := h'
  have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hb.1 hb.2.ge)
  have h2 := Module.finrank_eq_card_basis (Module.Basis.mk hb'.1 hb'.2.ge)
  simp only [Fintype.card_fun, Fintype.card_fin] at h1 h2
  obtain rfl := Nat.pow_right_injective (Fact.out : p.Prime).two_le (h1.symm.trans h2)
  exact_mod_cast he.symm.trans he'

end DepthDimension

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension in
theorem dimAddPDegreeEq_of_isChartPoint_over_closedPoint (hB : FrobeniusLiftBase Λ p κ red s t φ) (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] :
    ∀ R : Subalgebra Λ K, IsChartPoint R → (∀ c ∈ maximalIdeal Λ, ¬ IsUnitIn R (algebraMap Λ K c)) →
      ChartDistance.DimAddPDegreeEq p R (m + 1 + (Algebra.trdeg Λ K).toNat + e) := by
  have := hB.isRegularLocalRing
  have := hB.isDomain
  have hb := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  let _ := FractionRing.liftAlgebra Λ K
  have htr : Algebra.trdeg Λ K = Algebra.trdeg (FractionRing Λ) K := by
    have : Algebra.IsAlgebraic Λ (FractionRing Λ) := IsLocalization.isAlgebraic _ (nonZeroDivisors Λ)
    rw [← trdeg_add_eq Λ (FractionRing Λ) (A := K), trdeg_eq_zero, zero_add]
  rw [htr]
  rintro R ⟨A, hA, hRA⟩ hm
  obtain ⟨hl, hAR, hloc⟩ := hb.spec_iff.1 hRA
  have : IsLocalRing R := hb.loc_iff.1 hl
  have : IsLocalHom (algebraMap Λ R) := ⟨fun c hc => by
    by_contra hn
    exact hm c hn ((hb.isU_iff (algebraMap Λ R c)).2 hc)⟩
  obtain ⟨σ, hσ⟩ := hA.1
  let g : Fin σ.card → R := fun i => ⟨σ.equivFin.symm i, hAR (hσ ▸ Algebra.subset_adjoin (σ.equivFin.symm i).2)⟩
  let ψ : MvPolynomial (Fin σ.card) Λ →ₐ[Λ] R := MvPolynomial.aeval g
  have hψA : ∀ a ∈ A, ∃ q, (ψ q : K) = a := fun a ha => by
    have : A ≤ (R.val.comp ψ).range := by
      rw [← hσ]
      exact Algebra.adjoin_le fun x hx => ⟨MvPolynomial.X (σ.equivFin ⟨x, hx⟩), by simp [ψ, g]⟩
    exact this ha
  have hψ : ∀ r : R, ∃ a b, IsUnit (ψ b) ∧ r * ψ b = ψ a := fun r => by
    obtain ⟨a, ha, b, hb', hu, er⟩ := hloc r r.2
    obtain ⟨qa, rfl⟩ := hψA a ha
    obtain ⟨qb, rfl⟩ := hψA b hb'
    exact ⟨qa, qb, (hb.isU_iff _).1 hu, Subtype.ext (by push_cast; rw [er, div_mul_cancel₀ _ hu.2.1])⟩
  obtain ⟨d, gg, hd, hg, hdim⟩ := ringKrullDim_add_trdeg_residueField_eq (L := FractionRing Λ) R.val.toRingHom Subtype.val_injective
    (fun c => IsScalarTower.algebraMap_apply Λ (FractionRing Λ) K c) (fun x => by
      obtain ⟨a, ha, b, hb', h0, rfl⟩ := hA.2.1 x
      exact ⟨⟨a, hAR ha⟩, ⟨b, hAR hb'⟩, h0, div_mul_cancel₀ _ h0⟩) ψ hψ
  let E : κ ≃+* ResidueField Λ :=
    ((Ideal.quotEquivOfEq hB.red_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hB.red_surj)).symm
  have : CharP (ResidueField Λ) p := charP_of_injective_ringHom (f := E.toRingHom) E.injective p
  have : CharP (ResidueField R) p := charP_of_injective_algebraMap (algebraMap (ResidueField Λ) _).injective p
  have : Algebra.EssFiniteType Λ R := by
    classical
    refine (Algebra.essFiniteType_iff _ _).2 ⟨Finset.univ.image g, fun r => ?_⟩
    obtain ⟨a, b, hu, er⟩ := hψ r
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨ψ b, ⟨b, rfl⟩, hu, ⟨a, er.symm⟩⟩
  have : Algebra.EssFiniteType Λ (ResidueField R) :=
    .of_surjective (IsScalarTower.toAlgHom Λ R (ResidueField R)) residue_surjective
  have : Algebra.EssFiniteType (ResidueField Λ) (ResidueField R) := .of_comp Λ _ _
  have h0 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p κ e := ⟨_, (Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_iff p _).2
    ⟨(Desingularization.LogResolution.PBasisDegree.PDegree.top_le_span_pMonomial_iff p _).1 hB.pbasis.2.ge, (Desingularization.LogResolution.PBasisDegree.PDegree.linearIndependent_pMonomial_iff p _).1 hB.pbasis.1⟩⟩
  obtain ⟨b, hbb⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ (ResidueField R) e d (hasPDegree_of_ringEquiv E h0) hd
  refine ⟨inferInstance, inferInstance, e + d, b, DefiningEquationQuotient.isPBasis_field_of_base_isPBasis hbb, ?_⟩
  rw [hg, Cardinal.toNat_natCast, Nat.cast_add, add_comm (e : WithBot ℕ∞), ← add_assoc, hdim, hB.dim]
  push_cast; rfl

theorem dimAddPDegreeEq_of_mem_boundary (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hsc : BoundaryContainsParameters F t) :
    ∀ W, F.IsBlowupModel W → ∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R →
      ChartDistance.DimAddPDegreeEq p R (m + 1 + (Algebra.trdeg Λ K).toNat + e) := by
  have h := dimAddPDegreeEq_of_isChartPoint_over_closedPoint hB K
  have hb := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  intro W hW R hR h1
  obtain ⟨hWv, -, ⟨hov, -⟩, -⟩ := (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).var hW
  obtain ⟨A, hA, hRA, -⟩ := (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).pt hWv hR
  obtain ⟨R0, hR0, hd⟩ := hov R hR
  have : IsLocalRing R := hb.loc_iff.1 (hb.spec_iff.1 hRA).1
  have hnu : ∀ c : Λ, algebraMap Λ K c ∈ F.π R0 → algebraMap Λ R c ∈ maximalIdeal R := fun c hc hu => h1 (by
    have hu' := (hb.isU_iff _).2 hu
    have hm : algebraMap Λ K c ∈ pullback F.X F.π R := Submodule.subset_span ⟨R0, hR0, hd, hc⟩
    have := Submodule.smul_mem _ (⟨_, hu'.2.2⟩ : R) hm
    rwa [Subalgebra.smul_def, smul_eq_mul, show ((algebraMap Λ R c : R) : K)⁻¹ * algebraMap Λ K c = 1 from
      inv_mul_cancel₀ hu'.2.1] at this)
  have hp : F.p = p := by
    by_contra hne
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes F.p_prime Fact.out).2 hne)
    refine (maximalIdeal.isMaximal Λ).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have : (1 : Λ) = (a : Λ) * F.p + (b : Λ) * p := by exact_mod_cast (congrArg (Int.cast : ℤ → Λ) hab).symm
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ F.p_nonunit) (Ideal.mul_mem_left _ _ hB.p_mem_maximalIdeal)
  refine h R ⟨A, hA, hRA⟩ fun c hc hu => ?_
  have hle : maximalIdeal Λ ≤ (maximalIdeal R).comap (algebraMap Λ R) := by
    rw [hB.maxl, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hnu _ (by rw [map_natCast, ← hp]; exact F.pπ R0 hR0)
    · exact hnu _ (hsc R0 hR0 i)
  exact hle hc ((hb.isU_iff (algebraMap Λ R c)).1 hu)

theorem exists_dimAddPDegreeEq_const_on_boundary (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hsc : BoundaryContainsParameters F t) :
    ∃ δ₀ : ℕ, ∀ W, F.IsBlowupModel W → ∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R → ChartDistance.DimAddPDegreeEq p R δ₀ :=
  ⟨_, dimAddPDegreeEq_of_mem_boundary hB hFN F hsc⟩

theorem one_mem_pullback_mono_of_dominates {K : Type u} [Field K] [Algebra Λ K] {X : PointSpace Λ K} {π : IdealSheaf Λ K} {R S : Subalgebra Λ K}
    (hd : Dominates S R) (h : (1 : K) ∈ pullback X π R) : (1 : K) ∈ pullback X π S := by
  have : ∀ x ∈ pullback X π R, x ∈ pullback X π S := fun x hx => by
    change x ∈ Submodule.span R _ at hx
    refine Submodule.span_induction (p := fun x _ => x ∈ pullback X π S) ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ a b => Submodule.add_mem _ a b) (fun (a : R) _ _ h => Submodule.smul_mem (Submodule.span S _) (⟨a, hd.1 a.2⟩ : S) h) hx
    rintro f ⟨R0, h0, hd0, hf⟩
    exact Submodule.subset_span ⟨R0, h0, ⟨hd0.1.trans hd.1, hd0.2.trans hd.2⟩, hf⟩
  exact this 1 h

variable (Λ p κ red s t φ)

theorem dimAddPDegreeEqOfDominatesAllFrames_of_finiteNormalization (hFN : FiniteNormalization Λ) : DimAddPDegreeEqOfDominatesAllFrames Λ p κ red s t φ := by
  intro hB K _ _ _ j F hsc V W ⟨⟨V', hV', hVo⟩, _⟩ ⟨⟨W', hW', hWo⟩, _⟩ _ R hR R' hR' hd h1 a b ha hb
  obtain ⟨δ₀, h⟩ := exists_dimAddPDegreeEq_const_on_boundary hB hFN F hsc
  exact (DepthDimension.dimAddPDegreeEq_unique ha (h V' hV' R (hVo.1 hR) fun h' => h1 (one_mem_pullback_mono_of_dominates hd h'))).trans
    (DepthDimension.dimAddPDegreeEq_unique (h W' hW' R' (hWo.1 hR') h1) hb)

theorem dimAddPDegreeDescendsAllFrames_of_finiteNormalization (hFN : FiniteNormalization Λ) : DimAddPDegreeDescendsAllFrames Λ p κ red s t φ := by
  intro hB K _ _ _ j F hsc W W' hW hW' R hR S hS hd δ hδ
  obtain ⟨δ₀, h⟩ := exists_dimAddPDegreeEq_const_on_boundary hB hFN F hsc
  have hM := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hV := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  by_cases h1 : (1 : K) ∈ pullback F.X F.π S
  · have hSX := (((hM.var hW').2.2.2.2.2 S).1 ⟨hS, h1⟩).1
    obtain ⟨R0, hR0, hd0⟩ := (hM.var hW).2.2.1.1 R hR
    obtain ⟨A, -, hSA, -⟩ := hV.pt F.var hSX
    have e0 : R0 = S := hV.dom_eq F.var hR0 hSX ((FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB).spec_iff.1 hSA).1
      ⟨hd0.1.trans hd.1, hd0.2.trans hd.2⟩ ⟨le_rfl, subset_rfl⟩
    obtain rfl : R = S := le_antisymm hd.1 (e0 ▸ hd0.1)
    exact hδ
  · rw [DepthDimension.dimAddPDegreeEq_unique hδ (h W' hW' S hS h1)]
    exact h W hW R hR fun h' => h1 (one_mem_pullback_mono_of_dominates hd h')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
