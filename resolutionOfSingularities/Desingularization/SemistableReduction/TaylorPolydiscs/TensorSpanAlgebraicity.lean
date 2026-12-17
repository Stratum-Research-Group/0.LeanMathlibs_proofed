import Desingularization.SemistableReduction.TaylorPolydiscs.CoeffNormBounds
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries (Fin m) P) := NoZeroDivisors.to_isDomain _

theorem isAlgebraic_apply_adjoin_range (B : IntermediateField k L) (y : Fin m → L) (hy : IsSeparatingTranscendenceBasisOver B y)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (hB : ∀ b ∈ B, Ψ b ∈ Set.range (algebraMap P (MvPowerSeries (Fin m) P))) (h : L) :
    IsAlgebraic (Algebra.adjoin P (Set.range fun a => Ψ (y a))) (Ψ h) := by
  set R0 := Algebra.adjoin P (Set.range fun a => Ψ (y a))
  have hinj : Function.Injective Ψ := Ψ.toRingHom.injective
  have hF0 : ∀ g ∈ IntermediateField.adjoin B (Set.range y), IsAlgebraic R0 (Ψ g) := by
    intro g hg
    induction hg using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact isAlgebraic_algebraMap (⟨Ψ (y a), Algebra.subset_adjoin ⟨a, rfl⟩⟩ : R0)
    | algebraMap b =>
      obtain ⟨c, hc⟩ := hB b b.2
      have : Ψ (algebraMap B L b) =
          algebraMap R0 (MvPowerSeries (Fin m) P) (algebraMap P R0 c) := by
        rw [← IsScalarTower.algebraMap_apply, hc]; rfl
      rw [this]; exact isAlgebraic_algebraMap _
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
    | inv x _ hx =>
      by_cases h0 : x = 0
      · rw [h0, inv_zero, map_zero]; exact isAlgebraic_zero
      · refine IsAlgebraic.of_mul (y := Ψ x) (mem_nonZeroDivisors_of_ne_zero ?_) hx ?_
        · rw [← map_zero Ψ]; exact fun h' => h0 (hinj h')
        · rw [← map_mul, mul_inv_cancel₀ h0, map_one]; exact isAlgebraic_one
  set F0 := IntermediateField.adjoin B (Set.range y)
  have hint : IsIntegral F0 h := (hy.2 h).isIntegral
  obtain ⟨f, hfm, hf0⟩ := hint
  set s : Set (MvPowerSeries (Fin m) P) := Ψ '' (F0 : Set L)
  let φ : F0 →+* Algebra.adjoin P s :=
    (Ψ.toRingHom.comp (algebraMap F0 L)).codRestrict (Algebra.adjoin P s).toSubsemiring
      fun c => Algebra.subset_adjoin ⟨c, c.2, rfl⟩
  have halg : IsAlgebraic (Algebra.adjoin P s) (Ψ h) := by
    refine ⟨f.map φ, (hfm.map φ).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap (Algebra.adjoin P s) (MvPowerSeries (Fin m) P)).comp φ =
        Ψ.toRingHom.comp (algebraMap F0 L) := by
      ext c; rfl
    rw [this]
    refine (Polynomial.hom_eval₂ f (algebraMap F0 L) Ψ.toRingHom h).symm.trans ?_
    rw [hf0, map_zero]
  refine halg.adjoin_of_forall_isAlgebraic ?_
  rintro _ ⟨⟨c, hc, rfl⟩, -⟩
  exact hF0 c hc

theorem isAlgebraic_of_mem_tensorSpan (B : IntermediateField k L) (y : Fin m → L) (hy : IsSeparatingTranscendenceBasisOver B y)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (hB : ∀ b ∈ B, Ψ b ∈ Set.range (algebraMap P (MvPowerSeries (Fin m) P)))
    {z : MvPowerSeries (Fin m) P} (hz : z ∈ tensorSpan Ψ) :
    IsAlgebraic (Algebra.adjoin P (Set.range fun a => Ψ (y a))) z := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact isAlgebraic_apply_adjoin_range B y hy Ψ hB h
  | zero => exact isAlgebraic_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx =>
    rw [← algebraMap_smul (Algebra.adjoin P (Set.range fun a => Ψ (y a))) c x]
    exact hx.smul _

end

section
variable {P : Type u} [NormedField P] {m : ℕ}

instance instFaithfulSMulMvPowerSeries : FaithfulSMul P (MvPowerSeries (Fin m) P) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => by
    have := congrArg (MvPowerSeries.coeff (0 : Fin m →₀ ℕ)) h
    simpa [MvPowerSeries.algebraMap_apply] using this

theorem exists_aeval_relation_of_isAlgebraic {x : Fin m → MvPowerSeries (Fin m) P} (hxi : AlgebraicIndependent P x)
    (g : Fin m → MvPowerSeries (Fin m) P) {z : MvPowerSeries (Fin m) P}
    (hxa : ∀ a, IsAlgebraic (Algebra.adjoin P (Set.range g)) (x a))
    (hza : IsAlgebraic (Algebra.adjoin P (Set.range g)) z) :
    ∃ (n : ℕ) (G : ℕ → MvPolynomial (Fin m) P), (∃ i < n, G i ≠ 0) ∧
      ∑ i ∈ Finset.range n, MvPolynomial.aeval x (G i) * z ^ i = 0 := by
  classical
  have hdep : ¬ AlgebraicIndependent P (fun o : Option (Fin m) => o.elim z x) := by
    intro hf
    set Mt := AlgebraicIndependent.matroid P (MvPowerSeries (Fin m) P)
    have hI : Mt.Indep (Set.range fun o : Option (Fin m) => o.elim z x) :=
      AlgebraicIndependent.matroid_indep_iff.2 hf.to_subtype_range
    have hsub : (Set.range fun o : Option (Fin m) => o.elim z x) ⊆ Mt.closure (Set.range g) := by
      rw [AlgebraicIndependent.matroid_closure_eq]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact hza
      | some a => exact hxa a
    have h1 := hI.encard_le_eRk_of_subset hsub
    rw [Matroid.eRk_closure_eq] at h1
    have h2 := h1.trans (Mt.eRk_le_encard _)
    have h3 : (Set.range fun o : Option (Fin m) => o.elim z x).encard = m + 1 := by
      rw [← Set.image_univ, hf.injective.encard_image, Set.encard_univ]
      simp
    have h4 : (Set.range g).encard ≤ m := by
      rw [← Set.image_univ]
      refine (Set.encard_image_le _ _).trans ?_
      simp
    rw [h3] at h2
    have := h2.trans h4
    norm_cast at this
    omega
  rw [AlgebraicIndependent.option_iff, not_and] at hdep
  have halg : IsAlgebraic (Algebra.adjoin P (Set.range x)) z := by
    have := hdep hxi
    unfold Transcendental at this
    push Not at this
    exact this
  obtain ⟨q, hq0, hqz⟩ := halg
  have hcoef : ∀ i, ∃ Gi : MvPolynomial (Fin m) P,
      MvPolynomial.aeval x Gi = (q.coeff i : MvPowerSeries (Fin m) P) := by
    intro i
    have hmem : ∀ w : MvPowerSeries (Fin m) P, w ∈ Algebra.adjoin P (Set.range x) →
        ∃ Gi : MvPolynomial (Fin m) P, MvPolynomial.aeval x Gi = w := by
      intro w hw; rw [Algebra.adjoin_range_eq_range_aeval] at hw; exact (AlgHom.mem_range _).1 hw
    exact hmem _ (q.coeff i).2
  choose G hG using hcoef
  refine ⟨q.natDegree + 1, G, ?_, ?_⟩
  · refine ⟨q.natDegree, Nat.lt_succ_self _, fun h0 => ?_⟩
    have := hG q.natDegree
    rw [h0, map_zero] at this
    have hlc : q.leadingCoeff = 0 := Subtype.ext this.symm
    exact hq0 (Polynomial.leadingCoeff_eq_zero.1 hlc)
  · rw [Polynomial.aeval_eq_sum_range] at hqz
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hqz
    rw [hG i]; rfl

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

lemma isBdd_of_mem_tensorSpan {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖)
    {z : MvPowerSeries (Fin m) P} (hz : z ∈ tensorSpan Ψ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs z := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact ⟨_, hc h⟩
  | zero => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  | add x y _ _ hx hy => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hx hy
  | smul c x _ hx => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul c hx

lemma algebraicIndependent_of_reductionsAlgIndependent {x : Fin m → MvPowerSeries (Fin m) P} (hx : ReductionsAlgIndependent x) :
    AlgebraicIndependent P x := by
  rw [algebraicIndependent_iff]
  intro G hG
  by_contra hne
  obtain ⟨I, hI⟩ := MvPolynomial.ne_zero_iff.1 hne
  obtain ⟨J, hJ⟩ := hx.2 G I
  rw [hG, map_zero, norm_zero] at hJ
  exact hI (norm_le_zero_iff.1 hJ)

lemma mem_range_algebraMap_of_isContractivePolydiscMap {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hctr : IsContractivePolydiscMap B η Ψ) :
    ∀ b ∈ B, Ψ b ∈ Set.range (algebraMap P (MvPowerSeries (Fin m) P)) := fun b hb =>
  ⟨η b, by rw [hctr.cst b hb, MvPowerSeries.algebraMap_apply]; rfl⟩

theorem supNormAttained_of_hasIndependentSpanCoords (B : IntermediateField k L) (y : Fin m → L) (hy : IsSeparatingTranscendenceBasisOver B y) (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hctr : IsContractivePolydiscMap B η Ψ)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hJ : HasIndependentSpanCoords Ψ) : SupNormAttained Ψ := by
  obtain ⟨x, hxSp, hxC⟩ := hJ
  have hB := mem_range_algebraMap_of_isContractivePolydiscMap hctr
  have hxi := algebraicIndependent_of_reductionsAlgIndependent hxC
  intro z hz
  have hzb := isBdd_of_mem_tensorSpan hctr.contr hz
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]⟩
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hzb hz0
  obtain ⟨a, ha⟩ := honto _ hs.le
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; linarith
  have hwSp : a⁻¹ • z ∈ tensorSpan Ψ := Submodule.smul_mem _ _ hz
  have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a⁻¹ • z) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ hzb
  have hw1 : Desingularization.NonarchimedeanAnalysis.supNorm (a⁻¹ • z) = 1 := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hzb, norm_inv, ha]; field_simp
  obtain ⟨n, G, hne, hrel⟩ := exists_aeval_relation_of_isAlgebraic hxi (fun a => Ψ (y a))
    (fun a => isAlgebraic_of_mem_tensorSpan B y hy Ψ hB (hxSp a)) (isAlgebraic_of_mem_tensorSpan B y hy Ψ hB hwSp)
  obtain ⟨I, hI⟩ := exists_norm_coeff_eq_one_of_aeval_relation hxC hwb hw1 n G hne hrel
  refine ⟨I, ?_⟩
  rw [coeff_smul, norm_mul, norm_inv, ha] at hI
  field_simp at hI
  linarith

end

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds
