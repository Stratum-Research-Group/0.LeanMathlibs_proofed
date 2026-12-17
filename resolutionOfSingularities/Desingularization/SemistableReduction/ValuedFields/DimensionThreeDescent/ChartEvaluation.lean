import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.TranslationRenormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_mul {σ : Type} {f g : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ 1)
    (hg : ∀ I, ‖coeff I g‖ ≤ 1) (I : σ →₀ ℕ) : ‖coeff I (f * g)‖ ≤ 1 := by
  classical
  simpa using norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma isIntegral_one {σ : Type} (I : σ →₀ ℕ) : ‖coeff I (1 : MvPowerSeries σ P)‖ ≤ 1 := by
  classical
  rw [coeff_one]
  split_ifs <;> simp

lemma isIntegral_pow {σ : Type} {f : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (k : ℕ)
    (I : σ →₀ ℕ) : ‖coeff I (f ^ k)‖ ≤ 1 := by
  induction k generalizing I with
  | zero => simpa using isIntegral_one I
  | succ k ih =>
    rw [pow_succ]
    exact isIntegral_mul ih hf I

lemma isIntegral_prod {σ : Type} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ P}
    (hf : ∀ i ∈ s, ∀ I, ‖coeff I (f i)‖ ≤ 1) (I : σ →₀ ℕ) : ‖coeff I (∏ i ∈ s, f i)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty => simpa using isIntegral_one I
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isIntegral_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) I

lemma coeff_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha1 : ∀ s I, ‖coeff I (a s)‖ ≤ 1)
    {f : MvPowerSeries σ P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) :
    ‖coeff e (subst a f)‖ ≤ C := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  have h1 : ‖coeff e (d.prod fun s e => (a s) ^ e)‖ ≤ 1 :=
    isIntegral_prod _ (fun s _ => isIntegral_pow (ha1 s) _) e
  calc ‖coeff d f‖ * ‖coeff e (d.prod fun s e => (a s) ^ e)‖ ≤ C * 1 :=
        mul_le_mul (hf d) h1 (norm_nonneg _) hC
    _ = C := mul_one C

lemma hasBoundedCoeffs_subst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha1 : ∀ s I, ‖coeff I (a s)‖ ≤ 1)
    {f : MvPowerSeries σ P} (hf : IsBounded f) : IsBounded (subst a f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, coeff_subst_le ha0 ha1 ((norm_nonneg _).trans (hC 0)) hC⟩
end

section
theorem ext_of_iso {R E F : Type u} [CommRing R] [IsDomain R] [NormedField E] [NormedField F]
    [CompleteSpace F] (α : R →+* E) (β : R →+* F) (hα : Function.Injective α)
    (hn : ∀ r, ‖β r‖ = ‖α r‖) (hd : ∀ (x : E) (ε : ℝ), 0 < ε → ∃ a b, ‖x - α a / α b‖ < ε) :
    ∃ φ : E →+* F, (∀ x, ‖φ x‖ = ‖x‖) ∧ ∀ r, φ (α r) = β r := by
  have hβ : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have : ‖α r‖ = 0 := by rw [← hn, hr, norm_zero]
    exact (injective_iff_map_eq_zero α).mp hα r (norm_eq_zero.mp this)
  let A : FractionRing R →+* E := IsFractionRing.lift hα
  let B : FractionRing R →+* F := IsFractionRing.lift hβ
  have hA : ∀ r, A (algebraMap R _ r) = α r := IsFractionRing.lift_algebraMap hα
  have hB : ∀ r, B (algebraMap R _ r) = β r := IsFractionRing.lift_algebraMap hβ
  have hAB : ∀ z, ‖B z‖ = ‖A z‖ := fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    rw [map_div₀, map_div₀, hA, hA, hB, hB, norm_div, norm_div, hn, hn]
  let e : FractionRing R ≃+* A.fieldRange :=
    RingEquiv.ofBijective A.rangeRestrictField A.rangeRestrictField_bijective
  let σ : A.fieldRange →+* F := B.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = B z := fun z => congrArg B (e.symm_apply_apply z)
  have hσn : ∀ x, ‖σ x‖ = ‖(x : E)‖ := fun x => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ, hAB]
    rfl
  have hu : UniformContinuous σ := (AddMonoidHomClass.isometry_of_norm σ hσn).uniformContinuous
  have hi : IsUniformInducing A.fieldRange.subtype :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hd' : DenseRange A.fieldRange.subtype := by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨a, b, hab⟩ := hd x ε hε
    refine ⟨e (algebraMap R _ a / algebraMap R _ b), ?_⟩
    have : (A.fieldRange.subtype (e (algebraMap R _ a / algebraMap R _ b)) : E) = α a / α b := by
      change A (algebraMap R _ a / algebraMap R _ b) = _
      rw [map_div₀, hA, hA]
    rw [this, dist_eq_norm]
    exact hab
  let φ : E →+* F := IsDenseInducing.extendRingHom hi hd' hu
  have hφ : ∀ x : A.fieldRange, φ x = σ x := fun x =>
    (hi.isDenseInducing hd').extend_eq hu.continuous x
  have hc : Continuous φ := (uniformContinuous_uniformly_extend hi hd' hu).continuous
  refine ⟨φ, fun x => ?_, fun r => ?_⟩
  · refine hd'.induction_on (p := fun x => ‖φ x‖ = ‖x‖) x
      (isClosed_eq hc.norm continuous_norm) fun y => ?_
    exact (congrArg norm (hφ y)).trans (hσn y)
  · have := hφ (e (algebraMap R _ r))
    have h2 : (A.fieldRange.subtype (e (algebraMap R _ r)) : E) = α r := by
      change A (algebraMap R _ r) = _
      rw [hA]
    change φ (A.fieldRange.subtype (e (algebraMap R _ r))) = _ at this
    rw [h2] at this
    rw [this, hσ, hB]
end

section
instance instIsDomainSeries {m : ℕ} {P : Type u} [Field P] : IsDomain (MvPowerSeries (Fin m) P) :=
  NoZeroDivisors.to_isDomain _

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {η : K →ₐ[k] P} {n j : ℕ}

lemma norm_unit_le (T : AffineSemistableModels.ReductionSetting p η n 0 j) (i : Fin j) : ‖(T.u i : P)‖ ≤ 1 :=
  (T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i

lemma shift_const (T : AffineSemistableModels.ReductionSetting p η n 0 j) (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.taylorExpansion_coeff, constantCoeff_C, sub_self]

lemma shift_isIntegral (T : AffineSemistableModels.ReductionSetting p η n 0 j) (i : Fin j) (I : Fin n ⊕ Fin 0 →₀ ℕ) :
    ‖coeff I (T.st i)‖ ≤ 1 := by
  classical
  rw [T.st_eq, map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (T.taylorExpansion_le _ I).trans (norm_unit_le T i)
  · rw [norm_neg, coeff_C]
    split_ifs <;> simp [norm_unit_le T i]

lemma hasSubst_shift (T : AffineSemistableModels.ReductionSetting p η n 0 j) : HasSubst T.st :=
  hasSubst_of_constantCoeff_zero (shift_const T)

lemma hasBoundedCoeffs_subst_shift (T : AffineSemistableModels.ReductionSetting p η n 0 j) {f : series j P} (hf : IsBounded f) :
    IsBounded (renormalization n (subst T.st f)) := hasBoundedCoeffs_rename (hasBoundedCoeffs_subst (shift_const T) (shift_isIntegral T) hf)

noncomputable def initialChartMap (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) : G'.O →+* G.E :=
  G.ψ.comp ((((renormalization n).toRingHom.comp (substAlgHom (hasSubst_shift T)).toRingHom).comp
    G'.O.val.toRingHom).codRestrict G.O fun f => (G.O_eq _).2 (by
      change IsBounded (renormalization n (substAlgHom (hasSubst_shift T) (f : series j P)))
      rw [coe_substAlgHom]
      exact hasBoundedCoeffs_subst_shift T ((G'.O_eq f).1 f.2)))

lemma evalHomZero_apply (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (f : G'.O) :
    initialChartMap T G G' f = G.ψ ⟨renormalization n (subst T.st (f : series j P)),
      (G.O_eq _).2 (hasBoundedCoeffs_subst_shift T ((G'.O_eq f).1 f.2))⟩ := by
  unfold initialChartMap
  rw [RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  change renormalization n (substAlgHom (hasSubst_shift T) (f : series j P)) = _
  rw [coe_substAlgHom]

lemma norm_evalHomZero (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (f : G'.O) :
    ‖initialChartMap T G G' f‖ = ‖G'.ψ f‖ := by
  have hf : IsBounded (f : series j P) := (G'.O_eq f).1 f.2
  rw [evalHomZero_apply, G.iso, G'.iso, supNorm_rename (hasBoundedCoeffs_subst (shift_const T) (shift_isIntegral T) hf), T.st_iso _ hf]

lemma sectionHom_injective {m : ℕ} (G' : GlobalFrame p m P) : Function.Injective G'.ψ := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : supNorm (f : series m P) = 0 := by rw [← G'.iso, hf, norm_zero]
  exact Subtype.ext (eq_zero_of_supNorm_eq_zero ((G'.O_eq f).1 f.2) h1)

theorem exists_evalHom (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) :
    ∃ φ : G'.E →+* G.E, (∀ x, ‖φ x‖ = ‖x‖) ∧ ∀ f, φ (G'.ψ f) = initialChartMap T G G' f :=
  ext_of_iso G'.ψ (initialChartMap T G G') (sectionHom_injective G') (norm_evalHomZero T G G') G'.dense

noncomputable def chartMap (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) : G'.E →+* G.E :=
  Classical.choose (exists_evalHom T G G')

lemma norm_evalHom (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (x : G'.E) :
    ‖chartMap T G G' x‖ = ‖x‖ := (Classical.choose_spec (exists_evalHom T G G')).1 x

lemma evalHom_comp_sectionHom (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (f : G'.O) :
    chartMap T G G' (G'.ψ f) = initialChartMap T G G' f := (Classical.choose_spec (exists_evalHom T G G')).2 f
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
