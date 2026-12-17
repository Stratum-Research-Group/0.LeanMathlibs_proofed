import Desingularization.SemistableReduction.WeightedGaussCompletion.TaylorEmbedding
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_mul_le_one {σ : Type} {f g : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ 1)
    (hg : ∀ I, ‖coeff I g‖ ≤ 1) (I : σ →₀ ℕ) : ‖coeff I (f * g)‖ ≤ 1 := by
  classical
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma norm_coeff_one_le_one {σ : Type} (I : σ →₀ ℕ) : ‖coeff I (1 : MvPowerSeries σ P)‖ ≤ 1 := by
  classical
  rw [coeff_one]
  split_ifs <;> simp

lemma norm_coeff_pow_le_one {σ : Type} {f : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (k : ℕ)
    (I : σ →₀ ℕ) : ‖coeff I (f ^ k)‖ ≤ 1 := by
  induction k generalizing I with
  | zero => simpa using norm_coeff_one_le_one I
  | succ k ih =>
    rw [pow_succ]
    exact norm_coeff_mul_le_one ih hf I

lemma norm_coeff_prod_le_one {σ : Type} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ P}
    (hf : ∀ i ∈ s, ∀ I, ‖coeff I (f i)‖ ≤ 1) (I : σ →₀ ℕ) : ‖coeff I (∏ i ∈ s, f i)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty => simpa using norm_coeff_one_le_one I
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact norm_coeff_mul_le_one (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) I

lemma norm_coeff_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha1 : ∀ s I, ‖coeff I (a s)‖ ≤ 1)
    {f : MvPowerSeries σ P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) :
    ‖coeff e (subst a f)‖ ≤ C := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst ha]
  have hfin := coeff_subst_finite ha f e
  rw [finsum_eq_sum _ hfin]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  have h1 : ‖coeff e (d.prod fun s e => (a s) ^ e)‖ ≤ 1 :=
    norm_coeff_prod_le_one _ (fun s _ => norm_coeff_pow_le_one (ha1 s) _) e
  calc ‖coeff d f‖ * ‖coeff e (d.prod fun s e => (a s) ^ e)‖ ≤ C * 1 :=
        mul_le_mul (hf d) h1 (norm_nonneg _) hC
    _ = C := mul_one C

lemma isBounded_subst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha1 : ∀ s I, ‖coeff I (a s)‖ ≤ 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, norm_coeff_subst_le ha0 ha1 ((norm_nonneg _).trans (hC 0)) hC⟩
end

section
theorem exists_isometric_extension {R E F : Type u} [CommRing R] [IsDomain R] [NormedField E] [NormedField F]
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
instance instIsDomainMvPowerSeries {m : ℕ} {P : Type u} [Field P] : IsDomain (MvPowerSeries (Fin m) P) :=
  NoZeroDivisors.to_isDomain _

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {η : K →ₐ[k] P} {n j : ℕ}

lemma norm_baseCoords_le_one (T : AffinoidFrames.TangentSetting p η n 0 j) (i : Fin j) : ‖(T.u i : P)‖ ≤ 1 :=
  (T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i

lemma constantCoeff_toDisc (T : AffinoidFrames.TangentSetting p η n 0 j) (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma norm_coeff_toDisc_le_one (T : AffinoidFrames.TangentSetting p η n 0 j) (i : Fin j) (I : Fin n ⊕ Fin 0 →₀ ℕ) :
    ‖coeff I (T.st i)‖ ≤ 1 := by
  classical
  rw [T.st_eq, map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (T.norm_coeff_taylor_le _ I).trans (norm_baseCoords_le_one T i)
  · rw [norm_neg, coeff_C]
    split_ifs <;> simp [norm_baseCoords_le_one T i]

lemma hasSubst_toDisc (T : AffinoidFrames.TangentSetting p η n 0 j) : HasSubst T.st :=
  hasSubst_of_constantCoeff_zero (constantCoeff_toDisc T)

lemma isBounded_renameSumEmpty_subst_toDisc (T : AffinoidFrames.TangentSetting p η n 0 j) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (renameSumEmpty n (subst T.st f)) := isBounded_renameSumEmpty (isBounded_subst (constantCoeff_toDisc T) (norm_coeff_toDisc_le_one T) hf)

noncomputable def substHom (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) : G'.O →+* G.E :=
  G.ψ.comp ((((renameSumEmpty n).toRingHom.comp (MvPowerSeries.substAlgHom (hasSubst_toDisc T)).toRingHom).comp
    G'.O.val.toRingHom).codRestrict G.O fun f => (G.O_eq _).2 (by
      change Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (renameSumEmpty n (MvPowerSeries.substAlgHom (hasSubst_toDisc T) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
      rw [coe_substAlgHom]
      exact isBounded_renameSumEmpty_subst_toDisc T ((G'.O_eq f).1 f.2)))

lemma substHom_apply (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (f : G'.O) :
    substHom T G G' f = G.ψ ⟨renameSumEmpty n (subst T.st (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)),
      (G.O_eq _).2 (isBounded_renameSumEmpty_subst_toDisc T ((G'.O_eq f).1 f.2))⟩ := by
  unfold substHom
  rw [RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  change renameSumEmpty n (MvPowerSeries.substAlgHom (hasSubst_toDisc T) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = _
  rw [coe_substAlgHom]

lemma norm_substHom (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (f : G'.O) :
    ‖substHom T G G' f‖ = ‖G'.ψ f‖ := by
  have hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G'.O_eq f).1 f.2
  rw [substHom_apply, G.iso, G'.iso, supNorm_renameSumEmpty (isBounded_subst (constantCoeff_toDisc T) (norm_coeff_toDisc_le_one T) hf), T.st_iso _ hf]

lemma psi_injective {m : ℕ} (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) : Function.Injective G'.ψ := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = 0 := by rw [← G'.iso, hf, norm_zero]
  exact Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero ((G'.O_eq f).1 f.2) h1)

theorem exists_isometric_extensionHom (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) :
    ∃ φ : G'.E →+* G.E, (∀ x, ‖φ x‖ = ‖x‖) ∧ ∀ f, φ (G'.ψ f) = substHom T G G' f :=
  exists_isometric_extension G'.ψ (substHom T G G') (psi_injective G') (norm_substHom T G G') G'.dense

noncomputable def extensionHom (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) : G'.E →+* G.E :=
  Classical.choose (exists_isometric_extensionHom T G G')

lemma norm_extensionHom (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (x : G'.E) :
    ‖extensionHom T G G' x‖ = ‖x‖ := (Classical.choose_spec (exists_isometric_extensionHom T G G')).1 x

lemma extensionHom_apply_psi (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (f : G'.O) :
    extensionHom T G G' (G'.ψ f) = substHom T G G' f := (Classical.choose_spec (exists_isometric_extensionHom T G G')).2 f
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
