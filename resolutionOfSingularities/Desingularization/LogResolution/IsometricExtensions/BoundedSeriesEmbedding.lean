import Desingularization.LogResolution.IsometricExtensions.SubstitutionOrder
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

section
variable {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma embedding_injective : Function.Injective G.ψ := by
  refine (injective_iff_map_eq_zero G.ψ).2 fun f hf => ?_
  have h1 := G.iso f
  rw [hf, norm_zero] at h1
  exact Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero ((G.O_eq _).1 f.2) h1.symm)

lemma hasBoundedCoeffs_coe (f : G.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 f.2

instance instIsDomainO : IsDomain G.O := Function.Injective.isDomain G.ψ (embedding_injective G)

theorem exists_ringHom_norm_eq_extends (s : G.O →+* G.O) (hs : ∀ f, Desingularization.NonarchimedeanAnalysis.supNorm (s f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ∃ σ : G.E →+* G.E, (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ f, σ (G.ψ f) = G.ψ (s f) := by
  have hinj := embedding_injective G
  have hinjβ : Function.Injective (G.ψ.comp s) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    have h1 := G.iso (s f)
    rw [show G.ψ (s f) = (G.ψ.comp s) f from rfl, hf, norm_zero, hs] at h1
    exact Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe G f) h1.symm)
  let R := G.O
  let α : FractionRing R →+* G.E := IsFractionRing.lift hinj
  let β : FractionRing R →+* G.E := IsFractionRing.lift hinjβ
  have hα : ∀ f, α (algebraMap R _ f) = G.ψ f := IsFractionRing.lift_algebraMap hinj
  have hβ : ∀ f, β (algebraMap R _ f) = G.ψ (s f) := IsFractionRing.lift_algebraMap hinjβ
  have hαβ : ∀ z, ‖β z‖ = ‖α z‖ := fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    rw [map_div₀, map_div₀, hα, hα, hβ, hβ, norm_div, norm_div, G.iso, G.iso, G.iso, G.iso, hs, hs]
  let e : FractionRing R ≃+* α.fieldRange :=
    RingEquiv.ofBijective α.rangeRestrictField α.rangeRestrictField_bijective
  let σ : α.fieldRange →+* G.E := β.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = β z := fun z => congrArg β (e.symm_apply_apply z)
  have hσn : ∀ x, ‖σ x‖ = ‖(x : G.E)‖ := fun x => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ, hαβ]
    rfl
  have hu : UniformContinuous σ := (AddMonoidHomClass.isometry_of_norm σ hσn).uniformContinuous
  have hi : IsUniformInducing α.fieldRange.subtype := isUniformEmbedding_subtype_val.isUniformInducing
  have hd : DenseRange α.fieldRange.subtype := by
    rw [Metric.denseRange_iff]
    intro x r hr
    obtain ⟨a, b, hab⟩ := G.dense x r hr
    refine ⟨e (algebraMap R _ a / algebraMap R _ b), ?_⟩
    have he : α.fieldRange.subtype (e (algebraMap R _ a / algebraMap R _ b)) = G.ψ a / G.ψ b := by
      show α (algebraMap R _ a / algebraMap R _ b) = _
      rw [map_div₀, hα, hα]
    rw [he, dist_eq_norm]
    exact hab
  let J : G.E →+* G.E := IsDenseInducing.extendRingHom hi hd hu
  have hJ : ∀ x : α.fieldRange, J x = σ x := fun x =>
    (hi.isDenseInducing hd).extend_eq hu.continuous x
  have hc : Continuous J := (uniformContinuous_uniformly_extend hi hd hu).continuous
  have h1 : ∀ f, J (G.ψ f) = G.ψ (s f) := fun f => by
    have := hJ (e (algebraMap R _ f))
    rw [hσ, hβ] at this
    rw [← this]
    congr 1
    show G.ψ f = α (algebraMap R _ f)
    rw [hα]
  refine ⟨J, fun x => ?_, h1⟩
  refine hd.induction_on (p := fun x => ‖J x‖ = ‖x‖) x
    (isClosed_eq hc.norm continuous_norm) fun y => ?_
  exact (congrArg norm (hJ y)).trans (hσn y)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def constantToField (c : P) : G.E := G.ψ (algebraMap P G.O c)

lemma charP_field : CharP G.E p :=
  charP_of_injective_ringHom (f := G.ψ.comp (algebraMap P G.O)) (RingHom.injective _) p

lemma norm_embedding_coordinate_le_one (m : Fin j) : ‖G.ψ (G.u m)‖ ≤ 1 :=
  (G.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m

lemma constantCoeff_taylor (x : G.E) : constantCoeff (G.taylor x) = x := G.constantCoeff_taylor x

lemma taylor_constantToField [PerfectRing P p] (c : P) : G.taylor (constantToField G c) = C (constantToField G c) := by
  have := charP_field G
  have := charP_mvPowerSeries (j := j) (E := G.E) (p := p)
  ext J
  obtain ⟨N, hN⟩ : ∃ N, J.degree < p ^ N := ⟨J.degree, Nat.lt_pow_self hp.out.one_lt⟩
  set d : P := (iterateFrobeniusEquiv P p N).symm c
  have hd : c = d ^ p ^ N := by
    have := (iterateFrobeniusEquiv P p N).apply_symm_apply c
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
    exact this.symm
  have hc : constantToField G c = constantToField G d ^ p ^ N := by simp only [constantToField, hd, map_pow]
  have hs : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 (G.taylor (constantToField G d) - C (constantToField G d)) := by
    rw [hasOrderAtLeast_one_iff, map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
  have h2 : G.taylor (constantToField G c) = (G.taylor (constantToField G d) - C (constantToField G d)) ^ p ^ N + C (constantToField G c) := by
    rw [hc, map_pow, map_pow, ← add_pow_char_pow, sub_add_cancel]
  rw [h2, map_add, (hs.pow (p ^ N)) J (by omega), zero_add]

variable {G}

noncomputable def substRingHom {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (W m) = 0)
    (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g)) : G.O →+* G.O where
  toFun f := ⟨subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 (hb _ (hasBoundedCoeffs_coe G f))⟩
  map_one' := Subtype.ext (by
    show subst W ((1 : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1
    rw [OneMemClass.coe_one, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_one])
  map_mul' f g := Subtype.ext (by
    show subst W (((f * g : G.O)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * subst W (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [MulMemClass.coe_mul, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_mul])
  map_zero' := Subtype.ext (by
    show subst W ((0 : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0
    rw [ZeroMemClass.coe_zero, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_zero])
  map_add' f g := Subtype.ext (by
    show subst W (((f + g : G.O)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + subst W (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [AddMemClass.coe_add, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_add])

lemma coe_substRingHom {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (W m) = 0)
    (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g)) (f : G.O) :
    ((substRingHom (G := G) h0 hb f : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

theorem exists_ringHom_norm_eq_of_subst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (W m) = 0)
    (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst W g) = Desingularization.NonarchimedeanAnalysis.supNorm g) :
    ∃ σ : G.E →+* G.E, (∀ x, ‖σ x‖ = ‖x‖) ∧
      ∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → σ (G.ψ f) = G.ψ f' := by
  obtain ⟨σ, hσ, h1⟩ := exists_ringHom_norm_eq_extends G (substRingHom (G := G) h0 fun g hg => (hb g hg).1)
    fun f => (hb _ (hasBoundedCoeffs_coe G f)).2
  refine ⟨σ, hσ, fun f f' hf => ?_⟩
  rw [h1]; congr 1; exact Subtype.ext hf.symm

theorem taylor_map_eq_subst (σ : G.E →+* G.E) (x : G.E) :
    G.taylor (σ x) = subst (fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m))))
      (map σ (G.taylor x)) := by
  have := charP_field G
  set W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m)))
  have hW0 : ∀ m, constantCoeff (W m) = 0 := fun m => by
    simp only [W, map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
  have ha := hasSubst_of_constantCoeff_zero hW0
  let φ₂ : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
    (MvPowerSeries.substAlgHom ha : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E →ₐ[G.E] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E).toRingHom.comp ((map σ).comp G.taylor)
  have hφ₂ : ∀ y, φ₂ y = subst W (map σ (G.taylor y)) := fun y => by
    show MvPowerSeries.substAlgHom ha _ = _; rw [coe_substAlgHom]; rfl
  have := ringHom_ext_of_isOrthonormalPBasis G.opb (G.taylor.comp σ) φ₂ (fun y => by
      rw [hφ₂, constantCoeff_subst_of_constantCoeff_eq_zero hW0]
      simp only [RingHom.comp_apply, constantCoeff_taylor, constantCoeff_map])
    (fun m => by
      rw [hφ₂, G.taylor_coordinate, map_add, map_C, map_X, ← coe_substAlgHom ha, map_add,
        coe_substAlgHom, subst_X ha, MvPowerSeries.subst_C]
      simp only [W, RingHom.comp_apply]; ring)
  rw [← hφ₂, ← this]; rfl

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz
