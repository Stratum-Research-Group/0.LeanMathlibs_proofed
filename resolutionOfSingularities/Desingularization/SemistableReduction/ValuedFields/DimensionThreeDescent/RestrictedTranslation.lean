import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ChartEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {E F : Type u} [NormedField E] [NormedField F] {σ : Type} [Fintype σ] [DecidableEq σ]
  {p : ℕ}

lemma openBall_map_surjective (f : E →+* F) (hf : ∀ x, ‖f x‖ = ‖x‖) (hs : Function.Surjective f)
    {z : σ → E} (hz : IsOrthogonalBasis p z) : IsOrthogonalBasis p (fun m => f (z m)) := by
  refine ⟨fun y => ?_, fun c J => ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    obtain ⟨a, ha⟩ := hz.1 x
    exact ⟨fun I => f (a I), by rw [ha]; simp [map_sum, map_prod]⟩
  · choose c' hc' using fun I => hs (c I)
    obtain ⟨h1, h2⟩ := hz.2 c' J
    refine ⟨?_, fun m => by rw [hf]; exact h2 m⟩
    have e : (∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * c I ^ p) =
        f (∑ I, (∏ m, z m ^ (I m : ℕ)) * c' I ^ p) := by
      simp [map_sum, map_prod, hc']
    rw [e, hf, ← hc', hf]
    exact h1

lemma charP_of_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (p : ℕ) [CharP R p] : CharP S p := charP_of_injective_ringHom hf p
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {η : K →ₐ[k] P} {n j : ℕ}

instance instCharPRing {m : ℕ} (G' : GlobalFrame p m P) [CharP P p] : CharP G'.O p :=
  charP_of_injective_algebraMap (algebraMap P G'.O).injective p

instance instCharPExtensionField {m : ℕ} (G' : GlobalFrame p m P) [CharP P p] : CharP G'.E p :=
  charP_of_injective G'.ψ (sectionHom_injective G') p

noncomputable def firstExtensionField (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) : Subfield G.E :=
  (chartMap T G G').fieldRange

noncomputable def firstBasisVector (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) : G'.E →+* firstExtensionField T G G' :=
  (chartMap T G G').rangeRestrictField

lemma embedding_coe (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (x : G'.E) :
    ((firstBasisVector T G G' x : firstExtensionField T G G') : G.E) = chartMap T G G' x := rfl

lemma norm_embedding (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (x : G'.E) :
    ‖firstBasisVector T G G' x‖ = ‖x‖ := norm_evalHom T G G' x

lemma embedding_surjective (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) :
    Function.Surjective (firstBasisVector T G G') := (chartMap T G G').rangeRestrictField_bijective.2

lemma completeSpace_field (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) :
    IsComplete (firstExtensionField T G G' : Set G.E) := by
  have hi : Isometry (chartMap T G G') := AddMonoidHomClass.isometry_of_norm _ (norm_evalHom T G G')
  have : (firstExtensionField T G G' : Set G.E) = Set.range (chartMap T G G') := by
    ext x; simp [firstExtensionField]
  rw [this]
  exact hi.isUniformInducing.isComplete_range

variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (tay' : T.K' →+* series j P)
  (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))

noncomputable def reducedThetaSeries : T.K' →+* firstExtensionField T G G' :=
  (firstBasisVector T G G').comp (G'.ψ.comp (tay'.codRestrict G'.O fun x => (G'.O_eq _).2 ⟨‖x‖, htl x⟩))

lemma restrictedTranslation_apply (x : T.K') : reducedThetaSeries T G G' tay' htl x =
    firstBasisVector T G G' (G'.ψ ⟨tay' x, (G'.O_eq _).2 ⟨‖x‖, htl x⟩⟩) := rfl

include hte in
lemma restrictedTranslation_coe (x : T.K') : ((reducedThetaSeries T G G' tay' htl x : firstExtensionField T G G') : G.E) = thetaSeries T G ⟨x, T.le₂ x.2⟩ := by
  rw [restrictedTranslation_apply, embedding_coe, evalHom_comp_sectionHom, evalHomZero_apply, translation_apply]
  congr 2
  simp only
  rw [hte]

include hte in
lemma norm_restrictedTranslation (x : T.K') : ‖reducedThetaSeries T G G' tay' htl x‖ = ‖x‖ := by
  change ‖((reducedThetaSeries T G G' tay' htl x : firstExtensionField T G G') : G.E)‖ = _
  rw [restrictedTranslation_coe T G G' tay' htl hte, norm_translation]
  rfl

include hte in
lemma restrictedTranslation_injective : Function.Injective (reducedThetaSeries T G G' tay' htl) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := norm_restrictedTranslation T G G' tay' htl hte x
  rw [hx, norm_zero] at h
  exact norm_eq_zero.mp h.symm
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (tay' : T.K' →+* series j P)
  (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)

lemma sectionHom_C {m : ℕ} (G' : GlobalFrame p m P) (c : P) :
    ‖G'.ψ (algebraMap P G'.O c)‖ = ‖c‖ := by
  rw [G'.iso]
  change supNorm (algebraMap P (series m P) c) = _
  rw [algebraMap_powerSeries, supNorm_C]

include htl in
lemma taylor_unit_eq (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m) (i : Fin j) :
    (⟨tay' (T.u i), (G'.O_eq _).2 ⟨‖T.u i‖, htl (T.u i)⟩⟩ : G'.O) =
      algebraMap P G'.O (T.u i : P) + G'.u i := by
  apply Subtype.ext
  change tay' (T.u i) = algebraMap P (series j P) (T.u i : P) + (G'.u i : series j P)
  rw [htu, algebraMap_powerSeries, G'.u_eq]

theorem mem_openBall_restrictedTranslation_unit (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m) (hroot : ∀ x : P, ∃ y, y ^ p = x) :
    IsOrthogonalBasis p (fun i => reducedThetaSeries T G G' tay' htl (T.u i)) := by
  choose b hb using fun i => hroot (T.u i : P)
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    have h1 := norm_unit_le T i
    rw [← hb i, norm_pow] at h1
    by_contra h
    push_neg at h
    have : 1 < ‖b i‖ ^ p := one_lt_pow₀ h hp.out.ne_zero
    linarith
  have hw := affine_mem_openBall (p := p) G'.opb (fun _ => 1) (fun i => G'.ψ (algebraMap P G'.O (b i)))
    (fun _ => by simp) (fun i => by rw [sectionHom_C]; exact hb1 i)
  have h2 := openBall_map_surjective (firstBasisVector T G G') (norm_embedding T G G') (embedding_surjective T G G') hw
  convert h2 using 2 with i
  rw [restrictedTranslation_apply, taylor_unit_eq T G' tay' htl htu i, map_add, ← map_pow, ← map_pow, hb, one_pow, one_mul,
    add_comm]
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
