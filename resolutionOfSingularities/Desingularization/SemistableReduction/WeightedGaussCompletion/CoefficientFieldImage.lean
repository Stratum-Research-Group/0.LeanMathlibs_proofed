import Desingularization.SemistableReduction.WeightedGaussCompletion.IsometricExtensionHom
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {E F : Type u} [NormedField E] [NormedField F] {σ : Type} [Fintype σ] [DecidableEq σ]
  {p : ℕ}

lemma orthonormalPBasis_map_of_surjective (f : E →+* F) (hf : ∀ x, ‖f x‖ = ‖x‖) (hs : Function.Surjective f)
    {z : σ → E} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => f (z m)) := by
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

instance instCharPO {m : ℕ} (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) [CharP P p] : CharP G'.O p :=
  charP_of_injective_algebraMap (algebraMap P G'.O).injective p

instance instCharPField {m : ℕ} (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) [CharP P p] : CharP G'.E p :=
  charP_of_injective G'.ψ (psi_injective G') p

noncomputable def extensionHomRange (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) : Subfield G.E :=
  (extensionHom T G G').fieldRange

noncomputable def toImageField (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) : G'.E →+* extensionHomRange T G G' :=
  (extensionHom T G G').rangeRestrictField

lemma coe_toImageField (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (x : G'.E) :
    ((toImageField T G G' x : extensionHomRange T G G') : G.E) = extensionHom T G G' x := rfl

lemma norm_toImageField (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (x : G'.E) :
    ‖toImageField T G G' x‖ = ‖x‖ := norm_extensionHom T G G' x

lemma toImageField_surjective (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) :
    Function.Surjective (toImageField T G G') := (extensionHom T G G').rangeRestrictField_bijective.2

lemma isComplete_extensionHomRange (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) :
    IsComplete (extensionHomRange T G G' : Set G.E) := by
  have hi : Isometry (extensionHom T G G') := AddMonoidHomClass.isometry_of_norm _ (norm_extensionHom T G G')
  have : (extensionHomRange T G G' : Set G.E) = Set.range (extensionHom T G G') := by
    ext x; simp [extensionHomRange]
  rw [this]
  exact hi.isUniformInducing.isComplete_range

variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))

noncomputable def thetaCoeffField : T.K' →+* extensionHomRange T G G' :=
  (toImageField T G G').comp (G'.ψ.comp (tay'.codRestrict G'.O fun x => (G'.O_eq _).2 ⟨‖x‖, htl x⟩))

lemma thetaCoeffField_apply (x : T.K') : thetaCoeffField T G G' tay' htl x =
    toImageField T G G' (G'.ψ ⟨tay' x, (G'.O_eq _).2 ⟨‖x‖, htl x⟩⟩) := rfl

include hte in
lemma coe_thetaCoeffField (x : T.K') : ((thetaCoeffField T G G' tay' htl x : extensionHomRange T G G') : G.E) = taylorEmbedding T G ⟨x, T.le₂ x.2⟩ := by
  rw [thetaCoeffField_apply, coe_toImageField, extensionHom_apply_psi, substHom_apply, taylorEmbedding_apply]
  congr 2
  simp only
  rw [hte]

include hte in
lemma norm_thetaCoeffField (x : T.K') : ‖thetaCoeffField T G G' tay' htl x‖ = ‖x‖ := by
  change ‖((thetaCoeffField T G G' tay' htl x : extensionHomRange T G G') : G.E)‖ = _
  rw [coe_thetaCoeffField T G G' tay' htl hte, norm_taylorEmbedding]
  rfl

include hte in
lemma thetaCoeffField_injective : Function.Injective (thetaCoeffField T G G' tay' htl) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have := norm_thetaCoeffField T G G' tay' htl hte x
  rw [hx, norm_zero] at this
  exact norm_eq_zero.mp this.symm
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)

lemma norm_psi_algebraMap {m : ℕ} (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) (c : P) :
    ‖G'.ψ (algebraMap P G'.O c)‖ = ‖c‖ := by
  rw [G'.iso]
  change Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) c) = _
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

include htl in
lemma mk_baseCoords_eq_algebraMap_add (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m) (i : Fin j) :
    (⟨tay' (T.u i), (G'.O_eq _).2 ⟨‖T.u i‖, htl (T.u i)⟩⟩ : G'.O) =
      algebraMap P G'.O (T.u i : P) + G'.u i := by
  apply Subtype.ext
  change tay' (T.u i) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T.u i : P) + (G'.u i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  rw [htu, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, G'.u_eq]

theorem orthonormalPBasis_thetaCoeffField_baseCoords (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m) (hroot : ∀ x : P, ∃ y, y ^ p = x) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => thetaCoeffField T G G' tay' htl (T.u i)) := by
  choose b hb using fun i => hroot (T.u i : P)
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    have h1 := norm_baseCoords_le_one T i
    rw [← hb i, norm_pow] at h1
    by_contra h; push_neg at h
    have : 1 < ‖b i‖ ^ p := one_lt_pow₀ h hp.out.ne_zero
    linarith
  have hw := orthonormalPBasis_pow_mul_add_pow (p := p) G'.opb (fun _ => 1) (fun i => G'.ψ (algebraMap P G'.O (b i)))
    (fun _ => by simp) (fun i => by rw [norm_psi_algebraMap]; exact hb1 i)
  have := orthonormalPBasis_map_of_surjective (toImageField T G G') (norm_toImageField T G G') (toImageField_surjective T G G') hw
  convert this using 2 with i
  rw [thetaCoeffField_apply, mk_baseCoords_eq_algebraMap_add T G' tay' htl htu i, map_add, ← map_pow, ← map_pow, hb, one_pow, one_mul,
    add_comm]
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
