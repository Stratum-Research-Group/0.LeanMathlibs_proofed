import Desingularization.SemistableReduction.InitialFrames.PBasisExpansionEquiv
import Desingularization.SemistableReduction.TaylorPolydiscs.UniqueTaylorMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TaylorEvaluationFrames

section
lemma matrix_map_inv {F₁ F₂ : Type u} [Field F₁] [Field F₂] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : F₁ →+* F₂) (A : Matrix ι ι F₁) : (A.map f)⁻¹ = A⁻¹.map f := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  rw [← RingHom.mapMatrix_apply f A, ← RingHom.map_adjugate, ← RingHom.map_det, ← map_inv₀ f]
  ext a b
  simp [Matrix.map_apply, Matrix.smul_apply]

lemma matrix_map_mul_inv {F₁ F₂ : Type u} [Field F₁] [Field F₂] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : F₁ →+* F₂) (A B : Matrix ι ι F₁) : A.map f * (B.map f)⁻¹ = (A * B⁻¹).map f := by
  rw [matrix_map_inv, ← Matrix.map_mul]
end

section
variable {P : Type u} [NormedField P] {j : ℕ} (K' : Subfield P) (tay' : K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  (h5 : ∀ (x : K') I, coeff I (tay' x) ∈ K')

lemma map_subtype_injective : Function.Injective (MvPowerSeries.map (σ := Fin j) K'.subtype) := by
  intro f g h
  ext I
  have := congrArg (coeff I) h
  simpa [MvPowerSeries.coeff_map] using this

noncomputable def taylorCoeffFieldFun (x : K') : MvPowerSeries (Fin j) K' := fun I => ⟨coeff I (tay' x), h5 x I⟩

lemma map_subtype_taylorCoeffFieldFun (x : K') : MvPowerSeries.map K'.subtype (taylorCoeffFieldFun K' tay' h5 x) = tay' x := by
  ext I; rfl

noncomputable def taylorCoeffField : K' →+* MvPowerSeries (Fin j) K' where
  toFun := taylorCoeffFieldFun K' tay' h5
  map_one' := map_subtype_injective K' (by rw [map_one, map_subtype_taylorCoeffFieldFun, map_one])
  map_mul' x y := map_subtype_injective K' (by rw [map_mul, map_subtype_taylorCoeffFieldFun, map_subtype_taylorCoeffFieldFun, map_subtype_taylorCoeffFieldFun, map_mul])
  map_zero' := map_subtype_injective K' (by rw [map_zero, map_subtype_taylorCoeffFieldFun, map_zero])
  map_add' x y := map_subtype_injective K' (by rw [map_add, map_subtype_taylorCoeffFieldFun, map_subtype_taylorCoeffFieldFun, map_subtype_taylorCoeffFieldFun, map_add])

lemma map_subtype_taylorCoeffField (x : K') : MvPowerSeries.map K'.subtype (taylorCoeffField K' tay' h5 x) = tay' x :=
  map_subtype_taylorCoeffFieldFun K' tay' h5 x

lemma coe_coeff_taylorCoeffField (x : K') (I : Fin j →₀ ℕ) : ((coeff I (taylorCoeffField K' tay' h5 x) : K') : P) = coeff I (tay' x) := rfl

lemma isTaylorMap_taylorCoeffField (u : Fin j → K') (hc : ∀ x, constantCoeff (tay' x) = x)
    (hu : ∀ m, tay' (u m) = C (u m : P) + X m) (hl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) :
    IsTaylorMap u (taylorCoeffField K' tay' h5) := by
  refine ⟨fun x => Subtype.ext ?_, fun m => map_subtype_injective K' ?_, fun x I => hl x I⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coe_coeff_taylorCoeffField,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
  · rw [map_subtype_taylorCoeffField, hu, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma norm_map_algebraMap (a : P) : ‖G.ψ (algebraMap P G.O a)‖ = ‖a‖ := by
  rw [G.iso, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

theorem exists_isometric_extension_conj_taylorEval (hBE : ExistsBigExtension.{u} k) (hUE : IsometryExtends.{u}) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {H : Type u} [NormedField H]
    [IsUltrametricDist H] (T₁ : G.E →+* H) (hT : ∀ x, ‖T₁ x‖ = ‖x‖) :
    ∃ (E : BigIsometricExtension k P) (jj : H →+* E.Q) (γ : E.Q ≃+* E.Q), IsIsometric jj ∧ IsIsometric γ ∧
      (∀ x : P, E.i x = jj (T₁ (G.ψ (algebraMap P G.O x)))) ∧
      ∀ x : Y.T.K', γ (E.i x) = jj (T₁ (taylorEval Y G x)) := by
  letI alg : Algebra k H := (((T₁.comp G.ψ).comp (algebraMap P G.O)).comp (algebraMap k P)).toAlgebra
  obtain ⟨Q, nfQ, umQ, algQ, jj, hbigQ, hisoJ, hcard⟩ := hBE H (fun c hc => by
      rw [RingHom.algebraMap_toAlgebra]
      simp only [RingHom.comp_apply]
      rw [hT, norm_map_algebraMap, hb.triv c hc]) (max (Cardinal.mk Y.T.K') Cardinal.aleph0)
  let i₀ : P →ₐ[k] H := { toRingHom := (T₁.comp G.ψ).comp (algebraMap P G.O), commutes' := fun c => rfl }
  have hi₀ : ∀ x, ‖i₀ x‖ = ‖x‖ := fun x => by
    show ‖T₁ (G.ψ (algebraMap P G.O x))‖ = _; rw [hT, norm_map_algebraMap]
  let E : BigIsometricExtension k P := ⟨Q, hbigQ, jj.comp i₀, fun x => by
    show ‖jj (i₀ x)‖ = _; rw [hisoJ, hi₀]⟩
  let ι : Y.T.K' →+* Q := (E.i : P →+* Q).comp Y.T.K'.subtype
  let φ₁ : Y.T.K' →+* Q := (jj : H →+* Q).comp (T₁.comp (taylorEval Y G))
  let e₀ : Y.T.K' ≃+* ι.fieldRange := ι.rangeRestrictFieldEquiv
  have he₀ : ∀ x, ((e₀ x : ι.fieldRange) : Q) = ι x := fun x => rfl
  have hιn : ∀ x, ‖ι x‖ = ‖(x : P)‖ := fun x => E.iso _
  have hφn : ∀ x, ‖φ₁ x‖ = ‖(x : P)‖ := fun x => by
    show ‖jj (T₁ (taylorEval Y G x))‖ = _; rw [hisoJ, hT, norm_taylorEval]
  obtain ⟨γ, hγ, hγσ⟩ := hUE Q ⟨hbigQ.ac, hbigQ.sph, hbigQ.onto⟩ ι.fieldRange
    (φ₁.comp (e₀.symm : ι.fieldRange →+* Y.T.K')) (fun y => by
      obtain ⟨x, rfl⟩ := e₀.surjective y
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
      rw [he₀, hφn, hιn])
    (Or.inl ⟨(le_max_right _ _).trans_lt hcard, by
      rw [← Cardinal.mk_congr e₀.toEquiv]; exact (le_max_left _ _).trans_lt hcard⟩)
  refine ⟨E, jj, γ, hisoJ, hγ, fun x => rfl, fun x => ?_⟩
  have := hγσ (e₀ x)
  rw [he₀] at this
  rw [show E.i x = ι x from rfl, this]
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

theorem isSeparatedAtOne_frameMatrixImage [CharP k p] [Fact p.Prime] (hBE : ExistsBigExtension.{u} k) (hUE : IsometryExtends.{u})
    (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h5 : ∀ (x : Y.T.K') I, coeff I (Y.tay' x) ∈ Y.T.K')
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F)
    {r₂ : ℕ} (b₂ : Fin r₂ → Y.T.K')
    (hsep : ∀ (E : BigIsometricExtension k P) (e : Fin j → E.Q) (φ : Y.T.K' →+* E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e →
      (∀ x, φ x = Desingularization.NonarchimedeanAnalysis.evalTsum e (map (E.i : P →+* E.Q) (Y.tay' x))) →
      (∀ x : Y.T.K', (x : P) ∈ η '' Y.T.B₀ → φ x = E.i x) → (∀ s, φ (b₂ s) = E.i (b₂ s)) →
      UnipotentFrames.MatrixDistLe (F.A.map E.i) (Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩) 1 → e = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β (frameMatrixImage Y G F) (appendImages Y G Δ.b b₂) 1 := by
  intro H _ _ _ T₁ T₂ d hd ⟨hag, hdist⟩ hb hdl
  have hc0 : 0 ≤ max d 0 := le_max_right _ _
  have hc1 : max d 0 < 1 := max_lt hd one_pos
  have hdist' : ∀ x, ‖T₂ x - T₁ x‖ ≤ max d 0 * ‖x‖ := fun x =>
    (hdist x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨E, jj, γ, hjj, hγ, hEi, hγι⟩ := exists_isometric_extension_conj_taylorEval Y G hBE hUE Y.T.big T₁ (fun x => (hag.1 x).1)
  have hγs : ∀ y, ‖γ.symm y‖ = ‖y‖ := fun y => by rw [← hγ (γ.symm y), γ.apply_symm_apply]
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have := charP_coeffField (k := k) Y
  let ι : Y.T.K' →+* E.Q := (E.i : P →+* E.Q).comp Y.T.K'.subtype
  let φ : Y.T.K' →+* E.Q := (γ.symm.toRingHom).comp ((jj : H →+* E.Q).comp (T₂.comp (taylorEval Y G)))
  have hι : ∀ x, ι x = γ.symm (jj (T₁ (taylorEval Y G x))) := fun x => by
    rw [← hγι x, γ.symm_apply_apply]; rfl
  have hφ : ∀ x, φ x = γ.symm (jj (T₂ (taylorEval Y G x))) := fun x => rfl
  have hφι : ∀ x, ‖φ x - ι x‖ ≤ max d 0 * ‖x‖ := fun x => by
    rw [hφ, hι, ← map_sub, hγs, ← map_sub, hjj]
    exact (hdist' _).trans (le_of_eq (by rw [norm_taylorEval]; rfl))
  have hu1 : ∀ i, ‖(Y.T.u i : P)‖ ≤ 1 := fun i =>
    ((Y.T.opb.2 0 fun _ => ⟨0, (Fact.out : p.Prime).pos⟩).2 i)
  let z : Fin j → E.Q := fun m => φ (Y.T.u m) - ι (Y.T.u m)
  have hz : ∀ m, ‖z m‖ ≤ max d 0 := fun m =>
    (hφι _).trans (mul_le_of_le_one_right hc0 (hu1 m))
  have hTay := isTaylorMap_taylorCoeffField Y.T.K' Y.tay' h5 Y.T.u Y.tay'_c Y.tay'_u Y.tay'_le
  obtain ⟨φ', hφ'u, hφ'd, hφ'sum⟩ := (taylorMapUniquenessDisplacement (p := p) Y.T.K' (Fin j) Y.T.u Y.T.opb E.Q ι
    (fun x => le_of_eq (E.iso _))).2 inferInstance _ hTay z (max d 0) hc0 hc1 hz
  have hφeq : φ' = φ := (taylorMapUniquenessDisplacement (p := p) Y.T.K' (Fin j) Y.T.u Y.T.opb E.Q φ
    (fun x => le_of_eq (by rw [hφ, hγs, hjj, (hag.1 _).2, norm_taylorEval]; rfl))).1 φ' (max d 0) hc1
    (fun x => by
      have h1 := hφ'd x
      have h2 := hφι x
      have : φ' x - φ x = (φ' x - ι x) - (φ x - ι x) := by ring
      rw [this]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2)))
    (fun m => by rw [hφ'u]; simp [z])
  have hev : ∀ x, φ x = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (Y.tay' x)) := fun x => by
    rw [← hφeq]; unfold Desingularization.NonarchimedeanAnalysis.evalTsum; rw [← (hφ'sum x).tsum_eq]
    congr 1
  have hφE : ∀ x, T₁ (taylorEval Y G x) = T₂ (taylorEval Y G x) → φ x = E.i x := fun x h => by
    rw [hφ, ← h, ← hγι, γ.symm_apply_apply]
  let ρ : H →+* E.Q := (γ.symm.toRingHom).comp (jj : H →+* E.Q)
  have hρ : ∀ y, ‖ρ y‖ = ‖y‖ := fun y => by
    show ‖γ.symm (jj y)‖ = _; rw [hγs, hjj]
  have hA : F.A.map E.i = ((frameMatrixImage Y G F).map T₁).map ρ := by
    ext a l
    simp only [Matrix.map_apply, frameMatrixImage, Matrix.of_apply]
    exact hι ⟨F.A a l, F.A_mem a l⟩
  have hB : (Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩) = ((frameMatrixImage Y G F).map T₂).map ρ := by
    ext a l; rfl
  have hz0 := hsep E z φ (fun m => (hz m).trans_lt hc1) hev
    (by
      rintro x ⟨h, hh, hx⟩
      obtain ⟨hx', h'⟩ := (mem_eqLocusSubfield_iff Y G T₁ T₂ _).1 (map_mem_eqLocusSubfield_of_mem_baseField Y G h4 h6 β hβ T₁ T₂ hag.2.1 hag.2.2 h hh)
      have hxe : (⟨η h, hx'⟩ : Y.T.K') = x := Subtype.ext hx
      rw [hxe] at h'
      exact hφE x h')
    (fun s => hφE _ (by have := hb (Fin.natAdd Δ.r s); simpa [appendImages] using this))
    (by
      rw [hA, hB]
      intro a l
      rw [matrix_map_mul_inv, matrix_map_mul_inv, Matrix.map_apply, Matrix.map_apply, hρ, hρ]
      exact ⟨(hdl.2 a l).2, (hdl.2 a l).1⟩)
  have hTu : ∀ m, T₂ (G.ψ (G.u m)) = T₁ (G.ψ (G.u m)) := fun m => by
    have h1 : z m = 0 := congrFun hz0 m
    have h2 : φ (Y.T.u m) = ι (Y.T.u m) := sub_eq_zero.1 h1
    rw [hφ, hι] at h2
    have h3 := jj.injective (γ.symm.injective h2)
    rw [taylorEval_baseCoords, map_add, map_add, hag.2.1] at h3
    exact add_left_cancel h3
  have := charP_extensionField (k := k) G
  exact ((taylorMapUniquenessDisplacement (p := p) G.E (Fin j) (fun m => G.ψ (G.u m)) G.opb H T₁
    (fun x => (hag.1 x).1.le)).1 T₂ (max d 0) hc1 hdist' hTu).symm

end
end Desingularization.SemistableReduction.AffinoidFrames.TaylorEvaluationFrames
