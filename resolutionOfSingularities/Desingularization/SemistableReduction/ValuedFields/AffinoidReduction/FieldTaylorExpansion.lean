import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.MatrixSolution
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorExpansion
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases

section
lemma map_inv_matrix {F₁ F₂ : Type u} [Field F₁] [Field F₂] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : F₁ →+* F₂) (A : Matrix ι ι F₁) : (A.map f)⁻¹ = A⁻¹.map f := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  rw [← RingHom.mapMatrix_apply f A, ← RingHom.map_adjugate, ← RingHom.map_det, ← map_inv₀ f]
  ext a b
  simp [Matrix.map_apply, Matrix.smul_apply]

lemma map_mul_inv_matrix {F₁ F₂ : Type u} [Field F₁] [Field F₂] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : F₁ →+* F₂) (A B : Matrix ι ι F₁) : A.map f * (B.map f)⁻¹ = (A * B⁻¹).map f := by
  rw [map_inv_matrix, ← Matrix.map_mul]
end

section
variable {P : Type u} [NormedField P] {j : ℕ} (K' : Subfield P) (tay' : K' →+* series j P)
  (h5 : ∀ (x : K') I, coeff I (tay' x) ∈ K')

lemma map_sub_injective : Function.Injective (MvPowerSeries.map (σ := Fin j) K'.subtype) := by
  intro f g h
  ext I
  have := congrArg (coeff I) h
  simpa [MvPowerSeries.coeff_map] using this

noncomputable def taylorExpansionFieldMap (x : K') : MvPowerSeries (Fin j) K' := fun I => ⟨coeff I (tay' x), h5 x I⟩

lemma map_expansion_apply (x : K') : MvPowerSeries.map K'.subtype (taylorExpansionFieldMap K' tay' h5 x) = tay' x := by
  ext I; rfl

noncomputable def taylorExpansionField : K' →+* MvPowerSeries (Fin j) K' where
  toFun := taylorExpansionFieldMap K' tay' h5
  map_one' := map_sub_injective K' (by rw [map_one, map_expansion_apply, map_one])
  map_mul' x y := map_sub_injective K' (by rw [map_mul, map_expansion_apply, map_expansion_apply, map_expansion_apply, map_mul])
  map_zero' := map_sub_injective K' (by rw [map_zero, map_expansion_apply, map_zero])
  map_add' x y := map_sub_injective K' (by rw [map_add, map_expansion_apply, map_expansion_apply, map_expansion_apply, map_add])

lemma map_expansion (x : K') : MvPowerSeries.map K'.subtype (taylorExpansionField K' tay' h5 x) = tay' x :=
  map_expansion_apply K' tay' h5 x

lemma coe_coeff_expansion (x : K') (I : Fin j →₀ ℕ) : ((coeff I (taylorExpansionField K' tay' h5 x) : K') : P) = coeff I (tay' x) := rfl

lemma isExpansion_expansion (u : Fin j → K') (hc : ∀ x, constantCoeff (tay' x) = x)
    (hu : ∀ m, tay' (u m) = C (u m : P) + X m) (hl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) :
    IsTaylorSeries u (taylorExpansionField K' tay' h5) := by
  refine ⟨fun x => Subtype.ext ?_, fun m => map_sub_injective K' ?_, fun x I => hl x I⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coe_coeff_expansion,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
  · rw [map_expansion, hu, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ) (G : GlobalFrame p j P)

lemma norm_algHom_eq (a : P) : ‖G.ψ (algebraMap P G.O a)‖ = ‖a‖ := by
  rw [G.iso, coe_algebraMap, SeriesComposition.supNorm_C]

theorem ext_automorphism (hBE : largeExtension.{u} k) (hUE : universalExtension.{u}) (hb : LargeAction k P) {H : Type u} [NormedField H]
    [IsUltrametricDist H] (T₁ : G.E →+* H) (hT : ∀ x, ‖T₁ x‖ = ‖x‖) :
    ∃ (E : FieldExtensionData k P) (jj : H →+* E.Q) (γ : E.Q ≃+* E.Q), iso jj ∧ iso γ ∧
      (∀ x : P, E.i x = jj (T₁ (G.ψ (algebraMap P G.O x)))) ∧
      ∀ x : Y.T.K', γ (E.i x) = jj (T₁ (theta Y G x)) := by
  letI alg : Algebra k H := (((T₁.comp G.ψ).comp (algebraMap P G.O)).comp (algebraMap k P)).toAlgebra
  obtain ⟨Q, nfQ, umQ, algQ, jj, hbigQ, hisoJ, hcard⟩ := hBE H (max (Cardinal.mk Y.T.K') Cardinal.aleph0)
  let i₀ : P →ₐ[k] H := { toRingHom := (T₁.comp G.ψ).comp (algebraMap P G.O), commutes' := fun c => rfl }
  have hi₀ : ∀ x, ‖i₀ x‖ = ‖x‖ := fun x => by
    show ‖T₁ (G.ψ (algebraMap P G.O x))‖ = _; rw [hT, norm_algHom_eq]
  let E : FieldExtensionData k P := ⟨Q, hbigQ, jj.comp i₀, fun x => by
    show ‖jj (i₀ x)‖ = _; rw [hisoJ, hi₀]⟩
  let ι : Y.T.K' →+* Q := (E.i : P →+* Q).comp Y.T.K'.subtype
  let φ₁ : Y.T.K' →+* Q := (jj : H →+* Q).comp (T₁.comp (theta Y G))
  let e₀ : Y.T.K' ≃+* ι.fieldRange := ι.rangeRestrictFieldEquiv
  have he₀ : ∀ x, ((e₀ x : ι.fieldRange) : Q) = ι x := fun x => rfl
  have hιn : ∀ x, ‖ι x‖ = ‖(x : P)‖ := fun x => E.iso _
  have hφn : ∀ x, ‖φ₁ x‖ = ‖(x : P)‖ := fun x => by
    show ‖jj (T₁ (theta Y G x))‖ = _; rw [hisoJ, hT, norm_theta]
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
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ) (G : GlobalFrame p j P)

theorem separable_at_one [CharP k p] [Fact p.Prime] (hBE : largeExtension.{u} k) (hUE : universalExtension.{u})
    (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h5 : ∀ (x : Y.T.K') I, coeff I (Y.tay' x) ∈ Y.T.K')
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : series j P) = Y.β' m) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F)
    {r₂ : ℕ} (b₂ : Fin r₂ → Y.T.K')
    (hsep : ∀ (E : FieldExtensionData k P) (e : Fin j → E.Q) (φ : Y.T.K' →+* E.Q), IsInDomain e →
      (∀ x, φ x = evalAt e (map (E.i : P →+* E.Q) (Y.tay' x))) →
      (∀ x : Y.T.K', (x : P) ∈ η '' Y.T.B₀ → φ x = E.i x) → (∀ s, φ (b₂ s) = E.i (b₂ s)) →
      DimensionThree.LiesWithin (F.A.map E.i) (Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩) 1 → e = 0) :
    IsSeparatedAt G β (thetaModule Y G F) (thetaBasis Y G Δ.b b₂) 1 := by
  intro H _ _ _ T₁ T₂ d hd ⟨hag, hdist⟩ hb hdl
  have hc0 : 0 ≤ max d 0 := le_max_right _ _
  have hc1 : max d 0 < 1 := max_lt hd one_pos
  have hdist' : ∀ x, ‖T₂ x - T₁ x‖ ≤ max d 0 * ‖x‖ := fun x =>
    (hdist x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨E, jj, γ, hjj, hγ, hEi, hγι⟩ := ext_automorphism Y G hBE hUE Y.T.big T₁ (fun x => (hag.1 x).1)
  have hγs : ∀ y, ‖γ.symm y‖ = ‖y‖ := fun y => by rw [← hγ (γ.symm y), γ.apply_symm_apply]
  have : CompleteSpace E.Q := SeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have := charP_of_extension (k := k) Y
  let ι : Y.T.K' →+* E.Q := (E.i : P →+* E.Q).comp Y.T.K'.subtype
  let φ : Y.T.K' →+* E.Q := (γ.symm.toRingHom).comp ((jj : H →+* E.Q).comp (T₂.comp (theta Y G)))
  have hι : ∀ x, ι x = γ.symm (jj (T₁ (theta Y G x))) := fun x => by
    rw [← hγι x, γ.symm_apply_apply]; rfl
  have hφ : ∀ x, φ x = γ.symm (jj (T₂ (theta Y G x))) := fun x => rfl
  have hφι : ∀ x, ‖φ x - ι x‖ ≤ max d 0 * ‖x‖ := fun x => by
    rw [hφ, hι, ← map_sub, hγs, ← map_sub, hjj]
    exact (hdist' _).trans (le_of_eq (by rw [norm_theta]; rfl))
  have hu1 : ∀ i, ‖(Y.T.u i : P)‖ ≤ 1 := fun i =>
    ((Y.T.opb.2 0 fun _ => ⟨0, (Fact.out : p.Prime).pos⟩).2 i)
  let z : Fin j → E.Q := fun m => φ (Y.T.u m) - ι (Y.T.u m)
  have hz : ∀ m, ‖z m‖ ≤ max d 0 := fun m =>
    (hφι _).trans (mul_le_of_le_one_right hc0 (hu1 m))
  have hTay := isExpansion_expansion Y.T.K' Y.tay' h5 Y.T.u Y.tay'_c Y.tay'_u Y.tay'_le
  obtain ⟨φ', hφ'u, hφ'd, hφ'sum⟩ := (unitSeries_eq (p := p) Y.T.K' (Fin j) Y.T.u Y.T.opb E.Q ι
    (fun x => le_of_eq (E.iso _))).2 inferInstance _ hTay z (max d 0) hc0 hc1 hz
  have hφeq : φ' = φ := (unitSeries_eq (p := p) Y.T.K' (Fin j) Y.T.u Y.T.opb E.Q φ
    (fun x => le_of_eq (by rw [hφ, hγs, hjj, (hag.1 _).2, norm_theta]; rfl))).1 φ' (max d 0) hc1
    (fun x => by
      have h1 := hφ'd x
      have h2 := hφι x
      have : φ' x - φ x = (φ' x - ι x) - (φ x - ι x) := by ring
      rw [this]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2)))
    (fun m => by rw [hφ'u]; simp [z])
  have hev : ∀ x, φ x = evalAt z (map (E.i : P →+* E.Q) (Y.tay' x)) := fun x => by
    rw [← hφeq]; unfold evalAt; rw [← (hφ'sum x).tsum_eq]
    congr 1
  have hφE : ∀ x, T₁ (theta Y G x) = T₂ (theta Y G x) → φ x = E.i x := fun x h => by
    rw [hφ, ← h, ← hγι, γ.symm_apply_apply]
  let ρ : H →+* E.Q := (γ.symm.toRingHom).comp (jj : H →+* E.Q)
  have hρ : ∀ y, ‖ρ y‖ = ‖y‖ := fun y => by
    show ‖γ.symm (jj y)‖ = _; rw [hγs, hjj]
  have hA : F.A.map E.i = ((thetaModule Y G F).map T₁).map ρ := by
    ext a l
    simp only [Matrix.map_apply, thetaModule, Matrix.of_apply]
    exact hι ⟨F.A a l, F.A_mem a l⟩
  have hB : (Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩) = ((thetaModule Y G F).map T₂).map ρ := by
    ext a l; rfl
  have hz0 := hsep E z φ (fun m => (hz m).trans_lt hc1) hev
    (by
      rintro x ⟨h, hh, hx⟩
      obtain ⟨hx', h'⟩ := (mem_equalizer Y G T₁ T₂ _).1 (base_eq_equalizer Y G h4 h6 β hβ T₁ T₂ hag.2.1 hag.2.2 h hh)
      have hxe : (⟨η h, hx'⟩ : Y.T.K') = x := Subtype.ext hx
      rw [hxe] at h'
      exact hφE x h')
    (fun s => hφE _ (by have := hb (Fin.natAdd Δ.r s); simpa [thetaBasis] using this))
    (by
      rw [hA, hB]
      intro a l
      rw [map_mul_inv_matrix, map_mul_inv_matrix, Matrix.map_apply, Matrix.map_apply, hρ, hρ]
      exact ⟨(hdl.2 a l).2, (hdl.2 a l).1⟩)
  have hTu : ∀ m, T₂ (G.ψ (G.u m)) = T₁ (G.ψ (G.u m)) := fun m => by
    have h1 : z m = 0 := congrFun hz0 m
    have h2 : φ (Y.T.u m) = ι (Y.T.u m) := sub_eq_zero.1 h1
    rw [hφ, hι] at h2
    have h3 := jj.injective (γ.symm.injective h2)
    rw [theta_u, map_add, map_add, hag.2.1] at h3
    exact add_left_cancel h3
  have := charP_extension (k := k) G
  exact ((unitSeries_eq (p := p) G.E (Fin j) (fun m => G.ψ (G.u m)) G.opb H T₁
    (fun x => (hag.1 x).1.le)).1 T₂ (max d 0) hc1 hdist' hTu).symm

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases
