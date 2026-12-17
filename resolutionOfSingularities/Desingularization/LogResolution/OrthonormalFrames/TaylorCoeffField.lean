import Desingularization.LogResolution.OrthonormalFrames.BinomialShiftMatrix
import Desingularization.LogResolution.OrthonormalFrames.FlagMatrixImage
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
open Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

section
variable {H : Type u} [NormedField H] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] {p : ℕ}

lemma pBasisExpansion_comp_equiv (e : σ ≃ τ) (Y₀ : τ → H) (z : (σ → Fin p) → H) :
    pBasisExpansion p (Y₀ ∘ e) z = ∑ J : τ → Fin p, (∏ m, Y₀ m ^ (J m : ℕ)) * z (J ∘ e) ^ p := by
  unfold pBasisExpansion Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix.monomial
  rw [← (e.arrowCongr (Equiv.refl (Fin p))).symm.sum_comp]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 : (e.arrowCongr (Equiv.refl (Fin p))).symm J = J ∘ e := by
    funext m; simp [Equiv.arrowCongr]
  rw [h1]
  congr 1
  exact e.prod_comp (fun m => Y₀ m ^ (J m : ℕ))

lemma existsUnique_pBasisExpansion_comp_equiv (e : σ ≃ τ) (Y₀ : τ → H) {ρ : ℝ}
    (h : ∀ x : H, ∃! z : (τ → Fin p) → H,
      x = ∑ I, (∏ m, Y₀ m ^ (I m : ℕ)) * z I ^ p ∧ ∀ I, ‖z I‖ ^ p ≤ ρ * ‖x‖) :
    ∀ x : H, ∃! z : (σ → Fin p) → H, x = pBasisExpansion p (Y₀ ∘ e) z ∧ ∀ I, ‖z I‖ ^ p ≤ ρ * ‖x‖ := by
  intro x
  obtain ⟨z₀, ⟨h1, h2⟩, huq⟩ := h x
  refine ⟨fun I => z₀ (I ∘ e.symm), ⟨?_, fun I => h2 _⟩, ?_⟩
  · rw [pBasisExpansion_comp_equiv, h1]
    refine Finset.sum_congr rfl fun J _ => ?_
    have h4 : (J ∘ e) ∘ e.symm = J := by funext m; simp
    simp only [h4]
  · rintro z ⟨hz1, hz2⟩
    have := huq (fun J => z (J ∘ e)) ⟨by rw [hz1, pBasisExpansion_comp_equiv], fun J => hz2 _⟩
    funext I
    have h3 := congrFun this (I ∘ e.symm)
    rw [← h3]; congr 1; funext m; simp

lemma submatrix_mul_inv_submatrix {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin N)
    (A B : Matrix (Fin N) (Fin N) H) :
    A.submatrix e e * (B.submatrix e e)⁻¹ = (A * B⁻¹).submatrix e e := by
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma charP_coeffField [CharP k p] [Fact p.Prime] : CharP Y.T.K' p := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  exact Subtype.ext (by simp)

lemma exists_ne_zero_norm_lt {H : Type u} [NormedField H] (T : G.E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) :
    ∀ ε : ℝ, 0 < ε → ∃ c : H, c ≠ 0 ∧ ‖c‖ < ε := by
  intro ε hε
  obtain ⟨a, ha⟩ := hb.onto (ε / 2) (by positivity)
  have hn : ‖T (G.ψ (algebraMap P G.O a))‖ = ε / 2 := by
    rw [hT, G.iso, coe_algebraMap_boundedSubalgebra, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, ha]
  refine ⟨T (G.ψ (algebraMap P G.O a)), fun h0 => ?_, by rw [hn]; linarith⟩
  rw [h0, norm_zero] at hn; linarith

lemma charP_of_ringHom_gaussField [CharP k p] [Fact p.Prime] {H : Type u} [Field H] (T : G.E →+* H) : CharP H p := by
  have := charP_gaussField (k := k) G
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast T, CharP.cast_eq_zero, map_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma frameMatrix_map_eq_flagMatrixImage_map (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) {H : Type u} [Field H] (T : G.E →+* H) :
    Δ.Fr.M.map (T.comp (compTaylorHom Y G)) = ((flagMatrixImage Y G F).map T).submatrix (finCongr Δ.em) (finCongr Δ.em) := by
  ext a l
  simp only [Matrix.map_apply, Matrix.submatrix_apply, flagMatrixImage, Matrix.of_apply, RingHom.comp_apply,
    finCongr_apply]
  congr 2; exact Subtype.ext (Δ.M_eq a l)

end

section
lemma matrix_map_inv {F₁ F₂ : Type u} [Field F₁] [Field F₂] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : F₁ →+* F₂) (A : Matrix ι ι F₁) : (A.map f)⁻¹ = A⁻¹.map f := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  rw [← RingHom.mapMatrix_apply f A, ← RingHom.map_adjugate, ← RingHom.map_det, ← map_inv₀ f]
  ext a b
  simp [Matrix.map_apply, Matrix.smul_apply]

lemma matrix_map_mul_map_inv {F₁ F₂ : Type u} [Field F₁] [Field F₂] {ι : Type} [Fintype ι] [DecidableEq ι]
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

noncomputable def taylorCoeffField (x : K') : MvPowerSeries (Fin j) K' := fun I => ⟨coeff I (tay' x), h5 x I⟩

lemma map_subtype_taylorCoeffField (x : K') : MvPowerSeries.map K'.subtype (taylorCoeffField K' tay' h5 x) = tay' x := by
  ext I; rfl

noncomputable def taylorCoeffFieldHom : K' →+* MvPowerSeries (Fin j) K' where
  toFun := taylorCoeffField K' tay' h5
  map_one' := map_subtype_injective K' (by rw [map_one, map_subtype_taylorCoeffField, map_one])
  map_mul' x y := map_subtype_injective K' (by rw [map_mul, map_subtype_taylorCoeffField, map_subtype_taylorCoeffField, map_subtype_taylorCoeffField, map_mul])
  map_zero' := map_subtype_injective K' (by rw [map_zero, map_subtype_taylorCoeffField, map_zero])
  map_add' x y := map_subtype_injective K' (by rw [map_add, map_subtype_taylorCoeffField, map_subtype_taylorCoeffField, map_subtype_taylorCoeffField, map_add])

lemma map_subtype_taylorCoeffFieldHom (x : K') : MvPowerSeries.map K'.subtype (taylorCoeffFieldHom K' tay' h5 x) = tay' x :=
  map_subtype_taylorCoeffField K' tay' h5 x

lemma coe_coeff_taylorCoeffFieldHom (x : K') (I : Fin j →₀ ℕ) : ((coeff I (taylorCoeffFieldHom K' tay' h5 x) : K') : P) = coeff I (tay' x) := rfl

lemma isTaylorMap_taylorCoeffFieldHom (u : Fin j → K') (hc : ∀ x, constantCoeff (tay' x) = x)
    (hu : ∀ m, tay' (u m) = C (u m : P) + X m) (hl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) :
    IsTaylorMap u (taylorCoeffFieldHom K' tay' h5) := by
  refine ⟨fun x => Subtype.ext ?_, fun m => map_subtype_injective K' ?_, fun x I => hl x I⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coe_coeff_taylorCoeffFieldHom,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
  · rw [map_subtype_taylorCoeffFieldHom, hu, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma norm_embedding_algebraMap (a : P) : ‖G.ψ (algebraMap P G.O a)‖ = ‖a‖ := by
  rw [G.iso, coe_algebraMap_boundedSubalgebra, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

theorem exists_bigIsometricExtension_ringEquiv (hBE : ExistsBigIsometricExtension.{u} k) (hUE : IsometryExtends.{u}) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {H : Type u} [NormedField H]
    [IsUltrametricDist H] (T₁ : G.E →+* H) (hT : ∀ x, ‖T₁ x‖ = ‖x‖) :
    ∃ (E : BigIsometricExtension k P) (jj : H →+* E.Q) (γ : E.Q ≃+* E.Q), IsIsometric jj ∧ IsIsometric γ ∧
      (∀ x : P, E.i x = jj (T₁ (G.ψ (algebraMap P G.O x)))) ∧
      ∀ x : Y.T.K', γ (E.i x) = jj (T₁ (compTaylorHom Y G x)) := by
  letI alg : Algebra k H := (((T₁.comp G.ψ).comp (algebraMap P G.O)).comp (algebraMap k P)).toAlgebra
  obtain ⟨Q, nfQ, umQ, algQ, jj, hbigQ, hisoJ, hcard⟩ := hBE H (fun c hc => by
      rw [RingHom.algebraMap_toAlgebra]
      simp only [RingHom.comp_apply]
      rw [hT, norm_embedding_algebraMap, hb.triv c hc]) (max (Cardinal.mk Y.T.K') Cardinal.aleph0)
  let i₀ : P →ₐ[k] H := { toRingHom := (T₁.comp G.ψ).comp (algebraMap P G.O), commutes' := fun c => rfl }
  have hi₀ : ∀ x, ‖i₀ x‖ = ‖x‖ := fun x => by
    show ‖T₁ (G.ψ (algebraMap P G.O x))‖ = _; rw [hT, norm_embedding_algebraMap]
  let E : BigIsometricExtension k P := ⟨Q, hbigQ, jj.comp i₀, fun x => by
    show ‖jj (i₀ x)‖ = _; rw [hisoJ, hi₀]⟩
  let ι : Y.T.K' →+* Q := (E.i : P →+* Q).comp Y.T.K'.subtype
  let φ₁ : Y.T.K' →+* Q := (jj : H →+* Q).comp (T₁.comp (compTaylorHom Y G))
  let e₀ : Y.T.K' ≃+* ι.fieldRange := ι.rangeRestrictFieldEquiv
  have he₀ : ∀ x, ((e₀ x : ι.fieldRange) : Q) = ι x := fun x => rfl
  have hιn : ∀ x, ‖ι x‖ = ‖(x : P)‖ := fun x => E.iso _
  have hφn : ∀ x, ‖φ₁ x‖ = ‖(x : P)‖ := fun x => by
    show ‖jj (T₁ (compTaylorHom Y G x))‖ = _; rw [hisoJ, hT, norm_compTaylorHom]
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

def FrameMatrixStableOfWound (p : ℕ) : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (κ : Type u) [Field κ] (F : WoundFrames.FFiniteGroundFrame p E κ),
    F.ReducedIdealCharacterization →
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H), (∀ y, ‖T y‖ = ‖y‖) →
      F.PreservesResidueOrthonormality T) →
    WoundFrames.IsWound F.Ibar → ∀ e, F.FrameMatrixStable e

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

def dependentCoeffList {F : OrthonormalFlagFrame Y.T.toUltrametricSetting} (Δ : FrobeniusFiniteFrameDatum F) : Fin (Δ.Fr.M1 * Δ.Fr.m) → Y.T.K' :=
  fun s => Δ.Fr.a (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2

def ImageFlagMatrixStable (β : Fin j → G.O) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) {r₂ : ℕ} (b₂ : Fin r₂ → Y.T.K') : Prop :=
  ∃ (a : ℕ) (C₀ t₀ : ℝ), 0 < C₀ ∧ 0 < t₀ ∧
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (μ : ℝ),
    Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeOnBase G β T₁ T₂ → Δ.Fr.IsLinkedOnGround (T₁.comp (compTaylorHom Y G)) (T₂.comp (compTaylorHom Y G)) →
    (∀ s, T₁ (imageAppend Y G (dependentCoeffList Y Δ) b₂ s) = T₂ (imageAppend Y G (dependentCoeffList Y Δ) b₂ s)) → 0 ≤ μ →
    (∀ T ∈ ({T₁, T₂} : Set (G.E →+* H)), ∀ x : H, ∃! z : (Fin j → Fin (p ^ a)) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ^ a ∧ ∀ I, ‖z I‖ ^ p ^ a ≤ Real.exp μ * ‖x‖) →
    ∀ c : ℝ, c < Real.exp t₀ → Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G (flagMatrixImage Y G F) T₁ T₂ c → Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G (flagMatrixImage Y G F) T₁ T₂ (Real.exp (C₀ * μ))

private lemma isAlmostOrthonormalPBasis_orthoPBasis_comp [CharP k p] [Fact p.Prime] (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {κ' : Type u} [Field κ']
    (Fr : WoundFrames.FFiniteGroundFrame p Y.T.K' κ') (ej : Fr.j = j)
    (u_eq : ∀ i, Fr.u i = Y.T.u (Fin.cast ej i)) {H : Type u} [NormedField H] [IsUltrametricDist H]
    (T : G.E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) {μ : ℝ}
    (hrep : ∀ x : H, ∃! z : (Fin j → Fin p) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ∧ ∀ I, ‖z I‖ ^ p ≤ Real.exp μ * ‖x‖) :
    WoundFrames.IsAlmostOrthonormalPBasis p (Sum.elim (fun s => (T.comp (compTaylorHom Y G)) (Fr.u s)) (Fin.elim0 : Fin 0 → H))
      (Real.exp μ) := by
  have := charP_of_ringHom_gaussField (k := k) G T
  have := hb.ac
  have hp : 0 < p := (Fact.out : p.Prime).pos
  choose w hw using fun i : Fin j => IsAlgClosed.exists_pow_nat_eq (Y.T.u i : P) hp
  let e : (Fin Fr.j ⊕ Fin 0) ≃ Fin j := (Equiv.sumEmpty _ _).trans (finCongr ej)
  let Y₀ : Fin j → H := fun m => T (G.ψ (G.u m))
  let D₀ : Fin j → H := fun m => T (G.ψ (algebraMap P G.O (w m)))
  have hu1 : ∀ i, ‖(Y.T.u i : P)‖ ≤ 1 := fun i =>
    ((Y.T.opb.2 0 fun _ => ⟨0, hp⟩).2 i)
  have hTu : ∀ i, T (compTaylorHom Y G (Y.T.u i)) = Y₀ i + D₀ i ^ p := fun i => by
    rw [compTaylorHom_baseCoords, map_add, add_comm]; simp only [Y₀, D₀]; rw [← map_pow, ← map_pow, ← map_pow, hw]
  have key : Sum.elim (fun s => (T.comp (compTaylorHom Y G)) (Fr.u s)) (Fin.elim0 : Fin 0 → H) =
      fun m => (Y₀ ∘ e) m + (D₀ ∘ e) m ^ p := by
    funext m; rcases m with s | s
    · simp only [Sum.elim_inl, RingHom.comp_apply, u_eq, Function.comp_apply, hTu]; rfl
    · exact s.elim0
  rw [key]
  refine isAlmostOrthonormalPBasis_add_pow (Real.exp_pos μ) (exists_ne_zero_norm_lt G T hT hb) (Y₀ ∘ e) (D₀ ∘ e) (fun m => ?_)
    (fun m => ?_) (existsUnique_pBasisExpansion_comp_equiv e Y₀ hrep)
  · simp only [Function.comp_apply, D₀]
    rw [hT, G.iso, coe_algebraMap_boundedSubalgebra, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
    have h1 := hu1 (e m); rw [← hw, norm_pow] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 h1
  · simp only [Function.comp_apply]
    rw [← hTu, hT, norm_compTaylorHom]; exact hu1 _

theorem imageFlagMatrixStable_of_isWound [CharP k p] [Fact p.Prime] (hW : FrameMatrixStableOfWound.{u} p)
    (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (β : Fin j → G.O) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hΔ : Δ.IsWound)
    (hON : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : Y.T.K' →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → Δ.Fr.PreservesResidueOrthonormality T)
    {r₂ : ℕ} (b₂ : Fin r₂ → Y.T.K') : ImageFlagMatrixStable Y G β F Δ b₂ := by
  have := charP_coeffField (k := k) Y
  obtain ⟨C₀, t₀, hC₀, ht₀, hWin⟩ := hW Y.T.K' Y.T.an.kst Δ.Fr Δ.Ibar_eq hON hΔ 0
  refine ⟨1, C₀, t₀, hC₀, ht₀, ?_⟩
  intro H _ _ _ T₁ T₂ μ hag hlink hb hμ hrep c hc hdl
  have hrep1 : ∀ T ∈ ({T₁, T₂} : Set (G.E →+* H)), ∀ x : H, ∃! z : (Fin j → Fin p) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ∧
        ∀ I, ‖z I‖ ^ p ≤ Real.exp μ * ‖x‖ := by
    generalize hq : p ^ 1 = q at hrep
    rw [pow_one] at hq; subst hq; exact hrep
  have hiso : ∀ x, ‖(T₁.comp (compTaylorHom Y G)) x‖ = ‖x‖ ∧ ‖(T₂.comp (compTaylorHom Y G)) x‖ = ‖x‖ := fun x =>
    ⟨((hag.1 _).1).trans (norm_compTaylorHom Y G x), ((hag.1 _).2).trans (norm_compTaylorHom Y G x)⟩
  have hP : ∀ x ∈ Δ.Fr.P, (T₁.comp (compTaylorHom Y G)) x = (T₂.comp (compTaylorHom Y G)) x := fun x hx => by
    have hx' := (Δ.P_eq x).1 hx
    simp only [RingHom.comp_apply]; rw [compTaylorHom_of_mem_perfectSubfield Y G h4 x hx']; exact hag.2.1 _
  have ha : ∀ r l, (T₁.comp (compTaylorHom Y G)) (Δ.Fr.a r l) = (T₂.comp (compTaylorHom Y G)) (Δ.Fr.a r l) := fun r l => by
    have h := hb (Fin.castAdd r₂ (finProdFinEquiv (r, l)))
    simp only [imageAppend, Fin.append_left, dependentCoeffList, Equiv.symm_apply_apply] at h
    simpa only [RingHom.comp_apply] using h
  have hA₁ := isAlmostOrthonormalPBasis_orthoPBasis_comp Y G Y.T.big Δ.Fr Δ.ej Δ.u_eq T₁ (fun x => (hag.1 x).1)
    (hrep1 T₁ (Set.mem_insert _ _))
  have hA₂ := isAlmostOrthonormalPBasis_orthoPBasis_comp Y G Y.T.big Δ.Fr Δ.ej Δ.u_eq T₂ (fun x => (hag.1 x).2)
    (hrep1 T₂ (Set.mem_insert_of_mem _ rfl))
  have hW1 := hWin H (T₁.comp (compTaylorHom Y G)) (T₂.comp (compTaylorHom Y G)) Fin.elim0 Fin.elim0 μ hiso hP ha hlink hμ hA₁ hA₂
    (by
      intro a l
      rw [frameMatrix_map_eq_flagMatrixImage_map, frameMatrix_map_eq_flagMatrixImage_map, submatrix_mul_inv_submatrix, submatrix_mul_inv_submatrix]
      simp only [Matrix.submatrix_apply]
      exact ⟨((hdl.2 _ _).2).trans hc.le, ((hdl.2 _ _).1).trans hc.le⟩)
  refine ⟨Real.one_le_exp (by positivity), fun a b => ?_⟩
  have := hW1 ((finCongr Δ.em).symm a) ((finCongr Δ.em).symm b)
  rw [frameMatrix_map_eq_flagMatrixImage_map, frameMatrix_map_eq_flagMatrixImage_map, submatrix_mul_inv_submatrix, submatrix_mul_inv_submatrix] at this
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
  exact ⟨this.2, this.1⟩

end

end Desingularization.LogResolution.DeckTransformations.FrameMatrixStability
