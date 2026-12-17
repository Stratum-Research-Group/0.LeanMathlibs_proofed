import Desingularization.SemistableReduction.InitialFrames.BinomialShiftMatrix
import Desingularization.SemistableReduction.InitialFrames.FrameMatrixImage
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Finset

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TaylorEvaluationFrames

section
variable {H : Type u} [NormedField H] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] {p : ℕ}

lemma pBasisExpansion_comp_equiv (e : σ ≃ τ) (Y₀ : τ → H) (z : (σ → Fin p) → H) :
    pBasisExpansion p (Y₀ ∘ e) z = ∑ J : τ → Fin p, (∏ m, Y₀ m ^ (J m : ℕ)) * z (J ∘ e) ^ p := by
  unfold pBasisExpansion monomialOfDigits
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
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma charP_coeffField [CharP k p] [Fact p.Prime] : CharP Y.T.K' p := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  exact Subtype.ext (by simp)

lemma exists_ne_zero_norm_lt {H : Type u} [NormedField H] (T : G.E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) :
    ∀ ε : ℝ, 0 < ε → ∃ c : H, c ≠ 0 ∧ ‖c‖ < ε := by
  intro ε hε
  obtain ⟨a, ha⟩ := hb.onto (ε / 2) (by positivity)
  have hn : ‖T (G.ψ (algebraMap P G.O a))‖ = ε / 2 := by
    rw [hT, G.iso, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, ha]
  refine ⟨T (G.ψ (algebraMap P G.O a)), fun h0 => ?_, by rw [hn]; linarith⟩
  rw [h0, norm_zero] at hn; linarith

lemma charP_of_ringHom [CharP k p] [Fact p.Prime] {H : Type u} [Field H] (T : G.E →+* H) : CharP H p := by
  have := charP_extensionField (k := k) G
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast T, CharP.cast_eq_zero, map_zero]

lemma isAlmostOrthonormalPBasis_comp_taylorEval [CharP k p] [Fact p.Prime] (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (Fr : UnipotentFrames.TriangularFrame p Y.T.K') (ej : Fr.j = j)
    (u_eq : ∀ i, Fr.u i = Y.T.u (Fin.cast ej i)) {H : Type u} [NormedField H] [IsUltrametricDist H]
    (T : G.E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) {μ : ℝ}
    (hrep : ∀ x : H, ∃! z : (Fin j → Fin p) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ∧ ∀ I, ‖z I‖ ^ p ≤ Real.exp μ * ‖x‖) :
    UnipotentFrames.IsAlmostOrthonormalPBasis p (Sum.elim (fun s => (T.comp (taylorEval Y G)) (Fr.u s)) (Fin.elim0 : Fin 0 → H))
      (Real.exp μ) := by
  have := charP_of_ringHom (k := k) G T
  have := hb.ac
  have hp : 0 < p := (Fact.out : p.Prime).pos
  choose w hw using fun i : Fin j => IsAlgClosed.exists_pow_nat_eq (Y.T.u i : P) hp
  let e : (Fin Fr.j ⊕ Fin 0) ≃ Fin j := (Equiv.sumEmpty _ _).trans (finCongr ej)
  let Y₀ : Fin j → H := fun m => T (G.ψ (G.u m))
  let D₀ : Fin j → H := fun m => T (G.ψ (algebraMap P G.O (w m)))
  have hu1 : ∀ i, ‖(Y.T.u i : P)‖ ≤ 1 := fun i =>
    ((Y.T.opb.2 0 fun _ => ⟨0, hp⟩).2 i)
  have hTu : ∀ i, T (taylorEval Y G (Y.T.u i)) = Y₀ i + D₀ i ^ p := fun i => by
    rw [taylorEval_baseCoords, map_add, add_comm]; simp only [Y₀, D₀]; rw [← map_pow, ← map_pow, ← map_pow, hw]
  have key : Sum.elim (fun s => (T.comp (taylorEval Y G)) (Fr.u s)) (Fin.elim0 : Fin 0 → H) =
      fun m => (Y₀ ∘ e) m + (D₀ ∘ e) m ^ p := by
    funext m; rcases m with s | s
    · simp only [Sum.elim_inl, RingHom.comp_apply, u_eq, Function.comp_apply, hTu]; rfl
    · exact s.elim0
  rw [key]
  refine isAlmostOrthonormalPBasis_add_pow (Real.exp_pos μ) (exists_ne_zero_norm_lt G T hT hb) (Y₀ ∘ e) (D₀ ∘ e) (fun m => ?_)
    (fun m => ?_) (existsUnique_pBasisExpansion_comp_equiv e Y₀ hrep)
  · simp only [Function.comp_apply, D₀]
    rw [hT, G.iso, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
    have h1 := hu1 (e m); rw [← hw, norm_pow] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 h1
  · simp only [Function.comp_apply]
    rw [← hTu, hT, norm_taylorEval]; exact hu1 _

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma map_matrix_comp_taylorEval_eq_submatrix (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F) {H : Type u} [Field H] (T : G.E →+* H) :
    Δ.Fr.M.map (T.comp (taylorEval Y G)) = ((frameMatrixImage Y G F).map T).submatrix (finCongr Δ.em) (finCongr Δ.em) := by
  ext a l
  simp only [Matrix.map_apply, Matrix.submatrix_apply, frameMatrixImage, Matrix.of_apply, RingHom.comp_apply,
    finCongr_apply]
  congr 2; exact Subtype.ext (Δ.M_eq a l)

lemma comp_taylorEval_eq_of_eq_on_generators (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F)
    {H : Type u} [Field H] (T₁ T₂ : G.E →+* H)
    (hc : ∀ c : P, T₁ (G.ψ (algebraMap P G.O c)) = T₂ (G.ψ (algebraMap P G.O c)))
    (hbm : ∀ m, T₁ (G.ψ (β m)) = T₂ (G.ψ (β m)))
    (hb : ∀ s, T₁ (taylorEval Y G (Δ.b s)) = T₂ (taylorEval Y G (Δ.b s))) :
    ∀ x, x ∈ Δ.Fr.B ∨ x ∈ Δ.Fr.P → (T₁.comp (taylorEval Y G)) x = (T₂.comp (taylorEval Y G)) x := by
  rintro x (hx | hx)
  · rw [Δ.B_eq] at hx
    have hcl : Subfield.closure (η '' Y.T.B₀ ∪ Set.range fun s => (Δ.b s : P)) ≤ eqLocusSubfield Y G T₁ T₂ :=
      Subfield.closure_le.2 (Set.union_subset
        (by rintro _ ⟨h, hh, rfl⟩; exact map_mem_eqLocusSubfield_of_mem_baseField Y G h4 h6 β hβ T₁ T₂ hc hbm h hh)
        (by rintro _ ⟨s, rfl⟩; exact (mem_eqLocusSubfield_iff Y G T₁ T₂ _).2 ⟨(Δ.b s).2, hb s⟩))
    obtain ⟨hx', h⟩ := (mem_eqLocusSubfield_iff Y G T₁ T₂ _).1 (hcl hx)
    exact h
  · rw [Δ.P_eq] at hx
    simp only [RingHom.comp_apply]; rw [taylorEval_of_mem_perfectField Y G h4 x hx]; exact hc _

theorem frameMatrixImage_isWound_of_isWound [CharP k p] [Fact p.Prime] (hW : UnipotentFrames.DistanceBoundOfWound.{u} p)
    (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F)
    (hΔ : Δ.IsWound) {r₂ : ℕ} (b₂ : Fin r₂ → Y.T.K') : Desingularization.NonarchimedeanAnalysis.Polydisc.DistanceLinearBound G β (frameMatrixImage Y G F) (appendImages Y G Δ.b b₂) := by
  have := charP_coeffField (k := k) Y
  obtain ⟨C₀, t₀, hC₀, ht₀, hWin⟩ := hW Y.T.K' Δ.Fr hΔ 0
  refine ⟨1, C₀, t₀, hC₀, ht₀, ?_⟩
  intro H _ _ _ T₁ T₂ μ hag hb hμ hrep c hc hdl
  have hrep1 : ∀ T ∈ ({T₁, T₂} : Set (G.E →+* H)), ∀ x : H, ∃! z : (Fin j → Fin p) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ∧
        ∀ I, ‖z I‖ ^ p ≤ Real.exp μ * ‖x‖ := by
    generalize hq : p ^ 1 = q at hrep
    rw [pow_one] at hq; subst hq; exact hrep
  have hiso : ∀ x, ‖(T₁.comp (taylorEval Y G)) x‖ = ‖x‖ ∧ ‖(T₂.comp (taylorEval Y G)) x‖ = ‖x‖ := fun x =>
    ⟨((hag.1 _).1).trans (norm_taylorEval Y G x), ((hag.1 _).2).trans (norm_taylorEval Y G x)⟩
  have hagr := comp_taylorEval_eq_of_eq_on_generators Y G h4 h6 β hβ F Δ T₁ T₂ hag.2.1 hag.2.2 (fun s => by
    have := hb (Fin.castAdd r₂ s); simpa [appendImages] using this)
  have hA₁ := isAlmostOrthonormalPBasis_comp_taylorEval Y G Y.T.big Δ.Fr Δ.ej Δ.u_eq T₁ (fun x => (hag.1 x).1)
    (hrep1 T₁ (Set.mem_insert _ _))
  have hA₂ := isAlmostOrthonormalPBasis_comp_taylorEval Y G Y.T.big Δ.Fr Δ.ej Δ.u_eq T₂ (fun x => (hag.1 x).2)
    (hrep1 T₂ (Set.mem_insert_of_mem _ rfl))
  have hW1 := hWin H (T₁.comp (taylorEval Y G)) (T₂.comp (taylorEval Y G)) Fin.elim0 Fin.elim0 μ hiso hagr hμ hA₁ hA₂
    (by
      intro a l
      rw [map_matrix_comp_taylorEval_eq_submatrix, map_matrix_comp_taylorEval_eq_submatrix, submatrix_mul_inv_submatrix, submatrix_mul_inv_submatrix]
      simp only [Matrix.submatrix_apply]
      exact ⟨((hdl.2 _ _).2).trans hc.le, ((hdl.2 _ _).1).trans hc.le⟩)
  refine ⟨Real.one_le_exp (by positivity), fun a b => ?_⟩
  have := hW1 ((finCongr Δ.em).symm a) ((finCongr Δ.em).symm b)
  rw [map_matrix_comp_taylorEval_eq_submatrix, map_matrix_comp_taylorEval_eq_submatrix, submatrix_mul_inv_submatrix, submatrix_mul_inv_submatrix] at this
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
  exact ⟨this.2, this.1⟩

end
end Desingularization.SemistableReduction.AffinoidFrames.TaylorEvaluationFrames
