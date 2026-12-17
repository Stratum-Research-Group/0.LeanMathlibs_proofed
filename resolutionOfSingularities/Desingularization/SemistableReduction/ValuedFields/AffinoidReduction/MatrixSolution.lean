import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ShiftMatrix
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ThetaModule
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Finset

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases

section
variable {H : Type u} [NormedField H] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] {p : ℕ}

lemma representation_equiv (e : σ ≃ τ) (Y₀ : τ → H) (z : (σ → Fin p) → H) :
    representative p (Y₀ ∘ e) z = ∑ J : τ → Fin p, (∏ m, Y₀ m ^ (J m : ℕ)) * z (J ∘ e) ^ p := by
  unfold representative monomial
  rw [← (e.arrowCongr (Equiv.refl (Fin p))).symm.sum_comp]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 : (e.arrowCongr (Equiv.refl (Fin p))).symm J = J ∘ e := by
    funext m; simp [Equiv.arrowCongr]
  rw [h1]
  congr 1
  exact e.prod_comp (fun m => Y₀ m ^ (J m : ℕ))

lemma unit_equiv_apply (e : σ ≃ τ) (Y₀ : τ → H) {ρ : ℝ}
    (h : ∀ x : H, ∃! z : (τ → Fin p) → H,
      x = ∑ I, (∏ m, Y₀ m ^ (I m : ℕ)) * z I ^ p ∧ ∀ I, ‖z I‖ ^ p ≤ ρ * ‖x‖) :
    ∀ x : H, ∃! z : (σ → Fin p) → H, x = representative p (Y₀ ∘ e) z ∧ ∀ I, ‖z I‖ ^ p ≤ ρ * ‖x‖ := by
  intro x
  obtain ⟨z₀, ⟨h1, h2⟩, huq⟩ := h x
  refine ⟨fun I => z₀ (I ∘ e.symm), ⟨?_, fun I => h2 _⟩, ?_⟩
  · rw [representation_equiv, h1]
    refine Finset.sum_congr rfl fun J _ => ?_
    have h4 : (J ∘ e) ∘ e.symm = J := by funext m; simp
    simp only [h4]
  · rintro z ⟨hz1, hz2⟩
    have := huq (fun J => z (J ∘ e)) ⟨by rw [hz1, representation_equiv], fun J => hz2 _⟩
    funext I
    have h3 := congrFun this (I ∘ e.symm)
    rw [← h3]; congr 1; funext m; simp

lemma mul_inv_submatrix {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin N)
    (A B : Matrix (Fin N) (Fin N) H) :
    A.submatrix e e * (B.submatrix e e)⁻¹ = (A * B⁻¹).submatrix e e := by
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ) (G : GlobalFrame p j P)

lemma charP_of_extension [CharP k p] [Fact p.Prime] : CharP Y.T.K' p := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  exact Subtype.ext (by simp)

lemma norm_sub_lt_one {H : Type u} [NormedField H] (T : G.E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) (hb : LargeAction k P) :
    ∀ ε : ℝ, 0 < ε → ∃ c : H, c ≠ 0 ∧ ‖c‖ < ε := by
  intro ε hε
  obtain ⟨a, ha⟩ := hb.onto (ε / 2) (by positivity)
  have hn : ‖T (G.ψ (algebraMap P G.O a))‖ = ε / 2 := by
    rw [hT, G.iso, coe_algebraMap, SeriesComposition.supNorm_C, ha]
  refine ⟨T (G.ψ (algebraMap P G.O a)), fun h0 => ?_, by rw [hn]; linarith⟩
  rw [h0, norm_zero] at hn; linarith

lemma charP_intermediateField [CharP k p] [Fact p.Prime] {H : Type u} [Field H] (T : G.E →+* H) : CharP H p := by
  have := charP_extension (k := k) G
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast T, CharP.cast_eq_zero, map_zero]

lemma apply_variable_eq [CharP k p] [Fact p.Prime] (hb : LargeAction k P) (Fr : DimensionThree.FramedDatum p Y.T.K') (ej : Fr.j = j)
    (u_eq : ∀ i, Fr.u i = Y.T.u (Fin.cast ej i)) {H : Type u} [NormedField H] [IsUltrametricDist H]
    (T : G.E →+* H) (hT : ∀ x, ‖T x‖ = ‖x‖) {μ : ℝ}
    (hrep : ∀ x : H, ∃! z : (Fin j → Fin p) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ∧ ∀ I, ‖z I‖ ^ p ≤ Real.exp μ * ‖x‖) :
    DimensionThree.AlmostPullback p (Sum.elim (fun s => (T.comp (theta Y G)) (Fr.u s)) (Fin.elim0 : Fin 0 → H))
      (Real.exp μ) := by
  have := charP_intermediateField (k := k) G T
  have := hb.ac
  have hp : 0 < p := (Fact.out : p.Prime).pos
  choose w hw using fun i : Fin j => IsAlgClosed.exists_pow_nat_eq (Y.T.u i : P) hp
  let e : (Fin Fr.j ⊕ Fin 0) ≃ Fin j := (Equiv.sumEmpty _ _).trans (finCongr ej)
  let Y₀ : Fin j → H := fun m => T (G.ψ (G.u m))
  let D₀ : Fin j → H := fun m => T (G.ψ (algebraMap P G.O (w m)))
  have hu1 : ∀ i, ‖(Y.T.u i : P)‖ ≤ 1 := fun i =>
    ((Y.T.opb.2 0 fun _ => ⟨0, hp⟩).2 i)
  have hTu : ∀ i, T (theta Y G (Y.T.u i)) = Y₀ i + D₀ i ^ p := fun i => by
    rw [theta_u, map_add, add_comm]; simp only [Y₀, D₀]; rw [← map_pow, ← map_pow, ← map_pow, hw]
  have key : Sum.elim (fun s => (T.comp (theta Y G)) (Fr.u s)) (Fin.elim0 : Fin 0 → H) =
      fun m => (Y₀ ∘ e) m + (D₀ ∘ e) m ^ p := by
    funext m; rcases m with s | s
    · simp only [Sum.elim_inl, RingHom.comp_apply, u_eq, Function.comp_apply, hTu]; rfl
    · exact s.elim0
  rw [key]
  refine isAlmostPowerBasis_shift (Real.exp_pos μ) (norm_sub_lt_one G T hT hb) (Y₀ ∘ e) (D₀ ∘ e) (fun m => ?_)
    (fun m => ?_) (unit_equiv_apply e Y₀ hrep)
  · simp only [Function.comp_apply, D₀]
    rw [hT, G.iso, coe_algebraMap, SeriesComposition.supNorm_C]
    have h1 := hu1 (e m); rw [← hw, norm_pow] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 h1
  · simp only [Function.comp_apply]
    rw [← hTu, hT, norm_theta]; exact hu1 _

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ) (G : GlobalFrame p j P)

lemma map_matrix_eq (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F) {H : Type u} [Field H] (T : G.E →+* H) :
    Δ.Fr.M.map (T.comp (theta Y G)) = ((thetaModule Y G F).map T).submatrix (finCongr Δ.em) (finCongr Δ.em) := by
  ext a l
  simp only [Matrix.map_apply, Matrix.submatrix_apply, thetaModule, Matrix.of_apply, RingHom.comp_apply,
    finCongr_apply]
  congr 2; exact Subtype.ext (Δ.M_eq a l)

lemma eq_of_agree_on_generators (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : series j P) = Y.β' m) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F)
    {H : Type u} [Field H] (T₁ T₂ : G.E →+* H)
    (hc : ∀ c : P, T₁ (G.ψ (algebraMap P G.O c)) = T₂ (G.ψ (algebraMap P G.O c)))
    (hbm : ∀ m, T₁ (G.ψ (β m)) = T₂ (G.ψ (β m)))
    (hb : ∀ s, T₁ (theta Y G (Δ.b s)) = T₂ (theta Y G (Δ.b s))) :
    ∀ x, x ∈ Δ.Fr.B ∨ x ∈ Δ.Fr.P → (T₁.comp (theta Y G)) x = (T₂.comp (theta Y G)) x := by
  rintro x (hx | hx)
  · rw [Δ.B_eq] at hx
    have hcl : Subfield.closure (η '' Y.T.B₀ ∪ Set.range fun s => (Δ.b s : P)) ≤ fieldEquiv Y G T₁ T₂ :=
      Subfield.closure_le.2 (Set.union_subset
        (by rintro _ ⟨h, hh, rfl⟩; exact base_eq_equalizer Y G h4 h6 β hβ T₁ T₂ hc hbm h hh)
        (by rintro _ ⟨s, rfl⟩; exact (mem_equalizer Y G T₁ T₂ _).2 ⟨(Δ.b s).2, hb s⟩))
    obtain ⟨hx', h⟩ := (mem_equalizer Y G T₁ T₂ _).1 (hcl hx)
    exact h
  · rw [Δ.P_eq] at hx
    simp only [RingHom.comp_apply]; rw [theta_basePolynomial Y G h4 x hx]; exact hc _

theorem exists_solution [CharP k p] [Fact p.Prime] (hW : DimensionThree.ExistsWindow.{u} p)
    (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : series j P) = Y.β' m) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F)
    (hΔ : Δ.IsWound) {r₂ : ℕ} (b₂ : Fin r₂ → Y.T.K') : window G β (thetaModule Y G F) (thetaBasis Y G Δ.b b₂) := by
  have := charP_of_extension (k := k) Y
  obtain ⟨C₀, t₀, hC₀, ht₀, hWin⟩ := hW Y.T.K' Δ.Fr hΔ 0
  refine ⟨1, C₀, t₀, hC₀, ht₀, ?_⟩
  intro H _ _ _ T₁ T₂ μ hag hb hμ hrep c hc hdl
  have hrep1 : ∀ T ∈ ({T₁, T₂} : Set (G.E →+* H)), ∀ x : H, ∃! z : (Fin j → Fin p) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ∧
        ∀ I, ‖z I‖ ^ p ≤ Real.exp μ * ‖x‖ := by
    generalize hq : p ^ 1 = q at hrep
    rw [pow_one] at hq; subst hq; exact hrep
  have hiso : ∀ x, ‖(T₁.comp (theta Y G)) x‖ = ‖x‖ ∧ ‖(T₂.comp (theta Y G)) x‖ = ‖x‖ := fun x =>
    ⟨((hag.1 _).1).trans (norm_theta Y G x), ((hag.1 _).2).trans (norm_theta Y G x)⟩
  have hagr := eq_of_agree_on_generators Y G h4 h6 β hβ F Δ T₁ T₂ hag.2.1 hag.2.2 (fun s => by
    have := hb (Fin.castAdd r₂ s); simpa [thetaBasis] using this)
  have hA₁ := apply_variable_eq Y G Y.T.big Δ.Fr Δ.ej Δ.u_eq T₁ (fun x => (hag.1 x).1)
    (hrep1 T₁ (Set.mem_insert _ _))
  have hA₂ := apply_variable_eq Y G Y.T.big Δ.Fr Δ.ej Δ.u_eq T₂ (fun x => (hag.1 x).2)
    (hrep1 T₂ (Set.mem_insert_of_mem _ rfl))
  have hW1 := hWin H (T₁.comp (theta Y G)) (T₂.comp (theta Y G)) Fin.elim0 Fin.elim0 μ hiso hagr hμ hA₁ hA₂
    (by
      intro a l
      rw [map_matrix_eq, map_matrix_eq, mul_inv_submatrix, mul_inv_submatrix]
      simp only [Matrix.submatrix_apply]
      exact ⟨((hdl.2 _ _).2).trans hc.le, ((hdl.2 _ _).1).trans hc.le⟩)
  refine ⟨Real.one_le_exp (by positivity), fun a b => ?_⟩
  have := hW1 ((finCongr Δ.em).symm a) ((finCongr Δ.em).symm b)
  rw [map_matrix_eq, map_matrix_eq, mul_inv_submatrix, mul_inv_submatrix] at this
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
  exact ⟨this.2, this.1⟩

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases
