import Desingularization.CompleteValuedFields.DetMonomialSeparated

open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

theorem sum_algebraMap_mul_sum_smul_pow (p : ℕ) [Fact p.Prime] {E H : Type*} [Field E] [Field H] [CharP H p]
    [Algebra E H] {T ι : Type*} [Fintype T] [Fintype ι] (mon : ι → E) (b : T → ι → E)
    (w : T → H) :
    ∑ I, algebraMap E H (mon I) * (∑ τ, b τ I • w τ) ^ p =
      ∑ τ, (∑ I, mon I * b τ I ^ p) • w τ ^ p := by
  simp_rw [sum_pow_char (p := p), smul_pow, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun I _ => ?_
  simp only [Algebra.smul_def, map_mul, map_pow]
  ring

theorem isOrthonormalPBasis_algebraMap_of_basis_pow (p : ℕ) [Fact p.Prime] {E P : Type*} [NormedField E] [NormedField P]
    [IsUltrametricDist P] [NormedAlgebra E P] {H : IntermediateField E P} [CharP H p]
    {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] (w wp : T → H)
    (bw : Module.Basis T E H) (hbw : ⇑bw = w) (bp : Module.Basis T E H) (hbp : ⇑bp = wp)
    (hwp : ∀ τ, wp τ = w τ ^ p) (hw : ∀ τ, ‖(w τ : P)‖ ≤ 1)
    (hlow : ∀ c : T → E, ∀ τ, ‖c τ‖ ≤ ‖((∑ τ', c τ' • wp τ' : H) : P)‖)
    {j : ℕ} (u : Fin j → E) (hu : IsOrthonormalPBasis p u) : IsOrthonormalPBasis p (fun m => algebraMap E H (u m)) := by
  have hwp' : wp = fun τ => w τ ^ p := funext hwp
  subst hwp'
  obtain ⟨hu1, hu2⟩ := hu
  have e1 : ∀ I : Fin j → Fin p, ∏ m, (algebraMap E H (u m)) ^ (I m : ℕ) =
      algebraMap E H (∏ m, u m ^ (I m : ℕ)) := by
    intro I; simp [map_prod, map_pow]
  refine ⟨?_, ?_⟩
  · intro x
    have hx := bp.sum_repr x
    choose b hb using fun τ => hu1 (bp.repr x τ)
    refine ⟨fun I => ∑ τ, b τ I • w τ, ?_⟩
    have hid := sum_algebraMap_mul_sum_smul_pow p (fun I => ∏ m, u m ^ (I m : ℕ)) b w
    simp_rw [e1]
    rw [hid]
    conv_lhs => rw [← hx]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← hb τ, hbp]
  · intro a J
    refine ⟨?_, fun m => ?_⟩
    · obtain ⟨b, ha⟩ : ∃ b : T → (Fin j → Fin p) → E, ∀ I, a I = ∑ τ, b τ I • w τ := by
        refine ⟨fun τ I => bw.repr (a I) τ, fun I => ?_⟩
        have := bw.sum_repr (a I)
        rw [hbw] at this
        exact this.symm
      obtain ⟨C, hCd⟩ : ∃ C : T → E, ∀ τ, C τ = ∑ I, (∏ m, u m ^ (I m : ℕ)) * b τ I ^ p :=
        ⟨_, fun _ => rfl⟩
      have hS : ∑ I, (∏ m, (algebraMap E H (u m)) ^ (I m : ℕ)) * a I ^ p =
          ∑ τ, C τ • w τ ^ p := by
        have hid := sum_algebraMap_mul_sum_smul_pow p (fun I => ∏ m, u m ^ (I m : ℕ)) b w
        simp_rw [e1, ha, hCd]
        exact hid
      rw [hS]
      have hC : ∀ τ, ‖b τ J‖ ^ p ≤ ‖((∑ τ', C τ' • w τ' ^ p : H) : P)‖ := fun τ =>
        ((hu2 (b τ) J).1).trans ((hCd τ) ▸ hlow C τ)
      obtain ⟨τ0, -, hτ0⟩ :=
        Finset.exists_max_image Finset.univ (fun τ => ‖b τ J‖) Finset.univ_nonempty
      have haJ : ‖((a J : H) : P)‖ ≤ ‖b τ0 J‖ := by
        rw [ha J, IntermediateField.coe_sum]
        apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
        intro τ _
        rw [IntermediateField.coe_smul, norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hw τ)).trans
          (hτ0 τ (Finset.mem_univ _))
      exact (pow_le_pow_left₀ (norm_nonneg _) haJ p).trans (hC τ0)
    · show ‖((algebraMap E H (u m) : H) : P)‖ ≤ 1
      have : ((algebraMap E H (u m) : H) : P) = algebraMap E P (u m) := rfl
      rw [this, norm_algebraMap']
      exact (hu2 (fun _ => 0) J).2 m

theorem orthoPBasisPreservedBySeparableAdjoin (p : ℕ) [hp : Fact p.Prime] : OrthoPBasisPreservedBySeparableAdjoin p := by
  intro E P _ _ _ _ _ _ _ _ j N u z hu hz hfix
  classical
  set H := IntermediateField.adjoin E (Set.range z) with hHdef
  have hzint : ∀ m, IsIntegral E (z m) := fun m => (hz m).1.isIntegral
  haveI : FiniteDimensional E H :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨m, rfl⟩; exact hzint m)
  haveI : Algebra.IsSeparable E H :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable E P).2 (by
      rintro _ ⟨m, rfl⟩; exact (hz m).1)
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap E P).injective p
  haveI : CharP H p := charP_of_injective_algebraMap (algebraMap E H).injective p
  let T := H →ₐ[E] P
  have hcard : Fintype.card T = Module.finrank E H :=
    AlgHom.card_of_splits E H P (fun x => IsAlgClosed.splits _)
  let zH : Fin N → H := fun m => ⟨z m, IntermediateField.subset_adjoin E _ ⟨m, rfl⟩⟩
  have hint : ∀ x : H, IsIntegral E x := fun x => Algebra.IsIntegral.isIntegral x
  let y : T → Fin N → P := fun σ i => σ (zH i)
  have hy : ∀ σ i, ‖y σ i‖ ≤ 1 := by
    intro σ i; simp only [y]; rw [norm_algHom_apply_of_isIntegral _ _ (hint _)]; exact (hz i).2
  have hsep : ∀ σ τ : T, σ ≠ τ → ∃ m, 1 ≤ ‖y σ m - y τ m‖ := by
    intro σ τ hst
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    obtain ⟨gσ, hgσ⟩ := exists_algEquiv_restrict_eq H σ
    obtain ⟨gτ, hgτ⟩ := exists_algEquiv_restrict_eq H τ
    let g : P ≃ₐ[E] P := gτ.trans gσ.symm
    have hg : ∀ m, ‖g (z m) - z m‖ < 1 := by
      intro m
      have h1 : g (z m) - z m = gσ.symm (τ (zH m) - σ (zH m)) := by
        rw [map_sub]
        have e1 : g (z m) = gσ.symm (τ (zH m)) := by
          simp only [g, AlgEquiv.trans_apply]; rw [← hgτ (zH m)]
        have e2 : gσ.symm (σ (zH m)) = z m := by
          rw [← hgσ (zH m)]; simp [zH]
        rw [e1, e2]
      rw [h1, norm_algEquiv_apply_of_isIntegral]
      · rw [norm_sub_rev]; exact hcon m
      · exact ((hint _).map τ).sub ((hint _).map σ)
    have hfx := hfix g hg
    apply hst
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨m, rfl⟩
    have h2 := hfx m
    simp only [g, AlgEquiv.trans_apply] at h2
    have h3 : gτ (z m) = gσ (z m) := by
      have := congrArg gσ h2; simpa using this
    have h4 := hgτ (zH m)
    have h5 := hgσ (zH m)
    simp only [zH] at h4 h5
    rw [← h4, ← h5, h3]
  obtain ⟨r, hr⟩ := exists_one_le_norm_det_monomial_of_separated y hy hsep
  let w : T → H := fun τ => ∏ i, zH i ^ (r τ) i
  have hσw : ∀ σ τ, σ (w τ) = ∏ i, y σ i ^ (r τ) i := by
    intro σ τ; simp [w, y, map_prod, map_pow]
  have hw : ∀ τ, ‖(w τ : P)‖ ≤ 1 := by
    intro τ
    simp only [w, IntermediateField.coe_prod, IntermediateField.coe_pow]
    exact norm_prod_le_one _ _ fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i).2
  have hdet : 1 ≤ ‖(Matrix.of fun σ τ => (σ : T) (w τ)).det‖ := by
    simp only [hσw]; exact hr
  let wp : T → H := fun τ => w τ ^ p
  have hwp : ∀ τ, ‖(wp τ : P)‖ ≤ 1 := by
    intro τ; simp only [wp, IntermediateField.coe_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hw τ)
  have hdetp : 1 ≤ ‖(Matrix.of fun σ τ => (σ : T) (wp τ)).det‖ := by
    have : (Matrix.of fun σ τ => (σ : T) (wp τ)) =
        Matrix.of fun σ τ => (Matrix.of fun σ τ => (σ : T) (w τ)) σ τ ^ p := by
      ext σ τ; simp [wp]
    rw [this, det_entrywise_pow_char, norm_pow]
    exact one_le_pow₀ hdet
  have hli : LinearIndependent E w := linearIndependent_of_one_le_norm_det (fun σ => σ) w hw hdet
  have hlip : LinearIndependent E wp := linearIndependent_of_one_le_norm_det (fun σ => σ) wp hwp hdetp
  haveI : Nonempty T := ⟨H.val⟩
  let bw := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let bp := basisOfLinearIndependentOfCardEqFinrank hlip hcard
  exact isOrthonormalPBasis_algebraMap_of_basis_pow p w wp bw (by simp [bw]) bp (by simp [bp]) (fun τ => rfl) hw
    (fun c τ => norm_coeff_le_norm_sum_of_one_le_norm_det (fun σ => σ) wp hwp hdetp c τ) u hu

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
